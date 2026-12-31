:- encoding(utf8).

:- module(rqsl_lang, []).
:- use_module(rqsl_parser, [parse_math_string/2,
                              read_string_content/3, read_template_content/3,
                              seal_codes/2, unseal_term/2, normal_codes/2, mathnormal_error/1, mathnormal_outside/1,
                              written_form/2, operator_cmd/1]).
:- use_module(rqsl_preprocess, [preprocess_string/2, preprocess_with_context/3, open_groups/2]).
:- use_module(library(lists)).

:- discontiguous ast_to_json0/2.
:- discontiguous stmt_to_json/2.

parse_program_file(Filename, Result) :-
    read_file_to_codes(Filename, Bytes0, [type(binary)]),
    (   Bytes0 = [0xEF, 0xBB, 0xBF|Bytes] -> true ; Bytes = Bytes0 ),
    utf8_program(Bytes, 1, Codes),
    string_codes(Content, Codes),
    parse_program(Content, Result).

utf8_program([], _, []).
utf8_program([B|Bs], L, [B|Cs]) :- B < 0x80, !,
    (   ( B < 32, \+ memberchk(B, [9, 10, 13]) ; B =:= 127 )
    ->  format(string(Msg), "There is no symbol by the name of: U+~|~`0t~16R~4+ (line ~d)", [B, L]),
        throw(error(no_symbol(B), context(read_program, Msg)))
    ;   true
    ),
    (   B =:= 10 -> L1 is L + 1 ; L1 = L ),
    utf8_program(Bs, L1, Cs).
utf8_program(Bytes, L, _) :- utf8_char(Bytes, C, _), !,
    (   unseen(C)
    ->  format(string(Msg), "There is no symbol by the name of: U+~|~`0t~16R~4+ (line ~d)", [C, L])
    ;   format(string(Msg), "There is no symbol by the name of: ~c (U+~|~`0t~16R~4+) (line ~d)", [C, C, L])
    ),
    throw(error(no_symbol(C), context(read_program, Msg))).
utf8_program(_, L, _) :-
    format(string(Msg), "The program is not UTF-8 text (line ~d)", [L]),
    throw(error(not_utf8, context(read_program, Msg))).

utf8_char([B0, B1|R], C, R) :-
    B0 >= 0xC2, B0 =< 0xDF, utf8_more(B1),
    C is ((B0 /\ 0x1F) << 6) \/ (B1 /\ 0x3F).
utf8_char([B0, B1, B2|R], C, R) :-
    B0 >= 0xE0, B0 =< 0xEF, utf8_more(B1), utf8_more(B2),
    C is ((B0 /\ 0x0F) << 12) \/ ((B1 /\ 0x3F) << 6) \/ (B2 /\ 0x3F),
    C >= 0x800, \+ ( C >= 0xD800, C =< 0xDFFF ).
utf8_char([B0, B1, B2, B3|R], C, R) :-
    B0 >= 0xF0, B0 =< 0xF4, utf8_more(B1), utf8_more(B2), utf8_more(B3),
    C is ((B0 /\ 0x07) << 18) \/ ((B1 /\ 0x3F) << 12) \/ ((B2 /\ 0x3F) << 6) \/ (B3 /\ 0x3F),
    C >= 0x10000, C =< 0x10FFFF.

utf8_more(B) :- B >= 0x80, B =< 0xBF.

parse_program(Input, Statements) :-
    string_codes(Input, Codes),
    (   phrase(program_tokens(Tokens), Codes)
    ->  true
    ;   unread_part(Codes, Rest),
        line_of(Codes, Rest, Line),
        unread_line(Rest, Line)
    ),
    check_one_output(Tokens),
    collect_function_names(Tokens, FuncNames),
    (   phrase(program_statements(Statements, FuncNames, []), Tokens)
    ->  true
    ;   throw(error(internal(statements), context(parse_program, "a fault in rqsl, not in the program: a section could not be taken as a whole")))
    ),
    check_bad_lines(Statements),
    maplist(check_mid_placement, Statements),
    maplist(check_step_constraints, Statements),
    maplist(check_bare_derivative, Statements),
    check_template_uses(Statements).

check_one_output(Tokens) :-
    aggregate_all(count, ( member(D, Tokens), memberchk(D, [directive(output), directive(output_show)]) ), N),
    (   N > 1
    ->  format(string(Msg), "A program has one output: section (or one output.show: section), and this one has ~d: every output is written in it, separated by commas.", [N]),
        throw(error(syntax_message, context(parse, Msg)))
    ;   true
    ).

check_mid_placement(Stmt) :-
    (   misplaced_mid(Stmt)
    ->  (   pr_mid_unparenthesized(Stmt)
        ->  throw(error(mid_placement, context(mid,
                "\\mid in \\Pr(..) means 'given', and its two sides are each in parentheses: \\Pr((A) \\mid (B)).")))
        ;   throw(error(mid_placement, context(mid,
                "\\mid is written only inside \\lbrace .. \\rbrace and \\Pr(..).")))
        )
    ;   true
    ).

pr_mid_unparenthesized(T) :- \+ compound(T), !, fail.
pr_mid_unparenthesized(func_call(Fn, Args, _, _)) :- pr_name(Fn), is_list(Args),
    member(A, Args), A \= conditional(_, _), misplaced_mid(A), !.
pr_mid_unparenthesized(T) :- T =.. [_|Args], member(A, Args), pr_mid_unparenthesized(A), !.

misplaced_mid(T) :- \+ compound(T), !, fail.
misplaced_mid(conditional(_, _)) :- !.
misplaced_mid(set(Es)) :- is_list(Es), !, member(E, Es), mid_in_place(E).
misplaced_mid(func_call(Fn, Args, Pow, Sub)) :- pr_name(Fn), is_list(Args), !,
    (   member(A, Args), mid_in_place(A)
    ;   misplaced_mid(Pow)
    ;   misplaced_mid(Sub)
    ).
misplaced_mid(T) :- T =.. [_|Args], member(A, Args), misplaced_mid(A).

mid_in_place(conditional(A, B)) :- !, ( misplaced_mid(A) ; misplaced_mid(B) ).
mid_in_place(E) :- misplaced_mid(E).

check_bare_derivative(T) :- \+ compound(T), !.
check_bare_derivative(derivative(Base, Order)) :- !,
    (   Order = number(K), integer(K), K >= 1 -> true ; K = 1 ),
    make_prime_cmds(K, Primes),
    (   Base = symbol(N) -> format(atom(B), '~w', [N])
    ;   Base = styled_var(St, N) -> format(atom(B), '\\~w{~w}', [St, N])
    ;   B = 'F'
    ),
    format(atom(D), '~w^{~w}', [B, Primes]),
    format(string(Msg), '~w is written with its point, ~w(x).', [D, D]),
    throw(error(bare_derivative, context(derivative, Msg))).
check_bare_derivative(T) :- T =.. [_|Args], maplist(check_bare_derivative, Args).

check_template_uses(Statements) :-
    findall(N, member(var_def(N, template, _), Statements), TNames),
    maplist(template_uses(TNames), Statements).

template_uses(TNames, Stmt) :- template_walk(TNames, Stmt).

template_walk(_, T) :- \+ compound(T), !.
template_walk(TNames, var_def(_, template, list(Es))) :- !, template_walk(TNames, Es).
template_walk(TNames, describe_stmt(_, rel_op('\\mapsto', L, R))) :- !,
    template_walk(TNames, L), template_taken(TNames, R).
template_walk(TNames, func_call(F, [A, Tm|More], P, S)) :-
    memberchk(F, ['\\operatorname{scan}', '\\operatorname{revscan}', '\\operatorname{translate}']), !,
    template_walk(TNames, A), template_taken(TNames, Tm),
    maplist(template_walk(TNames), More), template_walk(TNames, P), template_walk(TNames, S).
template_walk(TNames, rel_op(Op, L, R)) :- memberchk(Op, ['\\in', '\\Mapsto']), !,
    template_walk(TNames, L), template_taken(TNames, R).
template_walk(TNames, subscript(B, _)) :- template_written(TNames, B, W), !,
    template_use_error(W, "indexed").
template_walk(TNames, cardinality(B)) :- template_written(TNames, B, W), !,
    template_use_error(W, "counted with \\#").
template_walk(TNames, T) :- T =.. [_|Args], maplist(template_walk(TNames), Args).

template_taken(TNames, E0) :-
    strip_parens(E0, E),
    (   E = list(Es) -> template_walk(TNames, Es)
    ;   E = logic_op(Op, A, B) -> template_taken(TNames, A), template_taken(TNames, B), template_walk(TNames, Op)
    ;   template_walk(TNames, E)
    ).

template_written(TNames, E0, W) :-
    strip_parens(E0, E),
    (   E = list(_) -> W = '\\textrm{..}'
    ;   E = styled_var(St, N) -> format(atom(W), "\\~w{~w}", [St, N]), memberchk(W, TNames)
    ;   E = symbol(N) -> memberchk(N, TNames), W = N
    ).

template_use_error(W, How) :-
    format(string(Msg), "~w is a template, and a template is not a list: it is not ~w. A template is taken by scan, revscan and translate, a description's \\in and an evaluator's \\Mapsto; a list may hold one, and an output shows it as its name (NoNameTemplate for one written in place).", [W, How]),
    throw(error(syntax_message, context(template, Msg))).

make_prime_cmds(0, '') :- !.
make_prime_cmds(K, P) :- K1 is K - 1, make_prime_cmds(K1, P1), atom_concat('\\prime', P1, P).

check_step_constraints(T) :- \+ compound(T), !.
check_step_constraints(subscript(B, S)) :-
    \+ operator_base(B), unnamed_step_constraint(S), !,
    throw(error(step_constraint_without_placeholder, context(subscript,
        "A comparison written as a subscript names the placeholder it constrains, as in LIST_{(\\small{idx} > 1)}."))).
check_step_constraints(T) :- T =.. [_|Args], maplist(check_step_constraints, Args).

operator_base(B0) :- strip_parens(B0, B), B = func_call(_, [], _, _).

strip_parens(parens(X), Y) :- !, strip_parens(X, Y).
strip_parens(X, X).

unnamed_step_constraint(S0) :-
    strip_parens(S0, S),
    (   S = bin_op(',', _, _) -> flatten_comma_chain(S, Es) ; Es = [S] ),
    member(E0, Es), strip_parens(E0, E),
    ( E = rel_op(_, _, _) ; E = logic_op(_, _, _) ),
    \+ names_placeholder(E), !.

flatten_comma_chain(bin_op(',', L, R), Es) :- !,
    flatten_comma_chain(L, Ls), flatten_comma_chain(R, Rs), append(Ls, Rs, Es).
flatten_comma_chain(E, [E]).

names_placeholder(styled_var(Style, Inner)) :-
    memberchk(Style, [small, underparen, underbrack, overbrack, underbrace]),
    ( atom(Inner) ; Inner = symbol(_) ), !.
names_placeholder(T) :- compound(T), T =.. [_|Args], member(A, Args), names_placeholder(A), !.

pr_name(Fn) :- atom(Fn), member(Fn, ['\\Pr', 'Pr']), !.
pr_name(Fn) :- string(Fn), member(Fn, ["\\Pr", "Pr"]), !.

collect_function_names(Tokens, AllFuncNames) :-
    collect_func_names_acc(Tokens, [], UserFuncNames),
    KnownDistributions = [
        '\\mathcal{N}',
        '\\mathcal{U}',
        '\\mathcal{B}',
        '\\mathcal{E}',
        '\\mathcal{G}',
        '\\mathcal{P}'
    ],
    append(UserFuncNames, KnownDistributions, AllFuncNames).

collect_func_names_acc([], Acc, Acc).
collect_func_names_acc([directive(type(func_type(_, _))), math_block(Content) | Rest], Acc, FuncNames) :-
    !,
    (   extract_func_name_from_block(Content, Name)
    ->  collect_func_names_acc(Rest, [Name|Acc], FuncNames)
    ;   collect_func_names_acc(Rest, Acc, FuncNames)
    ).
collect_func_names_acc([directive(system), math_block(Content) | Rest], Acc, FuncNames) :-
    !,
    (   system_name_text(Content, Name)
    ->  collect_func_names_acc(Rest, [Name|Acc], FuncNames)
    ;   collect_func_names_acc(Rest, Acc, FuncNames)
    ).
collect_func_names_acc([_|Rest], Acc, FuncNames) :-
    collect_func_names_acc(Rest, Acc, FuncNames).

extract_func_name_from_block(Content, NameAtom) :-
    atom_string(Content, ContentStr),
    sub_string(ContentStr, Before, _, _, "("),
    !,
    sub_string(ContentStr, 0, Before, _, BeforeStr),
    normalize_space(atom(NameAtom), BeforeStr),
    NameAtom \== ''.

program_tokens(Tokens) --> 
    optional_ws_nl,
    program_tokens_inner(Tokens).

program_tokens_inner([]) --> [].
program_tokens_inner(Tokens) --> 
    comment_line, 
    !, 
    optional_ws_nl,
    program_tokens_inner(Tokens).
program_tokens_inner([T|Ts]) --> 
    program_token(T), 
    !,
    optional_ws_nl,
    program_tokens_inner(Ts).

program_token(directive(data)) --> "data:", !.
program_token(directive(describe_region)) --> "describe.region:", !.
program_token(directive(describe_region)) --> "description.region:", !.
program_token(directive(describe)) --> "describe:", !.
program_token(directive(describe)) --> "description:", !.
program_token(directive(output_show)) --> "output.show:", !.
program_token(directive(output)) --> "output:", !.
program_token(directive(token)) --> "token:", !.
program_token(directive(system)) --> "system:", !.
program_token(directive(evaluator)) --> "evaluator:", !.
program_token(directive(type(Type))) --> type_spec(Type), ":", !.
program_token(command(seed, Value)) --> 
    "seed(", !, 
    chars_to_close_paren(ValueCodes),
    { seed_value(ValueCodes, Value) }.
program_token(command(read_csv, File)) --> 
    "read.csv(", !, 
    file_chars(FileCodes),
    { atom_codes(File, FileCodes) }.
program_token(command(read_tsv, File)) --> 
    "read.tsv(", !, 
    file_chars(FileCodes),
    { atom_codes(File, FileCodes) }.
program_token(command(read_json, File)) --> 
    "read.json(", !, 
    file_chars(FileCodes),
    { atom_codes(File, FileCodes) }.
program_token(command(read_txt, File)) --> 
    "read.txt(", !, 
    file_chars(FileCodes),
    { atom_codes(File, FileCodes) }.
program_token(command(read_vcf, File)) --> 
    "read.vcf(", !, 
    file_chars(FileCodes),
    { atom_codes(File, FileCodes) }.
program_token(command(Op, mapping(Var, File))) -->
    write_word(Op), "(", !,
    chars_to_arrow(VarCodes),
    "->", optional_ws_nl,
    file_chars(FileCodes),
    {
        \+ ( FileCodes \= [0'"|_], append(_, [0'-, 0'>|_], FileCodes) ),
        strip_trailing_ws(VarCodes, VarCodesClean),
        atom_codes(Var, VarCodesClean),
        atom_codes(File, FileCodes)
    }.
program_token(math_block(Content)) --> 
    "\\[", !,
    math_block_content(Codes),
    { atom_codes(Content, Codes) }.
file_text(File, Text) :-
    normalize_space(string(S), File),
    (   string_concat("\"", S1, S), string_concat(Text0, "\"", S1) -> Text = Text0 ; Text = S ).

write_word(write_txt) --> "write.txt".
write_word(write_json) --> "write.json".
write_word(write_csv) --> "write.csv".
write_word(write_tsv) --> "write.tsv".

unread_part(Cs0, Rest) :-
    drop_ws(Cs0, Cs),
    (   Cs = [0'#|_]
    ->  once(phrase(comment_line, Cs, Cs1)), unread_part(Cs1, Rest)
    ;   once(phrase(program_token(_), Cs, Cs1))
    ->  unread_part(Cs1, Rest)
    ;   Rest = Cs
    ).

line_of(Codes, Rest, Line) :-
    append(Before, Rest, Codes), !,
    aggregate_all(count, member(0'\n, Before), N),
    Line is N + 1.

unread_line(Rest, Line) :-
    (   phrase("function(", Rest, _)
    ->  first_line(Rest, Text),
        format(string(Msg), "Line ~d is not a function's header: ~s. A function's header gives the type of each parameter and then the type of its value, function(f64, int).f64:, each one of f64, int, bool, string, list, graph, dist (or distribution) and template.", [Line, Text])
    ;   phrase((header_word(Cs), ":", blank_to_eol), Rest, _)
    ->  format(string(Msg), "There is no section header by the name of: ~s: (line ~d)", [Cs, Line])
    ;   phrase((command_word(Cs), "("), Rest, _), atom_codes(Name, Cs), data_command(Name, Form)
    ->  format(string(Msg), "Line ~d could not be read: ~w is written ~w(~w), all on one line.", [Line, Name, Name, Form])
    ;   phrase((command_word(Cs), "("), Rest, _)
    ->  format(string(Msg), "There is no command by the name of: ~s (line ~d)", [Cs, Line])
    ;   phrase("\\]", Rest, _)
    ->  format(string(Msg), "Line ~d has a \\] that closes no block: a block is opened with \\[ and closed with one \\].", [Line])
    ;   first_line(Rest, Text), append(Text, `:`, Header),
        phrase(program_token(directive(_)), Header)
    ->  format(string(Msg), "Line ~d is a header without its colon: it is written ~s:", [Line, Text])
    ;   first_line(Rest, Text),
        format(string(Msg), "Line ~d could not be read: ~s. A program is sections, each a header on its own line (output:, f64:, describe:, ...) followed by its blocks, \\[ .. \\].", [Line, Text])
    ),
    throw(error(unread_line, context(parse_program, Msg))).

data_command(Name, 'FILE') :- memberchk(Name, ['read.csv', 'read.tsv', 'read.json', 'read.txt', 'read.vcf']).
data_command(Name, 'NAME -> FILE') :- memberchk(Name, ['write.csv', 'write.tsv', 'write.json', 'write.txt']).
data_command(seed, 'N').

first_line(Rest, Text) :-
    (   append(Text0, [C|_], Rest), memberchk(C, [0'\r, 0'\n]) -> true ; Text0 = Rest ),
    strip_trailing_ws(Text0, Text).

header_word([C|Cs]) --> [C], { code_type(C, alpha) }, header_chars(Cs).
command_word([C|Cs]) --> [C], { code_type(C, alpha) }, command_chars(Cs).
command_chars([C|Cs]) --> [C], { ( code_type(C, alnum) ; C == 0'. ) }, !, command_chars(Cs).
command_chars([]) --> [].
header_chars([C|Cs]) --> [C], { ( code_type(C, alnum) ; memberchk(C, `._(), `) ) }, !, header_chars(Cs).
header_chars([]) --> [].
blank_to_eol --> [C], { memberchk(C, [0' , 0'\t, 0'\r]) }, !, blank_to_eol.
blank_to_eol, "\n" --> "\n", !.
blank_to_eol([], []).

seed_value(Codes, Value) :-
    drop_layout(Codes, Num),
    (   phrase(seed_decimal, Num)
    ->  number_codes(Value, Num)
    ;   format(atom(Msg), 'seed(~s): the seed is a whole number, 0 or more, as in seed(5).', [Codes]),
        throw(error(syntax_error(illegal_number), context(seed, Msg)))
    ).
drop_layout([C|Cs], Rest) :- memberchk(C, [0' , 0'\t, 0'\n, 0'\r]), !, drop_layout(Cs, Rest).
drop_layout(Cs, Cs).
seed_decimal --> seed_sign, seed_digits, ( seed_fraction ; [] ), !.
seed_sign --> [0'+], ! ; [0'-], ! ; [].
seed_digits --> [D], { code_type(D, digit) }, ( seed_digits ; [] ).
seed_fraction --> [0'.], seed_digits, ( seed_exponent ; [] ).
seed_fraction --> seed_exponent.
seed_exponent --> ( [0'e] ; [0'E] ), seed_sign, seed_digits.

type_spec(func_type(RetType, ArgTypes)) --> 
    "function(", !, type_list(ArgTypes), ")", func_ret_suffix(RetType).
type_spec(simple(Type)) --> 
    type_name(Type).

func_ret_suffix(RetType) --> ".", !, type_name(RetType).
func_ret_suffix(f64) --> [].

type_name(f64) --> "f64", !.
type_name(f64) --> "float", !.
type_name(f64) --> "flt", !.
type_name(int) --> "integer", !.
type_name(int) --> "int", !.
type_name(list) --> "list", !.
type_name(string) --> "string", !.
type_name(bool) --> "bool", !.
type_name(graph) --> "graph", !.
type_name(dist) --> "distribution", !.
type_name(dist) --> "dist", !.
type_name(template) --> "template", !.

type_list(Types) --> type_list_inner(Types).

type_list_inner([T|Ts]) --> type_name(T), ",", !, optional_ws_nl, type_list_inner(Ts).
type_list_inner([T]) --> type_name(T).

chars_to_close_paren([]) --> ")", !.
chars_to_close_paren([C|Cs]) --> [C], chars_to_close_paren(Cs).

file_chars([]) --> ")", !.
file_chars([C|Cs]) --> [C], { C \== 0'\n }, file_chars(Cs).

chars_to_arrow([]) --> peek_arrow, !.
chars_to_arrow([C|Cs]) --> [C], { C \== 0'\n }, chars_to_arrow(Cs).

peek_arrow, "-", ">" --> "-", ">".

strip_trailing_ws(Codes, Clean) :-
    reverse(Codes, Rev),
    drop_ws(Rev, RevClean),
    reverse(RevClean, Clean).

drop_ws([C|Cs], Rest) :- ascii_space(C), !, drop_ws(Cs, Rest).
drop_ws(Cs, Cs).

ascii_space(C) :- memberchk(C, [9, 10, 13, 32]).

math_block_content([]) --> "\\]", !.
math_block_content(Out) -->
    "\\text{", !,
    call(string_arg, Content),
    { seal_codes(Content, Sealed),
      append(`\\text{`, Sealed, Pre),
      append(Pre, [0'}|Rest], Out) },
    math_block_content(Rest).
math_block_content(Out) -->
    "\\textrm{", !,
    call(template_arg, Content),
    { seal_template(Content, Sealed),
      append(`\\textrm{`, Sealed, Pre),
      append(Pre, [0'}|Rest], Out) },
    math_block_content(Rest).
math_block_content(Out) -->
    [0'\\, 0't, 0'e, 0'x, 0't], text_cmd_tail(Tail), [0'{], !,
    text_group(1, Inner),
    math_block_content(Rest),
    { append([0'\\, 0't, 0'e, 0'x, 0't|Tail], [0'{|Inner], Pre),
      append(Pre, Rest, Out) }.
math_block_content(_) -->
    "\\mathnormal", \+ letter_next, !,
    (   "{" -> raw_group(1, Inner) ; { Inner = `..` } ),
    { ( Inner == `..` ; normal_codes(Inner, _) ) -> mathnormal_outside(Inner) ; mathnormal_error(Inner) }.
math_block_content(Out) -->
    "\\", style_wrapper(W), [0'{], !,
    raw_group(1, Inner),
    { wrapper_body(W, Inner, Body),
      append([0'\\|W], [0'{|Body], Pre),
      append(Pre, [0'}|Rest], Out) },
    math_block_content(Rest).
math_block_content([0' |Cs]) --> "\\", [C], { memberchk(C, `,;:!`) }, !, math_block_content(Cs).
math_block_content([0' |Cs]) --> "\\qquad", \+ letter_next, !, math_block_content(Cs).
math_block_content([0' |Cs]) --> "\\quad", \+ letter_next, !, math_block_content(Cs).
math_block_content([0'\\, C|Cs]) --> "\\", [C], { C \= 0'] }, !, math_block_content(Cs).
math_block_content([C|Cs]) --> [C], !, math_block_content(Cs).
math_block_content(_) -->
    { throw(error(syntax_message, context(parse,
        "A block opened with \\[ is closed with \\], and this one is not: the file ends first."))) }.

letter_next, [C] --> [C], { code_type(C, alpha) }.

wrapper_body(W, Inner, Body) :-
    (   W == `mathnormal`, \+ normal_codes(Inner, _)
    ->  mathnormal_error(Inner)
    ;   true ),
    (   W \== `mathnormal`, phrase(shows_nothing, Inner)
    ->  atom_codes(WA, W), atom_codes(IA, Inner),
        format(string(BMsg), "\\~w{~w} shows nothing, so it cannot be told from no name at all: write a name that shows.", [WA, IA]),
        throw(error(syntax_message, context(parse, BMsg)))
    ;   true ),
    (   all_letters(Inner)
    ->  Body = Inner
    ;   seal_codes(Inner, Body) ).

seal_template(Codes, Sealed) :- seal_tmpl(Codes, text, [], Sealed).

seal_tmpl([], text, Run, Sealed) :- seal_run(Run, Sealed).
seal_tmpl([0'$|Cs], text, Run, Out) :- !,
    seal_run(Run, S), append(S, [0'$|More], Out),
    seal_tmpl(Cs, math(0), [], More).
seal_tmpl([C|Cs], text, Run, Out) :- seal_tmpl(Cs, text, [C|Run], Out).
seal_tmpl([0'\\, 0'$|Cs], math(D), _, [0'\\, 0'$|More]) :- !,
    seal_tmpl(Cs, math(D), [], More).
seal_tmpl([0'$|Cs], math(0), _, [0'$|More]) :- !, seal_tmpl(Cs, text, [], More).
seal_tmpl([0'\\|Cs], math(D), _, Out) :-
    phrase(style_wrapper(W), Cs, [0'{|R1]), !,
    phrase(raw_group(1, Inner), R1, R2),
    wrapper_body(W, Inner, Sealed),
    ( W == `mathnormal` -> Body = Inner ; Body = Sealed ),
    append([0'\\|W], [0'{|Body], Pre),
    append(Pre, [0'}|More], Out),
    seal_tmpl(R2, math(D), [], More).
seal_tmpl([0'{|Cs], math(D), _, [0'{|More]) :- !,
    D1 is D + 1, seal_tmpl(Cs, math(D1), [], More).
seal_tmpl([0'}|Cs], math(D), _, [0'}|More]) :- !,
    D1 is D - 1, seal_tmpl(Cs, math(D1), [], More).
seal_tmpl([C|Cs], math(D), _, [C|More]) :- seal_tmpl(Cs, math(D), [], More).

seal_run([], []) :- !.
seal_run(Rev, Sealed) :- reverse(Rev, Codes), seal_codes(Codes, Sealed).

shows_nothing --> [C], { memberchk(C, ` \t\n\r{}~`) }, !, shows_nothing.
shows_nothing --> "\\", [C], { memberchk(C, `,;:! `) }, !, shows_nothing.
shows_nothing --> "\\qquad", !, shows_nothing.
shows_nothing --> "\\quad", !, shows_nothing.
shows_nothing --> [].

style_wrapper(W) -->
    { member(W, [`mathbf`, `mathrm`, `mathsf`, `mathnormal`, `mathtt`, `mathcal`,
                 `mathbb`, `mathfrak`, `mathit`, `mathscr`, `mathds`]) },
    W.

raw_group(1, []) --> [0'}], !.
raw_group(D, [0'}|Cs]) --> [0'}], !, { D1 is D - 1 }, raw_group(D1, Cs).
raw_group(D, [0'{|Cs]) --> [0'{], !, { D1 is D + 1 }, raw_group(D1, Cs).
raw_group(D, [0'\\, C|Cs]) --> [0'\\, C], !, raw_group(D, Cs).
raw_group(D, [C|Cs]) --> [C], !, raw_group(D, Cs).
raw_group(_, _) -->
    { throw(error(syntax_message, context(parse,
        "A name's wrapper (\\mathbf{..}, \\mathrm{..}, ...) is closed with }, and this one is not: the file ends first."))) }.

all_letters(Cs) :- Cs \== [], forall(member(C, Cs), (between(0'a, 0'z, C) ; between(0'A, 0'Z, C))).

text_cmd_tail([C1, C2]) --> [C1, C2], { member([C1, C2], [`it`, `tt`, `sf`]) }, !.

string_arg(Content, S0, S) :- read_string_content(S0, Content, S).
template_arg(Content, S0, S) :- read_template_content(S0, Content, S).

text_group(1, [0'}]) --> [0'}], !.
text_group(D, [0'}|Cs]) --> [0'}], !, { D1 is D - 1 }, text_group(D1, Cs).
text_group(D, [0'{|Cs]) --> [0'{], !, { D1 is D + 1 }, text_group(D1, Cs).
text_group(D, [C|Cs]) --> [C], !, text_group(D, Cs).
text_group(_, []) --> [].

comment_line --> "#", skip_to_eol.

skip_to_eol --> "\n", !.
skip_to_eol --> [_], skip_to_eol.
skip_to_eol --> [].

optional_ws_nl --> [].
optional_ws_nl --> [C], { ascii_space(C) }, optional_ws_nl.

program_statements([], _, _) --> [].

program_statements(Stmts, FuncNames, Files) --> 
    [directive(data)], !,
    data_section(DataStmts, Files, Files1),
    { something_under('data', DataStmts) },
    program_statements(RestStmts, FuncNames, Files1),
    { append(DataStmts, RestStmts, Stmts) }.

program_statements(Stmts, FuncNames, Files) -->
    [directive(output_show)], !,
    output_show_section(OutStmts, FuncNames),
    { something_under('output.show', OutStmts) },
    program_statements(RestStmts, FuncNames, Files),
    { append(OutStmts, RestStmts, Stmts) }.

program_statements(Stmts, FuncNames, Files) --> 
    [directive(output)], !,
    output_section(OutStmts, FuncNames),
    { something_under('output', OutStmts) },
    program_statements(RestStmts, FuncNames, Files),
    { append(OutStmts, RestStmts, Stmts) }.

program_statements(Stmts, FuncNames, Files) --> 
    [directive(token)], !,
    token_section(TokenStmts),
    { something_under('token', TokenStmts) },
    program_statements(RestStmts, FuncNames, Files),
    { append(TokenStmts, RestStmts, Stmts) }.

program_statements(Stmts, FuncNames, Files) -->
    [directive(evaluator)], !,
    evaluator_section(DefStmts),
    { DefStmts == [] -> throw(error(evaluator_syntax, context(evaluator,
          'evaluator: must be followed by its table, NAME \\colonequals \\begin{tabular}{|l} ORDER \\\\ \\hline RULES \\end{tabular}.'))) ; true },
    program_statements(RestStmts, FuncNames, Files),
    { append(DefStmts, RestStmts, Stmts) }.

program_statements(Stmts, FuncNames, Files) --> 
    [directive(describe)], !,
    describe_section(DefStmts),
    { something_under('describe: (or description:)', DefStmts) },
    program_statements(RestStmts, FuncNames, Files),
    { append(DefStmts, RestStmts, Stmts) }.

program_statements(Stmts, FuncNames, Files) -->
    [directive(describe_region)], !,
    describe_section(DefStmts),
    { something_under('describe.region: (or description.region:)', DefStmts),
      maplist(region_table, DefStmts) },
    program_statements(RestStmts, FuncNames, Files),
    { append(DefStmts, RestStmts, Stmts) }.

program_statements([Stmt|Stmts], FuncNames, Files) -->
    [directive(system)], !,
    (   [math_block(Content)]
    ->  { parse_system_block(Content, FuncNames, Stmt) }
    ;   { system_error('system: must be followed by one \\[ ... \\] block.') }
    ),
    program_statements(Stmts, FuncNames, Files).

program_statements([Stmt|Stmts], FuncNames, Files) --> 
    [directive(type(Type))],
    [math_block(Content)], !,
    { parse_block_statement(Content, Type, FuncNames, Files, Stmt) },
    program_statements(Stmts, FuncNames, Files).
program_statements(_, _, _) -->
    [directive(type(_))], !,
    { something_under('A definition\'s header (f64:, list:, template:, function(..).T:, ...)', []) }.

program_statements(_, _, _) -->
    [command(Op, Arg)], { Op \== seed }, !,
    { data_line_text(Op, Arg, Text),
      format(atom(Msg), '~w is a data line: it is written after data:, on a line of its own (data: then ~w).', [Text, Text]),
      throw(error(data_line_outside_data, context(program_statements, Msg))) }.
program_statements([Stmt|Stmts], FuncNames, Files) -->
    [command(Op, Arg)], !,
    { Stmt = config_stmt(Op, Arg) },
    program_statements(Stmts, FuncNames, Files).

program_statements([Stmt|Stmts], FuncNames, Files) -->
    [math_block(Content)], !,
    { parse_block_statement(Content, simple(f64), FuncNames, Files, Stmt) },
    program_statements(Stmts, FuncNames, Files).

something_under(_, [_|_]) :- !.
something_under(Header, []) :-
    ( sub_atom(Header, _, _, _, ':') -> H = Header ; atom_concat(Header, ':', H) ),
    format(string(Msg), "~w has nothing under it: a header is followed by at least one line of its own, in \\[ .. \\] (after data:, a data line).", [H]),
    throw(error(syntax_message, context(program_statements, Msg))).

data_line_text(Op, Arg, Text) :-
    atomic_list_concat(Parts, '_', Op), atomic_list_concat(Parts, '.', Dotted),
    (   Arg = mapping(Var, File)
    ->  normalize_space(atom(F), File), format(atom(Text), '~w(~w -> ~w)', [Dotted, Var, F])
    ;   format(atom(Text), '~w(~w)', [Dotted, Arg])
    ).

data_section([data_stmt(Op, Arg)|Stmts], Files0, Files) -->
    [command(Op, Arg)], !,
    {   atom_concat(read_, _, Op)
    ->  ( Op == read_txt -> Type = string ; Type = list ),
        Files1 = [Arg-Type|Files0]
    ;   Files1 = Files0
    },
    data_section(Stmts, Files1, Files).
data_section([Stmt|Stmts], Files0, Files) -->
    [math_block(Content)], !,
    { parse_data_block(Content, Files0, Stmt) },
    data_section(Stmts, Files0, Files).
data_section([], Files, Files) --> [].

output_show_section([Stmt], FuncNames) -->
    [math_block(Content)],
    !,
    {
        parse_output_block(Content, FuncNames, Exprs),
        output_texts(Content, Texts),
        length(Exprs, NE), length(Texts, NT),
        (   NE =:= NT
        ->  true
        ;   format(string(Msg), "output.show: the ~d outputs could not each be matched with its text as written (the text splits into ~d at its commas): write the section as output: to see the values.", [NE, NT]),
            throw(error(syntax_message, context(output_show, Msg)))
        ),
        Stmt = output_stmt_shown(Exprs, Texts)
    }.
output_show_section([], _) --> [].

output_texts(Content, Texts) :-
    atom_codes(Content, Codes),
    split_top_commas(Codes, 0, [], Pieces),
    maplist(piece_text, Pieces, Texts).

piece_text(Codes, Text) :-
    atom_codes(A0, Codes),
    unseal_term(A0, A1),
    ( atom(A1) -> atom_string(A1, S1) ; string(A1) -> S1 = A1 ; term_string(A1, S1) ),
    split_string(S1, "\n\r", "", Lines),
    atomic_list_concat(Lines, ' ', S2),
    split_string(S2, "", " \t", [Text]).

split_top_commas([], _, Cur, [P]) :- !, reverse(Cur, P).
split_top_commas([0',|Cs], 0, Cur, [P|Ps]) :- !,
    reverse(Cur, P), split_top_commas(Cs, 0, [], Ps).
split_top_commas([0'\\|Cs], D, Cur, Ps) :-
    show_cmd_letters(Cs, Name, Rest), Name \== [], !,
    atom_codes(Cmd, Name),
    reverse([0'\\|Name], RevCmd), append(RevCmd, Cur, Cur1),
    (   memberchk(Cmd, [left, right])
    ->  ( Cmd == left -> D1 is D + 1 ; D1 is D - 1 ),
        delimiter_after(Rest, Delim, Rest1),
        reverse(Delim, RevD), append(RevD, Cur1, Cur2),
        split_top_commas(Rest1, D1, Cur2, Ps)
    ;   memberchk(Cmd, [begin, lbrace, langle, lVert, lfloor, lceil, llbracket, llparenthesis])
    ->  D1 is D + 1, split_top_commas(Rest, D1, Cur1, Ps)
    ;   memberchk(Cmd, ['end', rbrace, rangle, rVert, rfloor, rceil, rrbracket, rrparenthesis])
    ->  D1 is D - 1, split_top_commas(Rest, D1, Cur1, Ps)
    ;   split_top_commas(Rest, D, Cur1, Ps)
    ).
split_top_commas([C|Cs], D, Cur, Ps) :-
    (   memberchk(C, `([{`) -> D1 is D + 1
    ;   memberchk(C, `)]}`) -> D1 is D - 1
    ;   D1 = D
    ),
    split_top_commas(Cs, D1, [C|Cur], Ps).

show_cmd_letters([C|Cs], [C|Ns], Rest) :- code_type(C, alpha), !, show_cmd_letters(Cs, Ns, Rest).
show_cmd_letters(Cs, [], Cs).

delimiter_after(Cs0, Delim, Rest) :-
    drop_blanks(Cs0, Blanks, Cs),
    (   Cs = [0'\\|Cs1], show_cmd_letters(Cs1, Name, Rest1), Name \== []
    ->  append(Blanks, [0'\\|Name], Delim), Rest = Rest1
    ;   Cs = [0'\\, C|Rest1]
    ->  append(Blanks, [0'\\, C], Delim), Rest = Rest1
    ;   Cs = [C|Rest1]
    ->  append(Blanks, [C], Delim), Rest = Rest1
    ;   Delim = Blanks, Rest = []
    ).

drop_blanks([C|Cs], [C|Bs], Rest) :- code_type(C, space), !, drop_blanks(Cs, Bs, Rest).
drop_blanks(Cs, [], Cs).

output_section([Stmt], FuncNames) -->
    [math_block(Content)],
    !,
    { 
        parse_output_block(Content, FuncNames, Exprs),
        Stmt = output_stmt(Exprs)
    }.
output_section([], _) --> [].

token_section([token_def(Names)]) -->
    [math_block(Content)], !,
    {
        (   parse_math_string(Content, AST)
        ->  true
        ;   cannot_read(Content, "The token: line")
        ),
        (   AST = program([InnerAST])
        ->  true
        ;   throw(error(syntax_message, context(parse,
                "A token: section is one line of names separated by commas.")))
        ),
        extract_token_names(InnerAST, Content, Names)
    }.
token_section([]) --> [].

parse_block_statement(Content, Type, FuncNames, Files, Stmt) :-
    (   Type = simple(_), normalize_space(string(Text), Content), string_concat("(", _, Text)
    ->  lhs_name_message(none, Msg),
        throw(error(definition_name, context(definition, Msg)))
    ;   true
    ),
    preprocess_with_context(Content, FuncNames, Preprocessed),
    one_definition(Content, Preprocessed, AST),
    classify_statement(AST, Type, Files, Stmt).

one_definition(Content, Preprocessed, Definition) :-
    (   parse_math_string(Preprocessed, program(ASTs))
    ->  true
    ;   cannot_read(Content, "This definition")
    ),
    (   ASTs = [AST]
    ->  definition_top(AST, Definition)
    ;   cannot_read(Content, "This definition",
            "two things in it have nothing between them (a product is a \\cdot b, and each definition is in a \\[ .. \\] of its own)")
    ).

definition_top(logic_op(Op, L, R), Out) :-
    definition_top(L, L1),
    L1 = rel_op('=', LHS, X), !,
    Out = rel_op('=', LHS, logic_op(Op, X, R)).
definition_top(bin_op(',', F, Rest), bin_op(',', F1, Rest)) :- !,
    definition_top(F, F1).
definition_top(E, E).

check_file_type_match(styled_var(textit, Filename), DeclaredType, Files) :-
    member(File-FileType, Files),
    file_base_name(File, Base), file_base_name(Filename, Base), !,
    (   FileType == DeclaredType
    ->  true
    ;   format(atom(Msg), 'The file "~w" gives a ~w, and it is declared here as ~w: its header is ~w:.',
               [Filename, FileType, DeclaredType, FileType]),
        throw(error(type_mismatch, context(check_file_type_match, Msg)))
    ).
check_file_type_match(_, _, _).

classify_statement(rel_op('=', _, rel_op('=', _, _)), _, _, bad_line("This definition has more than one = in it: each definition is in a \\[ .. \\] of its own, and a comparison as a value is in square brackets, NAME = [A = B].")) :- !.
classify_statement(rel_op('=', LHS, RHS), simple(Type), Files, var_def(Name, Type, RHS)) :-
    ( Type == graph ; \+ is_function_call_pattern(LHS, _, _) ), !,
    check_definition_lhs(LHS),
    extract_var_name(LHS, Name),
    check_file_type_match(RHS, Type, Files).
classify_statement(rel_op('=', LHS, RHS), Type, _, Stmt) :-
    is_function_call_pattern(LHS, FuncName, Args), !,
    ( Type = func_type(RetType, ArgTypes) -> true ; Type = simple(RetType), ArgTypes = [] ),
    (   param_problem(FuncName, Args, ArgTypes, Msg)
    ->  Stmt = bad_line(Msg)
    ;   Stmt = func_def(FuncName, Args, RetType, ArgTypes, RHS)
    ).
classify_statement(AST, func_type(_, _), _, bad_line("Under a function's header, function(..).T:, each line defines a function by its parameters, F(x) = ..; a line with no parameters defines no function.")) :-
    (   AST = rel_op('=', LHS, _)
    ->  check_definition_lhs(LHS)
    ;   AST = bin_op(',', rel_op('=', LHS, _), _), \+ is_function_call_pattern(LHS, _, _)
    ), !.
classify_statement(bin_op(',', rel_op('=', LHS, _), _), _, _, bad_line("A definition gives one value, and this one has a comma with nothing around it: a list is written in parentheses, NAME = (1, 2) or F(x) = (x, 2), and each definition is on a line of its own.")) :- !,
    (   is_function_call_pattern(LHS, _, _) -> true ; check_definition_lhs(LHS) ).
classify_statement(_, Type, _, bad_line(Msg)) :-
    (   Type = func_type(_, _)
    ->  Msg = "Under a function's header, function(..).T:, the line is a definition, F(x) = ..; this one defines nothing."
    ;   Msg = "A block under a type's header (f64:, list:, graph:, ...), or with no header right above it, is a definition, NAME = ..; this one defines nothing."
    ).

check_definition_lhs(LHS) :-
    (   lhs_name_form(LHS)
    ->  true
    ;   lhs_name_message(LHS, Msg),
        throw(error(definition_name, context(definition, Msg)))
    ).

lhs_name_form(symbol(_)).
lhs_name_form(styled_var(K, _)) :-
    \+ memberchk(K, [small, underparen, underbrack, overbrack, underbrace]).
lhs_name_form(subscript(Base, Sub)) :- lhs_name_form(Base), whole_access(Sub).

whole_access(Sub) :-
    flatten_comma_to_list(Sub, Entries),
    maplist(bare_placeholder, Entries).

bare_placeholder(styled_var(Kind, Inner)) :-
    ( Inner = symbol(Name) -> true ; Name = Inner ),
    atom(Name),
    member(Kind-Word, [small-idx, underparen-node, underbrack-edge, overbrack-weight]),
    atom_concat(Word, Rest, Name),
    atom_codes(Rest, Codes),
    forall(member(C, Codes), code_type(C, digit)).

lhs_letters(symbol(L), [L], no_call) :- atom_length(L, 1).
lhs_letters(func_call(F, _, _, _), [F], call) :- atom(F), atom_length(F, 1).
lhs_letters(Product, Ls, Call) :-
    ( Product = beside(A, B) ; Product = bin_op('*', A, B) ), !,
    lhs_letters(A, La, no_call),
    lhs_letters(B, Lb, Call),
    append(La, Lb, Ls).

lhs_name_message(LHS, Msg) :-
    lhs_letters(LHS, Letters, Call), Letters = [_,_|_], !,
    atomic_list_concat(Letters, Word),
    atomic_list_concat(Letters, ' \\cdot ', Product),
    (   Call == call
    ->  format(atom(Msg), 'The left side of a definition must be a name, but ~w(...) is ~w(...): touching letters multiply, and a function of several letters is written in a style, \\mathrm{~w}.', [Word, Product, Word])
    ;   format(atom(Msg), 'The left side of a definition must be a name, but ~w is ~w: touching letters multiply, and a name of several letters is written in a style, \\mathrm{~w}.', [Word, Product, Word])
    ).
lhs_name_message(func_call(_, _, _, _), 'The left side of a function\'s definition is its name with its parameters in parentheses, F(x) = .., and the name has no power, no prime and nothing below it.') :- !.
lhs_name_message(styled_var(K, Inner), Msg) :-
    memberchk(K, [small, underparen, underbrack, overbrack, underbrace]), !,
    ( Inner = symbol(I) -> true ; I = Inner ),
    format(atom(Msg), 'The left side of a definition must be a name, and \\~w{~w} is a placeholder.', [K, I]).
lhs_name_message(subscript(Base, Sub), Msg) :-
    lhs_name_form(Base), has_placeholder(Sub), !,
    extract_var_name(Base, Name),
    format(atom(Msg), 'The left side of a definition must be a name, and a position of ~w is not one: a definition gives ~w its whole value, ~w = VALUE.', [Name, Name, Name]).
lhs_name_message(LHS, Msg) :-
    LHS = derivative(_, _), !,
    Msg = 'The left side of a definition must be a name, and a derivative is not one.'.
lhs_name_message(_, 'The left side of a definition must be a name: a letter, or a name in a style (\\mathrm{..}, \\mathit{..}, ...); a name that shows a subscript is written whole in its style, \\mathrm{x_{1}}.').

has_placeholder(styled_var(K, _)) :- memberchk(K, [small, underparen, underbrack, overbrack, underbrace]), !.
has_placeholder(T) :- compound(T), T =.. [_|Args], member(A, Args), has_placeholder(A), !.

param_problem(_, [], _, Msg) :- !,
    Msg = "A function has parameters, F(x) = ..: F() = .. defines none (a value is a definition, NAME = ..).".
param_problem(_, Params, _, Msg) :-
    member(P, Params), \+ param_name_form(P), !,
    Msg = "A function's parameters are names; a name that shows a subscript is written whole in its style, \\mathrm{x_{1}}.".
param_problem(Name, Params, Types, Msg) :-
    is_list(Types), Types \== [],
    length(Params, NP), length(Types, NT), NP =\= NT, !,
    ( NP =:= 1 -> PW = "parameter" ; PW = "parameters" ),
    ( NT =:= 1 -> TW = "type" ; TW = "types" ),
    format(string(Msg), "~w has ~d ~w, and its header gives ~d ~w: the header gives each parameter its type, function(T1, T2, ..).T.", [Name, NP, PW, NT, TW]).

param_name_form(symbol(_)).
param_name_form(styled_var(_, _)).

check_bad_lines(Stmts) :-
    (   member(bad_line(Msg), Stmts)
    ->  throw(error(syntax_message, context(parse, Msg)))
    ;   true
    ).

describe_section([Stmt|Stmts]) -->
    [math_block(Content)],
    !,
    { 
        (   atom(Content) -> atom_string(Content, ContentStr) ; ContentStr = Content),
        (
            sub_string(ContentStr, Before, _, After, "\\colonequals"),
            Before > 0, After > 0,
            parse_describe_block_colonequals(Content, Name, Params, Constraints)
        ->  Stmt = describe_stmt(Name, Params, constraints(Constraints)),
            (   sub_string(ContentStr, _, _, _, "\\begin{tabular}")
            ->  true
            ;   ( nb_current(one_lines, OL) -> true ; OL = [] ),
                b_setval(one_lines, [Name-Constraints|OL])
            )
        ;
            one_line_description(ContentStr, Relation),
            one_line_relation(Relation, Name)
        ->  Stmt = describe_stmt(Name, Relation)
        ;   normalize_space(atom(Text), ContentStr),
            (   own_name_as_a_name(ContentStr, Own, Means)
            ->  format(atom(Msg), 'describe: "~w" describes ~w, which is reserved for ~w, and is not a name.', [Text, Own, Means])
            ;   atom_codes(Content, Codes), split_top_commas(Codes, 0, [], [_, _|_])
            ->  format(atom(Msg), 'describe: "~w" has a comma with nothing around it, and a description says one thing of one name: two are written in two blocks, \\[ .. \\] each.', [Text])
            ;   format(atom(Msg), 'describe: "~w" is not a description. A description says what a name is, as NAME \\in \\textsf{Int}, NAME > 3 or NAME \\sim \\mathcal{N}(0, 1), or is a table, NAME \\colonequals \\begin{tabular}{|l} NAMES \\\\ \\hline ROWS \\end{tabular}.', [Text])
            ),
            throw(error(describe_syntax, context(describe, Msg)))
        )
    },
    describe_section(Stmts).
describe_section([]) --> [].

region_table(describe_stmt(Name, _, constraints(Rows))) :-
    \+ ( nb_current(one_lines, OL), member(N-Row, OL), N-Row == Name-Rows ), !,
    ( nb_current(regions, Rs) -> true ; Rs = [] ),
    b_setval(regions, [Name-Rows|Rs]).
region_table(_) :-
    throw(error(describe_syntax, context(describe, 'describe.region: has a line that is not a table. Under it is the region of an integral, NAME \\colonequals \\begin{tabular}{|l} x, y \\\\ \\hline 0 < x < 1 \\\\ 0 < y < x \\end{tabular}, each row a bound of a token; what else is said of a token goes under describe:.'))).

evaluator_section([Stmt|Stmts]) -->
    [math_block(Content)],
    !,
    {   (   atom(Content) -> atom_string(Content, ContentStr) ; ContentStr = Content),
        (   sub_string(ContentStr, Before, _, After, "\\colonequals"),
            Before > 0, After > 0,
            parse_evaluator_table(Content, Name, Order, Constraints)
        ->  Stmt = describe_stmt(Name, [], constraints(Constraints)),
            ( nb_current(evaluators, Es) -> true ; Es = [] ),
            b_setval(evaluators, [evaluator(Name, Constraints, Order)|Es])
        ;   normalize_space(atom(Text), ContentStr),
            format(atom(Msg), 'evaluator: "~w" is not an evaluator: one is written NAME \\colonequals \\begin{tabular}{|l} ORDER \\\\ \\hline RULES \\end{tabular}.', [Text]),
            throw(error(evaluator_syntax, context(evaluator, Msg)))
        )
    },
    evaluator_section(Stmts).
evaluator_section([]) --> [].

one_line_description(Str, rel_op(Op, L, R)) :-
    string_codes(Str, Codes),
    describe_in_split(Codes, 0, LeftCodes, Op, RightCodes),
    string_codes(LeftStr, LeftCodes),
    catch(parse_math_string(LeftStr, program([L])), _, fail),
    one_operand(L),
    string_codes(RightStr0, RightCodes),
    normalize_whitespace(RightStr0, RightStr),
    RightStr \= "",
    split_top_commas(RightCodes, 0, [], [_]),
    catch(( preprocess_string(RightStr, Pre),
            parse_math_string(Pre, program([R])) ), _, fail),
    !.
one_line_description(Str, Inner) :-
    string_codes(Str, Codes),
    split_top_commas(Codes, 0, [], [_]),
    preprocess_string(Str, Pre),
    parse_math_string(Pre, program([Inner])).

describe_in_split([0'\\, 0'i, 0'n|Rest], 0, [], '\\in', Rest) :-
    \+ ( Rest = [C|_], code_type(C, alpha) ), !.
describe_in_split([0'\\, 0'n, 0'o, 0't, 0'i, 0'n|Rest], 0, [], '\\notin', Rest) :-
    \+ ( Rest = [C|_], code_type(C, alpha) ), !.
describe_in_split([0'{|Cs], D, [0'{|L], Op, R) :- !, D1 is D + 1, describe_in_split(Cs, D1, L, Op, R).
describe_in_split([0'}|Cs], D, [0'}|L], Op, R) :- !, D1 is D - 1, describe_in_split(Cs, D1, L, Op, R).
describe_in_split([0'\\, C|Cs], D, [0'\\, C|L], Op, R) :- !, describe_in_split(Cs, D, L, Op, R).
describe_in_split([C|Cs], D, [C|L], Op, R) :- describe_in_split(Cs, D, L, Op, R).

one_operand(T) :- \+ T = bin_op(_, _, _), \+ T = beside(_, _), \+ T = rel_op(_, _, _), \+ T = logic_op(_, _, _),
    \+ T = tuple(_).

system_error(Msg) :-
    throw(error(system_syntax, context(system, Msg))).

system_name_text(Content, Name) :-
    atom_string(Content, S),
    sub_string(S, B, _, _, "\\colonequals"), !,
    sub_string(S, 0, B, _, Before),
    normalize_space(atom(Name), Before),
    Name \== ''.

parse_system_block(Content, FuncNames, system_def(Name, Header, Rows)) :-
    atom_string(Content, S),
    (   sub_string(S, B, _, A, "\\colonequals"), B > 0
    ->  true
    ;   system_error('system: a system is written NAME \\colonequals \\begin{tabular}{|l} ROWS \\end{tabular}.')
    ),
    sub_string(S, 0, B, _, NamePart),
    sub_string(S, _, A, 0, RHS),
    normalize_space(atom(NameAtom), NamePart),
    (   NameAtom \== '',
        catch(parse_math_string(NameAtom, program([NameAST])), _, fail),
        ( NameAST = styled_var(_, _) ; NameAST = symbol(_) )
    ->  extract_var_name(NameAST, Name)
    ;   normalize_space(atom(NameShown), NamePart),
        format(atom(MN), 'system: "~w" is not a name.', [NameShown]),
        system_error(MN)
    ),
    normalize_space(string(RHSN), RHS),
    (   string_concat("\\begin{tabular}{|l}", Rest1, RHSN),
        string_concat(Body, "\\end{tabular}", Rest1)
    ->  true
    ;   format(atom(MT), 'system ~w: the rows go in \\begin{tabular}{|l} ... \\end{tabular}, one per line, separated by \\\\.', [Name]),
        system_error(MT)
    ),
    split_on_double_backslash(Body, Lines0),
    exclude(empty_string, Lines0, Lines1),
    (   find_hline_split(Lines1, HeaderLines0, Lines)
    ->  exclude(empty_string, HeaderLines0, HeaderLines)
    ;   format(atom(MH), 'system ~w: the table starts with its token line, then \\hline, then the rows.', [Name]),
        system_error(MH)
    ),
    (   HeaderLines = [HeaderLine]
    ->  true
    ;   format(atom(MH1), 'system ~w: the tokens go on one line above \\hline, separated by commas.', [Name]),
        system_error(MH1)
    ),
    parse_system_header(Name, FuncNames, HeaderLine, Header),
    (   Lines == []
    ->  format(atom(ME), 'system ~w has no rows.', [Name]),
        system_error(ME)
    ;   true
    ),
    foldl(parse_system_row(Name, FuncNames), Lines, Rows, 1, _).

parse_system_header(SysName, FuncNames, Line, Header) :-
    (   catch(( preprocess_with_context(Line, FuncNames, P),
                parse_math_string(P, program([AST])) ), _, fail)
    ->  true
    ;   format(string(What), "The token line of the system ~w", [SysName]),
        unreadable(Line, What)
    ),
    system_comma_items(AST, Items),
    maplist(system_header_entry(SysName), Items, Header),
    findall(N, member(tok(N, _), Header), Names),
    (   msort(Names, Sorted), sort(Names, Unique), Sorted \== Unique
    ->  format(atom(MD), 'system ~w: a token is listed twice in its token line.', [SysName]),
        system_error(MD)
    ;   true
    ).

system_comma_items(bin_op(',', L, R), Items) :- !,
    system_comma_items(L, LI),
    system_comma_items(R, RI),
    append(LI, RI, Items).
system_comma_items(tuple(Elems), Elems) :- !.
system_comma_items(X, [X]).

system_header_entry(SysName, Entry, tok(Name, Labels)) :-
    (   Entry = spawn_count(Tok, Count),
        system_target_token(Tok, Tok),
        Tok \= subscript(_, _)
    ->  extract_var_name(Tok, Name),
        Labels = Count
    ;   system_target_token(Entry, Entry),
        Entry \= subscript(_, _)
    ->  extract_var_name(Entry, Name),
        Labels = none
    ;   format(atom(M), 'system ~w: each entry of the token line is a token, TOKEN, or a token with its spawns, TOKEN_{\\circ N}; one here is neither.', [SysName]),
        system_error(M)
    ).

parse_system_row(SysName, FuncNames, Line, row(Target, Rate), N, N1) :-
    N1 is N + 1,
    (   has_hline(Line)
    ->  format(atom(MH), 'system ~w, row ~w: a system has no header row, so no \\hline; every row is TOKEN^{\\prime} \\leftharpoonup RATE.', [SysName, N]),
        system_error(MH)
    ;   true
    ),
    (   catch(( preprocess_with_context(Line, FuncNames, P),
                parse_math_string(P, program([AST])) ), _, fail)
    ->  true
    ;   format(string(What), "Row ~w of the system ~w", [N, SysName]),
        unreadable(Line, What)
    ),
    (   AST = rel_op('\\leftharpoonup', LHS, RHS)
    ->  true
    ;   format(atom(MR), 'system ~w, row ~w: every row is TOKEN^{\\prime} \\leftharpoonup RATE (one contribution to that token''s rate); got: ~w', [SysName, N, Line]),
        system_error(MR)
    ),
    (   LHS = derivative(Target, number(1))
    ->  true
    ;   LHS = derivative(_, number(K))
    ->  format(atom(MK), 'system ~w, row ~w: a row gives a rate (a first derivative), so its token takes one prime, not ~w.', [SysName, N, K]),
        system_error(MK)
    ;   format(atom(ML), 'system ~w, row ~w: the left side is a token with a prime, TOKEN^{\\prime}; got: ~w', [SysName, N, Line]),
        system_error(ML)
    ),
    (   system_target_token(Target, _)
    ->  true
    ;   format(atom(MT), 'system ~w, row ~w: the primed side must be a token, or a position of a family of tokens, TOKEN_{\\small{idx}}; got: ~w', [SysName, N, Line]),
        system_error(MT)
    ),
    (   misplaced_mid(RHS)
    ->  format(atom(MF), 'system ~w, row ~w: \\mid is written only inside \\lbrace .. \\rbrace and \\Pr(..). A rate that applies only in some places is written \\begin{cases} RATE & \\operatorname{if} (CONDITION) \\\\ 0 & \\operatorname{otherwise} \\end{cases}', [SysName, N]),
        system_error(MF)
    ;   Rate = RHS
    ).

system_target_token(styled_var(Style, N), styled_var(Style, N)) :-
    \+ memberchk(Style, [small, underparen, underbrack, overbrack, underbrace, textit]).
system_target_token(symbol(S), symbol(S)).
system_target_token(subscript(Base, _), Tok) :-
    system_target_token(Base, Tok).

system_header_to_json(tok(Name, Labels), json([token=NameStr, labels=LJ])) :-
    atom_string(Name, NameStr),
    (   Labels == none
    ->  LJ = @(null)
    ;   ast_to_json(Labels, LJ)
    ).

system_row_to_json(row(Target, Rate), json([target=TJ, rate=RJ])) :-
    ast_to_json(Target, TJ),
    ast_to_json(Rate, RJ).

parse_describe_block_colonequals(Content, Name, Params, Constraints) :-
    atom_string(Content, ContentStr),
    sub_string(ContentStr, Before, _, After, "\\colonequals"),
    sub_string(ContentStr, 0, Before, _, NamePart),
    sub_string(ContentStr, _, After, 0, RHSPart),
    normalize_whitespace(NamePart, NameClean),
    NameClean \= "",
    atom_string(NameAtom, NameClean),
    parse_math_string(NameAtom, program([NameAST])),
    check_definition_lhs(NameAST),
    extract_var_name(NameAST, Name),
    parse_tabular_constraints(RHSPart, Name, Params, Constraints).

parse_evaluator_table(Content, Name, Order, Constraints) :-
    atom_string(Content, ContentStr),
    sub_string(ContentStr, Before, _, After, "\\colonequals"),
    sub_string(ContentStr, 0, Before, _, NamePart),
    sub_string(ContentStr, _, After, 0, RHSPart),
    normalize_whitespace(NamePart, NameClean),
    NameClean \= "",
    atom_string(NameAtom, NameClean),
    parse_math_string(NameAtom, program([NameAST])),
    check_definition_lhs(NameAST),
    extract_var_name(NameAST, Name),
    table_lines(RHSPart, evaluator, Name, AllLines),
    one_hline(AllLines, evaluator, Name),
    (   find_hline_split(AllLines, OrderLines0, RuleLines)
    ->  true
    ;   atom_string(Name, NS0),
        format(atom(Msg0), 'evaluator ~w has no \\hline: its order of operations is the one row above an \\hline, its rules the rows below it: (A \\rightarrowtriangle B) \\prec C \\\\ \\hline RULES.', [NS0]),
        throw(error(evaluator_syntax, context(evaluator, Msg0)))
    ),
    exclude(==(""), OrderLines0, OrderLines),
    (   OrderLines = [OrderLine]
    ->  true
    ;   atom_string(Name, NS), length(OrderLines, NO),
        format(atom(Msg), 'evaluator ~w: ~w rows above its \\hline: its order of operations is one row, the only one above the \\hline, as (A \\rightarrowtriangle B) \\prec C \\\\ \\hline RULES.', [NS, NO]),
        throw(error(evaluator_syntax, context(evaluator, Msg)))
    ),
    (   parse_single_constraint(OrderLine, constraint(Order))
    ->  true
    ;   atom_string(Name, NS),
        format(string(What), "The order of operations of the evaluator ~w", [NS]),
        unreadable(OrderLine, What)
    ),
    parse_constraint_rows(RuleLines, Name, 2, Constraints).

parse_tabular_constraints(RHSStr, Name, Params, Constraints) :-
    normalize_whitespace(RHSStr, Trimmed),
    (   Trimmed = ""
    ->  table_error(describe, Name, 'nothing follows its \\colonequals')
    ;   has_table(Trimmed)
    ->  table_lines(Trimmed, describe, Name, AllLines),
        one_hline(AllLines, describe, Name),
        (   find_hline_split(AllLines, ParamLines, ConstraintLines)
        ->  header_names(ParamLines, Name, Params)
        ;   Params = [], ConstraintLines = AllLines
        ),
        (   member(Line, ConstraintLines), \+ empty_string(Line)
        ->  true
        ;   table_error(describe, Name, 'its table has no rows')
        ),
        parse_constraint_rows(ConstraintLines, Name, 1, Constraints)
    ;   Params = [],
        parse_constraint_rows([Trimmed], Name, 1, Constraints)
    ).

has_table(Str) :-
    member(Env, ["tabular", "array", "tabularx", "longtable", "table"]),
    member(Mark, ["\\begin{", "\\end{"]),
    string_concat(Mark, Env, Open),
    sub_string(Str, _, _, _, Open), !.

table_lines(Str0, Section, Name, Lines) :-
    normalize_whitespace(Str0, Str),
    (   sub_string(Str, Start, _, _, "\\begin{"), !
    ->  true
    ;   table_error(Section, Name, 'its table has no \\begin{tabular}{|l}')
    ),
    (   Start =:= 0 -> true
    ;   table_error(Section, Name, 'there is something before its table')
    ),
    (   string_concat("\\begin{tabular}", Rest0, Str) -> normalize_whitespace(Rest0, Rest)
    ;   table_error(Section, Name, 'a table is written with \\begin{tabular}, and no other environment')
    ),
    (   ( string_concat("{|l}", Rest1, Rest) ; string_concat("{|}", Rest1, Rest) ) -> true
    ;   table_error(Section, Name, 'a table has one column, \\begin{tabular}{|l}')
    ),
    (   sub_string(Rest1, BeforeEnd, _, AfterEnd, "\\end{tabular}") -> true
    ;   table_error(Section, Name, 'its table has no \\end{tabular}')
    ),
    (   AfterEnd =:= 0 -> true
    ;   table_error(Section, Name, 'there is something after its table\'s \\end{tabular}')
    ),
    sub_string(Rest1, 0, BeforeEnd, _, Body),
    split_on_double_backslash(Body, Lines).

table_error(Section, Name, What) :-
    atom_string(Name, NS),
    (   Section == evaluator
    ->  Shape = 'NAME \\colonequals \\begin{tabular}{|l} ORDER \\\\ \\hline RULES \\end{tabular}', Functor = evaluator_syntax
    ;   Shape = 'NAME \\colonequals \\begin{tabular}{|l} NAMES \\\\ \\hline ROWS \\end{tabular}', Functor = describe_syntax
    ),
    format(atom(Msg), '~w ~w: ~w. It is written ~w.', [Section, NS, What, Shape]),
    throw(error(Functor, context(Section, Msg))).

one_hline(Lines, Section, Name) :-
    include(has_hline, Lines, With),
    (   With = [_, _|_]
    ->  table_error(Section, Name, 'its table has more than one \\hline')
    ;   With = [Line], normalize_whitespace(Line, Trimmed), \+ string_concat("\\hline", _, Trimmed)
    ->  table_error(Section, Name, 'its \\hline is not at the start of a line, after \\\\')
    ;   true
    ).

has_hline(Str) :-
    sub_string(Str, _, _, After, "\\hline"),
    (   After =:= 0
    ->  true
    ;   sub_string(Str, _, 1, After1, C), After1 =:= After - 1,
        \+ char_type(C, alpha)
    ), !.

header_names(Lines0, Name, Params) :-
    exclude(empty_string, Lines0, Lines),
    (   Lines = [Line]
    ->  true
    ;   Lines = []
    ->  table_error(describe, Name, 'there are no names above its \\hline')
    ;   table_error(describe, Name, 'there is more than one line above its \\hline: its names go on one, separated by commas')
    ),
    normalize_whitespace(Line, Trimmed),
    (   string_concat("{", Inner0, Trimmed), string_concat(Inner, "}", Inner0) -> true ; Inner = Trimmed ),
    (   catch(parse_math_string(Inner, program([AST])), _, fail),
        extract_param_names(AST, Params)
    ->  true
    ;   format(atom(What), 'above its \\hline go names, separated by commas, and "~w" is not that', [Trimmed]),
        table_error(describe, Name, What)
    ).

parse_constraint_rows([], _, _, []).
parse_constraint_rows([Line|Lines], Name, N, [C|Cs]) :-
    parse_constraint_row(Line, Name, N, C),
    N1 is N + 1,
    parse_constraint_rows(Lines, Name, N1, Cs).

parse_constraint_row(Line, Name, N, C) :-
    normalize_whitespace(Line, Trimmed),
    (   parse_single_constraint(Trimmed, C)
    ->  true
    ;   format(string(What), "Row ~w of the table ~w", [N, Name]),
        unreadable(Trimmed, What)
    ).

find_hline_split(Lines, ParamLines, ConstraintLines) :-
    append(ParamLines, [HLine|Rest], Lines),
    has_hline(HLine),
    !,
    sub_string(HLine, _, _, After, "\\hline"), !,
    sub_string(HLine, _, After, 0, AfterContent0),
    normalize_whitespace(AfterContent0, AfterContent),
    exclude(empty_string, [AfterContent|Rest], ConstraintLines).

empty_string("").
empty_string(S) :- normalize_whitespace(S, "").

extract_param_names(tuple(Elems), Names) :-
    !,
    maplist(extract_param_names, Elems, NestedNames),
    append(NestedNames, Names).
extract_param_names(bin_op(',', L, R), Names) :-
    !,
    extract_param_names(L, LNames),
    extract_param_names(R, RNames),
    append(LNames, RNames, Names).
extract_param_names(symbol(S), [Name]) :-
    !, atom_string(S, Name).
extract_param_names(styled_var(Style, S), [Name]) :-
    !, format(atom(NameAtom), '\\~w{~w}', [Style, S]),
    atom_string(NameAtom, Name).

parse_single_constraint(StmtStr, constraint(rel_op('\\Rsh', L, R))) :-
    normalize_whitespace(StmtStr, Trimmed),
    Trimmed \= "",
    split_at_rsh(Trimmed, LS, RS),
    LS \= "", RS \= "",
    catch(
        (   preprocess_string(LS, LP),
            parse_math_string(LP, program([L])),
            preprocess_string(RS, RP),
            parse_math_string(RP, program([R]))
        ),
        _,
        fail
    ),
    !.
parse_single_constraint(StmtStr, constraint(AST)) :-
    normalize_whitespace(StmtStr, Trimmed),
    Trimmed \= "",
    catch(
        (   preprocess_string(Trimmed, Preprocessed),
            parse_math_string(Preprocessed, program([AST]))
        ),
        _,
        fail
    ),
    !.

split_at_rsh(Str, Left, Right) :-
    string_codes(Str, Cs),
    rsh_scan(Cs, 0, 0, [], LeftCs, RightCs),
    !,
    string_codes(L0, LeftCs), string_codes(R0, RightCs),
    normalize_whitespace(L0, Left), normalize_whitespace(R0, Right).

rsh_scan([0'\\, 0'R, 0's, 0'h|Rest], 0, 0, Acc, L, Rest) :-
    \+ ( Rest = [C|_], code_type(C, alpha) ),
    !,
    reverse(Acc, L).
rsh_scan([0'\\, C|Rest], B, P, Acc, L, R) :-
    \+ code_type(C, alpha),
    !,
    rsh_scan(Rest, B, P, [C, 0'\\|Acc], L, R).
rsh_scan([C|Rest], B, P, Acc, L, R) :-
    (   C =:= 0'{ -> B1 is B + 1, P1 = P
    ;   C =:= 0'} -> B1 is B - 1, P1 = P
    ;   B =:= 0, C =:= 0'( -> B1 = B, P1 is P + 1
    ;   B =:= 0, C =:= 0') -> B1 = B, P1 is P - 1
    ;   B1 = B, P1 = P
    ),
    rsh_scan(Rest, B1, P1, [C|Acc], L, R).

split_on_double_backslash(Str, Parts) :-
    string_codes(Str, Codes),
    split_dbs_nested(Codes, 0, [], PartCodes),
    maplist(codes_to_trimmed_string, PartCodes, Parts).

split_dbs_nested([], _Depth, Acc, [Acc]).

split_dbs_nested([0'\\,0'b,0'e,0'g,0'i,0'n,0'{ | Rest], Depth, Acc, Parts) :-
    !,
    NewDepth is Depth + 1,
    append(Acc, [0'\\,0'b,0'e,0'g,0'i,0'n,0'{], NewAcc),
    split_dbs_nested(Rest, NewDepth, NewAcc, Parts).

split_dbs_nested([0'\\,0'e,0'n,0'd,0'{ | Rest], Depth, Acc, Parts) :-
    Depth > 0,
    !,
    NewDepth is Depth - 1,
    append(Acc, [0'\\,0'e,0'n,0'd,0'{], NewAcc),
    split_dbs_nested(Rest, NewDepth, NewAcc, Parts).

split_dbs_nested([0'\\, 0'\\ | Rest], 0, Acc, [Acc | More]) :-
    !,
    split_dbs_nested(Rest, 0, [], More).

split_dbs_nested([0'\\, 0'\\ | Rest], Depth, Acc, Parts) :-
    Depth > 0,
    !,
    append(Acc, [0'\\, 0'\\], NewAcc),
    split_dbs_nested(Rest, Depth, NewAcc, Parts).

split_dbs_nested([C | Rest], Depth, Acc, Parts) :-
    append(Acc, [C], NewAcc),
    split_dbs_nested(Rest, Depth, NewAcc, Parts).

codes_to_trimmed_string(Codes, Trimmed) :-
    string_codes(S, Codes),
    normalize_whitespace(S, Trimmed).

normalize_whitespace(Str, Trimmed) :-
    (atom(Str) -> atom_string(Str, S) ; S = Str),
    split_string(S, "", " \t\n\r", [Trimmed]).

one_line_relation(rel_op('\\in', LHS, RHS), Name) :-
    !,
    token_named(LHS, Name),
    described_in(RHS).
one_line_relation(rel_op(Op, LHS, RHS), Name) :-
    memberchk(Op, ['<', '>', '\\leq', '\\geq', '\\le', '\\ge']),
    !,
    (   token_named(LHS, Name)
    ->  true
    ;   token_named(RHS, Name)
    ->  true
    ;   RHS = rel_op(Op2, Mid, _),
        memberchk(Op2, ['<', '>', '\\leq', '\\geq', '\\le', '\\ge']),
        token_named(Mid, Name)
    ).
one_line_relation(rel_op(Op, LHS, _), Name) :-
    memberchk(Op, ['\\notin', '\\neq', '\\sim']),
    !,
    token_named(LHS, Name).
one_line_relation(logic_op(Op, LHS, _), Name) :-
    memberchk(Op, ['\\land', '\\lor']),
    !,
    token_named(LHS, Name).

token_named(subscript(_, _), _) :- !, fail.
token_named(LHS, Name) :-
    extract_var_name(LHS, Name),
    atom(Name).

described_in(string(_)) :- !.
described_in(set(Elems)) :-
    !,
    maplist(described_set_element, Elems).
described_in(_).

described_set_element(string(_)).
described_set_element(string_literal(_)).
described_set_element(styled_var(_, _)).
described_set_element(symbol(_)).

extract_token_names(square_bracket(_), _, _) :- !,
    throw(error(syntax_message, context(parse,
        "A token: section names its tokens without brackets."))).
extract_token_names(AST, Content, Names) :-
    flatten_comma_to_list(AST, Items),
    (   maplist(token_item_name, Items, Names)
    ->  true
    ;   atom_codes(Content, Codes),
        split_top_commas(Codes, 0, [], Pieces),
        nth1(K, Items, Item), \+ token_item_name(Item, _),
        nth1(K, Pieces, Piece), piece_text(Piece, Text)
    ->  format(string(Msg), "A token: section names its tokens separated by commas, and ~w is not a name.", [Text]),
        throw(error(syntax_message, context(parse, Msg)))
    ).

token_item_name(symbol(S), S).
token_item_name(styled_var(Style, symbol(Name)), FullName) :- !,
    token_item_name(styled_var(Style, Name), FullName).
token_item_name(styled_var(Style, Name), FullName) :-
    format(atom(FullName), '\\~w{~w}', [Style, Name]).

is_function_call_pattern(func_call(Name, Args, none, none), FuncName, Args) :-
    \+ atom_concat(_, '\'', Name),
    normalize_func_name(Name, FuncName).

normalize_func_name(Name, Name) :- atom(Name), !.
normalize_func_name(Name, Atom) :- atom_string(Name, Str), atom_string(Atom, Str).

extract_var_name(symbol(Name), NormName) :- 
    !,
    normalize_name(Name, NormName).
extract_var_name(styled_var(Style, Name), FullName) :- 
    !,
    format(atom(FullName), '\\~w{~w}', [Style, Name]).
extract_var_name(subscript(Base, Sub), Name) :-
    whole_access(Sub), !,
    extract_var_name(Base, Name).
extract_var_name(string(_), _) :- !, fail.
extract_var_name(string_literal(_), _) :- !, fail.

extract_var_name(AST, AST).

normalize_name(Name, Name) :- atom(Name), \+ atom_concat('\\', _, Name), !.
normalize_name(Name, Norm) :- 
    atom(Name), 
    atom_string(Name, Str),
    atom_string(Norm, Str).

parse_data_block(Content, Files, Stmt) :-
    preprocess_string(Content, Preprocessed),
    one_definition(Content, Preprocessed, AST),
    classify_statement(AST, simple(f64), Files, Stmt).

parse_output_block(Content, FuncNames, Exprs) :-
    (   one_line_of_math(Content, FuncNames, AST)
    ->  extract_expr_list(AST, Exprs)
    ;   atom_codes(Content, Codes),
        split_top_commas(Codes, 0, [], Pieces),
        nth1(K, Pieces, Piece),
        atom_codes(Text, Piece),
        \+ one_line_of_math(Text, FuncNames, _)
    ->  format(string(What), "Output ~d", [K]),
        (   Pieces = [_, _|_], forall(member(C, Piece), ascii_space(C))
        ->  format(string(Msg), "~w is empty: a comma stands between two outputs, and there is none before the first or after the last.", [What]),
            throw(error(syntax_message, context(parse, Msg)))
        ;   cannot_read(Text, What)
        )
    ;   cannot_read(Content, "The output: section")
    ).

one_line_of_math(Text, FuncNames, AST) :-
    preprocess_with_context(Text, FuncNames, Preprocessed),
    parse_math_string(Preprocessed, program(ASTs)),
    ASTs = [AST].

unreadable(Text, What) :-
    catch(( preprocess_string(Text, P), parse_math_string(P, _) ), error(_, context(parse, Why)), true),
    nonvar(Why),
    !,
    format(string(Msg), "~w could not be read: ~w. ~w", [What, Text, Why]),
    throw(error(syntax_message, context(parse, Msg))).
unreadable(Text, What) :- cannot_read(Text, What).

cannot_read(Content, What) :-
    shown_text(Content, ""), !,
    format(string(Msg), "~w is empty.", [What]),
    throw(error(syntax_message, context(parse, Msg))).
cannot_read(Content, What) :-
    shown_text(Content, Shown),
    (   why_unread(Shown, Why)
    ->  cannot_read_shown(Shown, What, Why)
    ;   format(string(Msg), "~w could not be read: ~w", [What, Shown]),
        throw(error(syntax_message, context(parse, Msg)))
    ).

cannot_read(Content, What, Else) :-
    shown_text(Content, Shown),
    ( why_unread(Shown, Why) -> true ; Why = Else ),
    cannot_read_shown(Shown, What, Why).

cannot_read_shown(Shown, What, Why) :-
    format(string(Msg), "~w could not be read, since ~w: ~w", [What, Why, Shown]),
    throw(error(syntax_message, context(parse, Msg))).

shown_text(Content, Shown) :-
    unseal_term(Content, Shown0),
    ( atomic(Shown0) -> atom_string(Shown0, Shown1) ; term_string(Shown0, Shown1) ),
    normalize_space(string(Shown), Shown1).

why_unread(Shown, Why) :-
    own_name_as_a_name(Shown, Own, Means), !,
    format(string(Why), "~w is reserved for ~w, and is not a name", [Own, Means]).
why_unread(Shown, Why) :-
    outside_texts(Shown, Math),
    (   sub_string(Math, _, _, _, "/")
    ->  Why = "/ is not division (a quotient is \\frac{a}{b}, or a \\div b)"
    ;   sub_string(Math, _, _, _, "*")
    ->  Why = "* is not multiplication (a product is a \\cdot b, or a \\times b)"
    ;   written_otherwise(Math, Sign, Hint)
    ->  format(string(Why), "~w is not used (~w)", [Sign, Hint])
    ;   string_codes(Math, Cs), unpaired(Cs, [], Problem)
    ->  Why = Problem
    ;   sub_string(Math, _, _, _, "\\int"), \+ sub_string(Math, _, _, _, "\\mathrm{d}")
    ->  Why = "an integral ends with its variable, as in \\int_{0}^{1} x \\mathrm{d}x"
    ;   member(Int, ["\\iint", "\\iiint"]), sub_string(Math, _, _, _, Int), \+ sub_string(Math, _, _, _, "\\mathrm{d}")
    ->  format(string(Why), "~w ends with its variables, as in \\iint_{(x, y) \\in R} (x \\cdot y) \\mathrm{d}x \\mathrm{d}y", [Int])
    ;   misplaced_sign(Math, Problem)
    ->  Why = Problem
    ).

unpaired([], [Open|_], Why) :- !,
    format(string(Why), "~w is never closed", [Open]).
unpaired([0'\\, 0'b, 0'o, 0'l, 0'd, 0'{|Cs], Stack, Why) :-
    append(Inner, [0'}|Rest], Cs), !,
    format(string(Name), "\\bold{~s}", [Inner]),
    unpaired_mark(Name, Rest, Stack, Why).
unpaired([0'\\, L|Cs], Stack, Why) :-
    show_cmd_letters([L|Cs], Letters, Rest), Letters \== [], !,
    atom_codes(Cmd, Letters),
    (   memberchk(Cmd, [left, right]), Rest = [C|Rest1]
    ->  format(string(Name), "\\~w~c", [Cmd, C])
    ;   memberchk(Cmd, [begin, 'end']), append(Env, [0'}|Rest1], Rest)
    ->  format(string(Name), "\\~w~s}", [Cmd, Env])
    ;   format(string(Name), "\\~w", [Cmd]), Rest1 = Rest
    ),
    unpaired_mark(Name, Rest1, Stack, Why).
unpaired([0'\\, _|Cs], Stack, Why) :- !, unpaired(Cs, Stack, Why).
unpaired([C|Cs], Stack, Why) :-
    string_codes(Name, [C]),
    unpaired_mark(Name, Cs, Stack, Why).

unpaired_mark(Name, Rest, Stack, Why) :-
    (   closed_by(Name, _)
    ->  unpaired(Rest, [Name|Stack], Why)
    ;   Stack = [Open|Below], closed_by(Open, Closers), memberchk(Name, Closers)
    ->  unpaired(Rest, Below, Why)
    ;   closed_by(_, Closers), memberchk(Name, Closers)
    ->  (   Stack = [Open|_]
        ->  format(string(Why), "~w is never closed (a ~w comes first)", [Open, Name])
        ;   format(string(Why), "~w closes nothing", [Name])
        )
    ;   unpaired(Rest, Stack, Why)
    ).

last_command(Math, Cmd) :-
    string_codes(Math, Cs), reverse(Cs, Rev),
    take_letters(Rev, Letters, [0'\\|_]), Letters \== [],
    reverse(Letters, Name), atom_codes(Cmd, [0'\\|Name]).

take_letters([C|Cs], [C|Ls], Rest) :- code_type(C, alpha), !, take_letters(Cs, Ls, Rest).
take_letters(Rest, [], Rest).

closed_by("(", [")"]).
closed_by("[", ["]"]).
closed_by("{", ["}"]).
closed_by("\\lbrace", ["\\rbrace"]).
closed_by("\\langle", ["\\rangle"]).
closed_by("\\lfloor", ["\\rfloor", "\\rceil"]).
closed_by("\\lceil", ["\\rceil"]).
closed_by("\\lVert", ["\\rVert"]).
closed_by("\\llbracket", ["\\rrbracket"]).
closed_by("\\llparenthesis", ["\\rrparenthesis"]).
closed_by("\\left|", ["\\right|"]).
closed_by("\\left.", ["\\right|"]).
closed_by("\\bold{(}", ["\\bold{)}"]).
closed_by("\\bold{[}", ["\\bold{]}"]).
closed_by("\\bold{\\lbrace}", ["\\bold{\\rbrace}"]).
closed_by("\\bold{\\lfloor}", ["\\bold{\\rfloor}", "\\bold{\\rceil}"]).
closed_by("\\bold{\\lceil}", ["\\bold{\\rceil}"]).
closed_by("\\begin{pmatrix}", ["\\end{pmatrix}"]).
closed_by("\\begin{bmatrix}", ["\\end{bmatrix}"]).
closed_by("\\begin{cases}", ["\\end{cases}"]).
closed_by("\\begin{tabular}", ["\\end{tabular}"]).

misplaced_sign(Math, Why) :-
    last_command(Math, Cmd), written_form(Cmd, Form), !,
    format(string(Why), "~w by itself is nothing (it is written ~w)", [Cmd, Form]).
misplaced_sign(Math, Why) :-
    (   member(Sign, [",", "+", "-", "=", "<", ">", "^", "_"]), string_concat(_, Sign, Math)
    ;   last_command(Math, Sign), \+ ( closed_by(_, Closers), member(C, Closers), atom_string(Sign, C) ),
        ( operator_cmd(Sign) ; memberchk(Sign, ['\\lnot', '\\neg']) )
    ), !,
    format(string(Why), "~w has nothing after it", [Sign]).
misplaced_sign(Math, Why) :-
    (   member(Sign, [",", "=", "<", ">", "^", "_", "!"]), string_concat(Sign, _, Math)
    ;   string_codes(Math, [0'\\|Cs]), show_cmd_letters(Cs, Letters, _), Letters \== [],
        atom_codes(Sign, [0'\\|Letters]), operator_cmd(Sign), \+ written_form(Sign, _)
    ), !,
    format(string(Why), "~w has nothing before it", [Sign]).
misplaced_sign(Math, ", has nothing on one side of it") :-
    split_string(Math, "", "", [M]),
    member(P, [",,", ", ,", "(,", "( ,", ",)", ", )"]), sub_string(M, _, _, _, P), !.
misplaced_sign(Math, Why) :-
    member(P-Shown, ["()"-"()", "( )"-"()", "[]"-"[]", "[ ]"-"[]", "\\lVert\\rVert"-"\\lVert \\rVert", "\\lVert \\rVert"-"\\lVert \\rVert"]),
    sub_string(Math, _, _, _, P), !,
    format(string(Why), "~w has nothing in it (the empty list is \\emptyset)", [Shown]).
misplaced_sign(Math, "& is written only between the entries of a matrix's row, and between a value and its condition in \\begin{cases}") :-
    sub_string(Math, _, _, _, "&"), \+ sub_string(Math, _, _, _, "\\begin{"), !.
misplaced_sign(Math, "a row that \\\\ ends has another row after it, and an entry of a matrix has a value") :-
    split_string(Math, " ", "", Pieces), atomic_list_concat(Pieces, Close),
    member(P, ["&&", "&\\\\", "\\\\&", "\\\\\\\\", "&\\end{", "\\\\\\end{", "matrix}&", "matrix}\\\\", "matrix}\\end{", "cases}&", "cases}\\\\", "cases}\\end{"]),
    sub_string(Close, _, _, _, P), !.
misplaced_sign(Math, "\\begin{..} .. \\end{..} has nothing between it and what is next to it (a product is A \\cdot B)") :-
    sub_string(Math, _, _, A, "\\end{"), sub_string(Math, _, A, 0, After), string_codes(After, Cs),
    skip_group([0'{|Cs], 0, Rest0), drop_ws(Rest0, Rest),
    ( append(`\\begin{`, _, Rest) ; Rest = [C|_], ( code_type(C, digit) ; code_type(C, alpha) ; C == 0'( ) ), !.
misplaced_sign(Math, "a list is not multiplied by writing a value right next to it (a product with a list is written with \\cdot)") :-
    sub_string(Math, _, _, A, "\\rbrace"), sub_string(Math, _, A, 0, After), string_codes(After, Cs),
    drop_ws(Cs, [C|_]), ( code_type(C, digit) ; code_type(C, alpha) ; C == 0'( ), !.
misplaced_sign(Math, "\\\\ is written only between two rows of a table, a matrix or \\begin{cases}") :-
    sub_string(Math, _, _, _, "\\\\"), !.
misplaced_sign(Math, "\\log is written with its base in braces and its argument in parentheses, \\log_{2}(x)") :-
    sub_string(Math, _, _, _, "\\log_"), !.
misplaced_sign(Math, "\\frac and \\binom take two values, each in braces, \\frac{a}{b}") :-
    member(Cmd, ["\\frac", "\\binom"]), sub_string(Math, _, _, A, Cmd),
    sub_string(Math, _, A, 0, After), string_codes(After, Cs),
    \+ two_groups(Cs), !.
misplaced_sign(Math, "square brackets hold a statement, true or false, and a function's arguments are in parentheses") :-
    sub_string(Math, _, _, _, "}["), !.
misplaced_sign(Math, Why) :-
    member(Cmd-Why, ["\\langle"-"\\langle A, B \\rangle takes two values",
                     "\\lim"-"the body of \\lim is in parentheses right after it, \\lim_{x \\to 0} (x)",
                     "\\sum"-"the body of \\sum is in parentheses right after it, \\sum_{i=1}^{3} (i)",
                     "\\prod"-"the body of \\prod is in parentheses right after it, \\prod_{i=1}^{3} (i)"]),
    sub_string(Math, _, _, _, Cmd), !.
misplaced_sign(Math, "\\boxed{..} holds one command, as in \\boxed{\\sum}") :-
    sub_string(Math, _, _, A, "\\boxed"), sub_string(Math, _, A, 0, After),
    split_string(After, " ", "", Pieces), atomic_list_concat(Pieces, Close), atom_codes(Close, Cs),
    \+ ( append(`{\\`, Rest, Cs), show_cmd_letters(Rest, [_|_], [0'}|_]) ), !.
misplaced_sign(Math, "\\sqrt takes its value in braces, \\sqrt{x} or \\sqrt[3]{x}") :-
    sub_string(Math, _, _, A, "\\sqrt"), sub_string(Math, _, A, 0, After),
    string_codes(After, Cs), drop_ws(Cs, Cs1),
    ( Cs1 = [0'[|InOrder], append(_, [0']|Cs2], InOrder) -> true ; Cs2 = Cs1 ),
    \+ drop_ws(Cs2, [0'{|_]), !.
misplaced_sign(Math, "\\# is written with what it counts in parentheses, \\#(LIST)") :-
    sub_string(Math, _, _, _, "\\#"), !.
misplaced_sign(Math, "# is not used here (a comment is a line of its own, starting with # and outside every \\[ .. \\])") :-
    sub_string(Math, _, _, _, "#"), !.
misplaced_sign(Math, Why) :-
    string_codes(Math, Cs),
    member(C, Cs), memberchk(C, `;~@?:$`), !,
    format(string(Why), "~c is not used here", [C]).
misplaced_sign(Math, Why) :-
    string_codes(Math, Cs),
    append(_, [C0, C1, C2|_], [0' |Cs]), C1 == 0'.,
    \+ ( code_type(C0, digit), code_type(C2, digit) ), !,
    Why = "a number has a digit on each side of its point (0.5, 5.0)".
misplaced_sign(Math, "a number has a digit on each side of its point (0.5, 5.0)") :-
    string_concat(_, ".", Math), !.
misplaced_sign(Math, "two numbers have nothing between them (a product is a \\cdot b)") :-
    open_groups(Math, Opened), normalize_space(codes(Cs), Opened),
    append(_, [D1, 0' , D2|_], Cs), code_type(D1, digit), code_type(D2, digit), !.
misplaced_sign(Math, "\\mathrm{d} has the integral's variable right after it, a name, as in \\mathrm{d}x") :-
    sub_string(Math, _, _, A, "\\mathrm{d}"), sub_string(Math, _, A, 0, After), string_codes(After, Cs0),
    drop_ws(Cs0, Cs),
    \+ ( Cs = [C|_], ( C == 0'\\ ; code_type(C, alpha) ) ), !.
misplaced_sign(Math, "an integral has something between its bounds and its variable (with nothing to multiply, it is 1: \\int_{0}^{1} 1 \\mathrm{d}x)") :-
    sub_string(Math, _, _, A, "\\int"), sub_string(Math, _, A, 0, After),
    split_string(After, " ", "", Pieces), atomic_list_concat(Pieces, Close0), atom_codes(Close0, Cs0),
    after_bounds(Cs0, Cs), append(`\\mathrm{d}`, _, Cs), !.
misplaced_sign(Math, "an integral has one variable, \\int_{a}^{b} BODY \\mathrm{d}x, and one over a region has its variables after \\iint") :-
    sub_string(Math, _, _, _, "\\int"),
    aggregate_all(count, sub_string(Math, _, _, _, "int_"), Signs),
    aggregate_all(count, sub_string(Math, _, _, _, "\\mathrm{d}"), Vars), Vars > Signs, !.
misplaced_sign(Math, "a text, or a \\textsf{..}, is no number, and no value is written right after it to multiply it") :-
    string_codes(Math, Cs), append(_, [0xE003|After], Cs), drop_ws(After, [C|_]),
    ( code_type(C, digit) ; code_type(C, alpha) ; C == 0'( ), !.

two_groups(Cs0) :-
    drop_ws(Cs0, [0'{|Cs]), skip_group([0'{|Cs], 0, Rest), drop_ws(Rest, [0'{|_]).

after_bounds([S, 0'{|Cs], Rest) :- memberchk(S, `_^`), !,
    skip_group([0'{|Cs], 0, Rest0), after_bounds(Rest0, Rest).
after_bounds(Cs, Cs).

written_otherwise(Math, Sign, Hint) :-
    member(Sign-Hint, ["\""-"a text is \\text{..}", "'"-"a text is \\text{..}", "`"-"a text is \\text{..}",
                       "=="-"two values are compared with one =, [A = B]", "<="-"it is \\leq", ">="-"it is \\geq",
                       "&&"-"it is \\land", "||"-"or is \\lor, and a norm is \\lVert .. \\rVert",
                       "|"-"an absolute value is \\left| .. \\right|"]),
    sub_string(Math, _, _, _, Sign),
    \+ ( Sign == "|", ( sub_string(Math, _, _, _, "\\left|") ; sub_string(Math, _, _, _, "\\right|") ; sub_string(Math, _, _, _, "{|l}") ) ),
    !.

own_name_as_a_name(Text, "\\mathrm{d}", "the d of an integral, as in \\mathrm{d}x") :-
    sub_string(Text, _, _, A, "\\mathrm{d}"),
    sub_string(Text, _, A, 0, After0),
    normalize_space(string(After), After0),
    (   After = ""
    ;   member(P, ["=", ",", "(", ")", "\\in", "\\notin", "\\colonequals", "\\Rsh", "\\Mapsto", "\\prec", "\\sim"]),
        string_concat(P, _, After)
    ),
    !.
own_name_as_a_name(Text, "\\mathsf{T}", "the transpose, as in LIST^{\\mathsf{T}}") :-
    sub_string(Text, B, _, _, "\\mathsf{T}"),
    \+ ( B >= 2, B2 is B - 2, sub_string(Text, B2, 2, _, "^{") ),
    !.

outside_texts(Text, Math) :-
    string_codes(Text, Cs),
    drop_texts(Cs, Ms),
    string_codes(Math, Ms).
drop_texts([], []).
drop_texts([0'\\, 0't, 0'e, 0'x, 0't|Cs], Ms) :- !,
    skip_to_brace(Cs, Cs1), skip_group(Cs1, 0, Rest), Ms = [0xE003|Ms1], drop_texts(Rest, Ms1).
drop_texts([0'\\|Cs], [0'T|Ms]) :-
    phrase((style_wrapper(_), "{"), Cs, Cs1), \+ Cs1 = [0'd, 0'}|_], !,
    skip_group([0'{|Cs1], 0, Rest), drop_texts(Rest, Ms).
drop_texts([C|Cs], [C|Ms]) :- drop_texts(Cs, Ms).
skip_to_brace([0'{|Cs], [0'{|Cs]) :- !.
skip_to_brace([_|Cs], R) :- !, skip_to_brace(Cs, R).
skip_to_brace([], []).
skip_group([], _, []).
skip_group([0'{|Cs], D, R) :- !, D1 is D + 1, skip_group(Cs, D1, R).
skip_group([0'}|Cs], D, R) :- !, D1 is D - 1, ( D1 =< 0 -> R = Cs ; skip_group(Cs, D1, R) ).
skip_group([_|Cs], D, R) :- skip_group(Cs, D, R).

extract_expr_list(bin_op(',', L, R), Exprs) :-
    !,
    extract_expr_list(L, LExprs),
    extract_expr_list(R, RExprs),
    append(LExprs, RExprs, Exprs).
extract_expr_list(Expr, [Expr]).

:- use_module(library(http/json)).

program_to_json(Stmts, json(['_type'="Program", statements=StmtJSONs])) :-
    maplist(stmt_to_json, Stmts, StmtJSONs).

stmt_to_json(data_stmt(Op, mapping(Name, File)), json(['_type'="DataStmt", operation=OpStr, name=NameStr, file=FileStr])) :- !,
    atom_string(Op, OpStr),
    atom_string(Name, NameStr),
    file_text(File, FileStr).
stmt_to_json(data_stmt(Op, File), json(['_type'="DataStmt", operation=OpStr, file=FileStr])) :-
    atom_string(Op, OpStr),
    file_text(File, FileStr).

stmt_to_json(var_def(Name, Type, RHS), json([
    '_type'="VarDef",
    name=NameStr,
    var_type=TypeStr,
    value=RHSJSON
])) :-
    atom_string(Name, NameStr),
    atom_string(Type, TypeStr),
    ast_to_json(RHS, RHSJSON).

stmt_to_json(func_def(Name, Args, RetType, ArgTypes, Body), json([
    '_type'="FuncDef",
    name=NameStr,
    parameters=ArgsJSON,
    return_type=RetTypeStr,
    arg_types=ArgTypeStrs,
    body=BodyJSON
])) :-
    atom_string(Name, NameStr),
    maplist(ast_to_json, Args, ArgsJSON),
    atom_string(RetType, RetTypeStr),
    maplist(atom_string, ArgTypes, ArgTypeStrs),
    ast_to_json(Body, BodyJSON).

stmt_to_json(Stmt, json(Fields)) :-
    Stmt = describe_stmt(Name, Params, constraints(ConstraintList)),
    !,
    (atom(Name) -> atom_string(Name, NameStr) ; NameStr = Name),
    maplist(atom_string, Params, ParamStrs),
    maplist(constraint_to_json, ConstraintList, StmtJSONs),
    TraitJSON = json(['_type'="Constraints", statements=StmtJSONs]),
    (   nb_current(evaluators, Es), member(evaluator(N, Rules, Order), Es), N-Rules == Name-ConstraintList
    ->  ast_to_json(Order, OrderJSON), Ev = [evaluator= @(true), order=OrderJSON]
    ;   nb_current(one_lines, OL), member(N1-Row, OL), N1-Row == Name-ConstraintList
    ->  Ev = [one_line= @(true)]
    ;   nb_current(regions, Rs), member(N2-Rows, Rs), N2-Rows == Name-ConstraintList
    ->  Ev = [region= @(true)]
    ;   Ev = []
    ),
    append(['_type'="DescribeStmt", name=NameStr, params=ParamStrs, trait=TraitJSON], Ev, Fields).

constraint_to_json(constraint(AST), JSON) :- ast_to_json(AST, JSON).

stmt_to_json(describe_stmt(Name, Relation), json(['_type'="DescribeStmt", name=NameStr, trait=TraitJSON])) :-
    !,
    (atom(Name) -> atom_string(Name, NameStr) ; NameStr = Name),
    ast_to_json(Relation, TraitJSON).

stmt_to_json(token_def(Names), json(['_type'="TokenDef", names=NameStrs])) :-
    maplist(atom_string, Names, NameStrs).

stmt_to_json(system_def(Name, Header, Rows), json([
    '_type'="SystemDef",
    name=NameStr,
    header=HeaderJSON,
    rows=RowsJSON
])) :-
    atom_string(Name, NameStr),
    maplist(system_header_to_json, Header, HeaderJSON),
    maplist(system_row_to_json, Rows, RowsJSON).

stmt_to_json(config_stmt(Op, Arg), json([
    '_type'="ConfigStmt",
    operation=OpStr,
    value=Arg
])) :-
    atom_string(Op, OpStr).

stmt_to_json(output_stmt(Exprs), json([
    '_type'="OutputStmt",
    expressions=ExprsJSON
])) :-
    maplist(ast_to_json, Exprs, ExprsJSON).
stmt_to_json(output_stmt_shown(Exprs, Texts), json([
    '_type'="OutputStmt",
    expressions=ExprsJSON,
    shown=Texts
])) :-
    maplist(ast_to_json, Exprs, ExprsJSON).

ast_to_json0(symbol(S), json(['_type'="Symbol", name=SStr])) :-
    !, atom_string(S, SStr).
ast_to_json0(boolean(true), json(['_type'="Boolean", value= @(true)])) :- !.
ast_to_json0(boolean(false), json(['_type'="Boolean", value= @(false)])) :- !.
ast_to_json0(number(N), json(['_type'="Number", value=N|Written])) :- !,
    (   float(N), rqsl_parser:decimal_written(N, Text)
    ->  Written = [written=Text]
    ;   Written = []
    ).
ast_to_json0(styled_var(Style, Inner), json(['_type'="StyledVar", style=StyleStr, name=NameStr])) :- !,
    atom_string(Style, StyleStr),
    (   flatten_styled_inner(Inner, Flat)
    ->  atom_string(Flat, NameStr)
    ;   ( wrapper_kind(Style, _, _, Word) -> true ; Word = '..' ),
        format(string(Msg), "\\~w{..} holds a placeholder here, \\~w{~w}, and this one holds something else: a position worked out from a value is given to a placeholder, \\~w{~w} = VALUE.", [Style, Style, Word, Style, Word]),
        throw(error(syntax_message, context(json, Msg)))
    ).

flatten_styled_inner(symbol(N), N) :- !.
flatten_styled_inner(N, N) :- atom(N), !.
flatten_styled_inner(styled_var(Style, Inner), Flat) :-
    !,
    flatten_styled_inner(Inner, InnerFlat),
    format(atom(Flat), '\\~w{~w}', [Style, InnerFlat]).
flatten_styled_inner(number(N), Flat) :- atom_number(Flat, N).
ast_to_json0(string(S), json(['_type'="StringLiteral", value=S])) :- !.
ast_to_json0(position_range(A, B), json(['_type'="PositionRange", first=AJ, last=BJ])) :- !,
    ast_to_json(A, AJ),
    ast_to_json(B, BJ).
ast_to_json0(position_runs(Rs), json(['_type'="PositionRuns", runs=RJ])) :- !,
    findall(json([first=AJ, last=BJ]), (member(run(A, B), Rs), ast_to_json(A, AJ), ast_to_json(B, BJ)), RJ).
ast_to_json0(code_name(S), json(['_type'="Symbol", name=NameStr])) :- !,
    format(string(NameStr), "\\texttt{~w}", [S]).
ast_to_json0(string_literal(S), json(['_type'="StringLiteral", value=S, text= @(true)])) :- !.
ast_to_json0(boxed(symbol(Cmd)), json(['_type'="StringLiteral", value=CmdStr])) :-
    !, atom_string(Cmd, CmdStr).
ast_to_json0(list(Elements), json(['_type'="Tuple", elements=ElemsJ, template= @(true)])) :-
    !,
    maplist(ast_to_json, Elements, ElemsJ).
ast_to_json0(tuple(Elements), json(['_type'="Tuple", elements=ElemsJ])) :-
    !,
    maplist(ast_to_json, Elements, ElemsJ).
ast_to_json0(bin_op(',', L, R), json(['_type'="Tuple", elements=ElemsJ])) :-
    !,
    flatten_comma_to_list(bin_op(',', L, R), Elems),
    maplist(ast_to_json, Elems, ElemsJ).
ast_to_json0(bin_op(Op, L, R), json(['_type'="BinOp", op=OpStr, left=LJ, right=RJ])) :-
    !,
    atom_string(Op, OpStr),
    ast_to_json(L, LJ),
    ast_to_json(R, RJ).

ast_to_json0(beside(L, R), json(['_type'="BinOp", op="*", left=LJ, right=RJ, beside= @(true)])) :-
    !,
    ast_to_json(L, LJ),
    ast_to_json(R, RJ).
ast_to_json0(node_id(Node, Id), json(['_type'="NodeIdentity", node=NJ, id=IJ])) :-
    !,
    ast_to_json(Node, NJ),
    ast_to_json(Id, IJ).
ast_to_json0(rel_op('\\Mapsto', L, R), json(['_type'="RelOp", op="\\Mapsto", left=LJ, right=RJ])) :-
    !,
    ast_to_json(L, LJ),
    ast_to_json(R, RJ).
ast_to_json0(rel_op('\\Rsh', L, R), json(['_type'="RelOp", op="\\Rsh", left=LJ, right=RJ])) :-
    !,
    ast_to_json(L, LJ),
    ast_to_json(R, RJ).
ast_to_json0(rel_op('\\to', L, one_sided(P, Side)),
                   json(['_type'="DirectedEdge", from=LJ, to=PJ, op="\\to", side=SideStr])) :- !,
    ast_to_json(L, LJ),
    ast_to_json(P, PJ),
    atom_string(Side, SideStr).
ast_to_json0(rel_op(Op, L, R), json(['_type'="DirectedEdge", from=LJ, to=RJ, op=OpStr])) :-
    member(Op, ['\\to', '\\rightarrow', '\\mapsto',
                '\\leadsto',
                '\\nrightarrow']), !,
    atom_string(Op, OpStr),
    ast_to_json(L, LJ),
    ast_to_json(R, RJ).
ast_to_json0(rel_op(Op, L, R), json(['_type'="UndirectedEdge", left=LJ, right=RJ, op=OpStr])) :-
    member(Op, ['\\leftrightarrow']), !,
    atom_string(Op, OpStr),
    ast_to_json(L, LJ),
    ast_to_json(R, RJ).
ast_to_json0(labeled_edge(Label, L, R), json(['_type'="DirectedEdge", from=LJ, to=RJ, weight=WJ, op="\\xrightarrow"])) :- !,
    ast_to_json(L, LJ),
    ast_to_json(R, RJ),
    ast_to_json(Label, WJ).
ast_to_json0(rel_op(Op, L, R), json(['_type'="RelOp", op=OpStr, left=LJ, right=RJ])) :-
    !,
    atom_string(Op, OpStr),
    ast_to_json(L, LJ),
    ast_to_json(R, RJ).
ast_to_json0(typed_as(Binds, E), json(['_type'="TypedAs", bindings=BJ, expr=EJ])) :- !,
    findall(json([name=NJ, type=TS]),
            ( member(bind(N, T), Binds), ast_to_json(N, NJ), atom_string(T, TS) ), BJ),
    ast_to_json(E, EJ).
ast_to_json0(spawn_count(_, _), _) :- !,
    throw(error(syntax_message, context(parse, "TOKEN_{\\circ N} is written only in a system's token line."))).
ast_to_json0(composed(N, Call), json(Fields)) :- !,
    ast_to_json0(Call, json(F0)),
    ast_to_json(N, NJ),
    append(F0, [times=NJ], Fields).
ast_to_json0(func_call(Name, Args, none, list_call), JSON) :-
    !,
    atom_string(Name, NameStr),
    maplist(ast_to_json, Args, ArgsJ),
    JSON = json(['_type'="FuncCall", name=NameStr, args=ArgsJ, power= @(null), base= @(null), over_lists= @(true)]).
ast_to_json0(func_call(Name, Args, Pow, Base), JSON) :-
    !,
    atom_string(Name, NameStr),
    maplist(ast_to_json, Args, ArgsJ),
    (Pow = none -> PowJ = @(null) ; ast_to_json(Pow, PowJ)),
    (Base = none -> BaseJ = @(null) ; ast_to_json(Base, BaseJ)),
    JSON = json(['_type'="FuncCall", name=NameStr, args=ArgsJ, power=PowJ, base=BaseJ]).

flatten_comma_to_list(bin_op(',', L, R), [L|Rest]) :-
    !,
    flatten_comma_to_list(R, Rest).
flatten_comma_to_list(Expr, [Expr]).

wrapper_kind(small, 'IndexAccess', index, idx).
wrapper_kind(underparen, 'NodeAccess', node, node).
wrapper_kind(underbrack, 'EdgeAccess', edge, edge).
wrapper_kind(overbrack, 'WeightAccess', weight, weight).
wrapper_kind(underbrace, 'SpawnAccess', spawn, spawn).

ast_to_json0(subscript(Base, Sub), json(['_type'="MultiAccess", base=BJ, accessors=AccJ])) :-
    flatten_comma_to_list(Sub, Entries),
    Entries = [_, _|_],
    maplist(position_entry, Entries, AccJ), !,
    ast_to_json(Base, BJ).
ast_to_json0(subscript(Base, styled_var(K, E)), json(['_type'=Type, base=BJ, Key=PJ])) :-
    wrapper_kind(K, Type, Key, _), !,
    ast_to_json(Base, BJ),
    position_json(E, PJ).
ast_to_json0(subscript(Base, Sub), json(['_type'=Type, base=BJ, Key=json(['_type'="Symbol", name=Name]), constraint=CJ])) :-
    (   Sub = rel_op(_, styled_var(K, E), _), wrapper_kind(K, Type, Key, _)
    ->  placeholder_text(E, Name)
    ;   ( Sub = rel_op(Op, _, _), Op \== '\\in' ; Sub = logic_op(_, _, _) ),
        wrapper_kind(K, Type, Key, _), K \== underbrace, wrapper_inside(K, Sub, E)
    ->  placeholder_text(E, Name)
    ), !,
    ast_to_json(Base, BJ),
    ast_to_json(Sub, CJ).
ast_to_json0(subscript(Base, Sub), json(['_type'="Subscript", base=BJ, subscript=SJ])) :- !,
    ast_to_json(Base, BJ),
    ast_to_json(Sub, SJ).

position_entry(styled_var(K, E), json([type=T|Pos])) :-
    wrapper_kind(K, _, _, T), entry_position(E, Pos).
position_entry(Entry, json([type=T|Pos])) :-
    condition_wrapper(Entry, K, E), wrapper_kind(K, _, _, T), !,
    entry_position(E, Pos0),
    ast_to_json(Entry, CJ),
    append(Pos0, [constraint=CJ], Pos).

condition_wrapper(rel_op(_, styled_var(K, E), _), K, E).
condition_wrapper(rel_op(_, _, styled_var(K, E)), K, E).
condition_wrapper(logic_op(_, L, _), K, E) :- condition_wrapper(L, K, E).

entry_position(symbol(N), [name=S]) :- !, atom_string(N, S).
entry_position(number(N), [name=S]) :- !, number_string(N, S).
entry_position(Expr, [pos=PJ]) :- ast_to_json(Expr, PJ).

placeholder_text(E, Name) :-
    ( E = symbol(N) -> atom_string(N, Name) ; term_string(E, Name) ).

wrapper_inside(K, T, E) :-
    (   T = styled_var(K, E)
    ;   compound(T), T =.. [_|Args], member(A, Args), wrapper_inside(K, A, E)
    ), !.

position_json(E, J) :-
    (   ( E = symbol(_) ; E = number(_) ; E = styled_var(_, _) )
    ->  ast_to_json0(E, J)
    ;   ast_to_json(E, J)
    ).

ast_to_json0(cardinality(E), json(['_type'="Cardinality", expr=EJ])) :-
    !,
    ast_to_json(E, EJ).
ast_to_json0(matrix(Rows), json(['_type'="Matrix", rows=RowsJ])) :-
    !,
    maplist(row_to_json, Rows, RowsJ).
ast_to_json0(cases(Pieces), json(['_type'="Cases", pieces=PiecesJ])) :-
    !,
    maplist(case_to_json, Pieces, PiecesJ).
ast_to_json0(fraction(N, D), json(['_type'="Fraction", numerator=NJ, denominator=DJ])) :-
    !,
    ast_to_json(N, NJ),
    ast_to_json(D, DJ).
ast_to_json0(unary_minus(E), json(['_type'="UnaryMinus", expr=EJ])) :-
    !,
    ast_to_json(E, EJ).
ast_to_json0(square_bracket(E), json(['_type'="SquareBracket", content=EJ])) :-
    !,
    ast_to_json(E, EJ).
ast_to_json0(graph_set(Elements), json(['_type'="GraphSet", elements=ElemsJ])) :-
    !, maplist(ast_to_json, Elements, ElemsJ).
ast_to_json0(set(Elements), json(['_type'="Set", elements=ElemsJ])) :-
    !, maplist(ast_to_json, Elements, ElemsJ).
ast_to_json0(operatorname(Name), json(['_type'="Operatorname", name=NameStr])) :-
    !,
    atom_string(Name, NameStr).

ast_to_json0(sqrt(E), json(['_type'="Sqrt", radicand=EJ])) :-
    !,
    ast_to_json(E, EJ).
ast_to_json0(sqrt_n(N, E), json(['_type'="NthRoot", index=NJ, radicand=EJ])) :-
    !,
    ast_to_json(N, NJ),
    ast_to_json(E, EJ).

ast_to_json0(abs(E), json(['_type'="Abs", expr=EJ])) :-
    !,
    ast_to_json(E, EJ).

ast_to_json0(norm(E, Order), json(['_type'="Norm", expr=EJ, order=OrderJ])) :-
    !,
    ast_to_json(E, EJ),
    (Order = none -> OrderJ = @(null) ; ast_to_json(Order, OrderJ)).

ast_to_json0(floor(E), json(['_type'="Floor", expr=EJ])) :-
    !,
    ast_to_json(E, EJ).
ast_to_json0(ceiling(E), json(['_type'="Ceiling", expr=EJ])) :-
    !,
    ast_to_json(E, EJ).
ast_to_json0(round_nearest(E), json(['_type'="RoundNearest", expr=EJ])) :-
    !,
    ast_to_json(E, EJ).
ast_to_json0(floor_int(E), json(['_type'="Floor", expr=EJ, returns_int= @(true)])) :-
    !,
    ast_to_json(E, EJ).
ast_to_json0(ceiling_int(E), json(['_type'="Ceiling", expr=EJ, returns_int= @(true)])) :-
    !,
    ast_to_json(E, EJ).
ast_to_json0(round_nearest_int(E), json(['_type'="RoundNearest", expr=EJ, returns_int= @(true)])) :-
    !,
    ast_to_json(E, EJ).

ast_to_json0(factorial(E), json(['_type'="Factorial", expr=EJ])) :-
    !,
    ast_to_json(E, EJ).

ast_to_json0(binomial(N, K), json(['_type'="Binomial", n=NJ, k=KJ])) :-
    !,
    ast_to_json(N, NJ),
    ast_to_json(K, KJ).

ast_to_json0(logic_op(Op, L, R), json(['_type'="LogicOp", op=OpStr, left=LJ, right=RJ])) :-
    !,
    atom_string(Op, OpStr),
    ast_to_json(L, LJ),
    ast_to_json(R, RJ).

ast_to_json0(char_len(E), json(['_type'="CharLen", expr=EJ])) :-
    !,
    ast_to_json(E, EJ).
ast_to_json0(bullet, json(['_type'="Bullet"])) :- !.
ast_to_json0(finv(E), json(['_type'="Finv", expr=EJ])) :-
    !,
    ast_to_json(E, EJ).
ast_to_json0(not_node(E), json(['_type'="Not", expr=EJ])) :-
    !,
    ast_to_json(E, EJ).

ast_to_json0(inner_product(Args), json(['_type'="InnerProduct", args=ArgsJ])) :-
    !,
    maplist(ast_to_json, Args, ArgsJ).

ast_to_json0(gradient(Body, Vars), json(['_type'="Gradient", expr=BodyJ, vars=VarsJ])) :-
    !,
    ast_to_json(Body, BodyJ),
    maplist(atom_string, Vars, VarsJ).

ast_to_json0(divergence(Body), json(['_type'="Divergence", expr=BodyJ])) :-
    !,
    ast_to_json(Body, BodyJ).

ast_to_json0(curl(Body), json(['_type'="Curl", expr=BodyJ])) :-
    !,
    ast_to_json(Body, BodyJ).

ast_to_json0(multi_integral(Kind, Body, Diffs, Low, High), json(['_type'="MultiIntegral", kind=KindStr, body=BodyJ, diffs=DiffsJ, lower=LowJ, upper=HighJ])) :-
    !,
    atom_string(Kind, KindStr),
    ast_to_json(Body, BodyJ),
    maplist(ast_to_json, Diffs, DiffsJ),
    (Low = none -> LowJ = @(null) ; ast_to_json(Low, LowJ)),
    (High = none -> HighJ = @(null) ; ast_to_json(High, HighJ)).

ast_to_json0(rev_scan_dir(E), json(['_type'="RevScanDir", expr=EJ])) :-
    !,
    ast_to_json(E, EJ).

ast_to_json0(parens(Inner), json(['_type'="Parens", expr=InnerJ])) :-
    !,
    ast_to_json(Inner, InnerJ).

ast_to_json0(bold_parens(Inner), json(['_type'="BoldParens", expr=InnerJ])) :-
    !,
    ast_to_json(Inner, InnerJ).

ast_to_json0(with_method(M, O, E), json(Fields2)) :- !,
    ast_to_json(E, json(Fields)),
    atom_string(M, MS),
    (O == none -> OJ = @(null) ; ast_to_json(O, OJ)),
    append(Fields, [method=MS, options=OJ], Fields2).
ast_to_json0(integral(Body, Var, Low, High), json(['_type'="DefiniteIntegral", body=BodyJ, lower=LowJ, upper=HighJ, variable=VarJ])) :-
    !,
    ast_to_json(Body, BodyJ),
    (Low = none -> LowJ = @(null) ; ast_to_json(Low, LowJ)),
    (High = none -> HighJ = @(null) ; ast_to_json(High, HighJ)),
    (Var = none -> VarJ = @(null) ; ast_to_json(Var, VarJ)).

ast_to_json0(integral(line, Body, Var, Low, High), json(['_type'="LineIntegral", body=BodyJ, lower=LowJ, upper=HighJ, variable=VarJ])) :-
    !,
    ast_to_json(Body, BodyJ),
    (Low = none -> LowJ = @(null) ; ast_to_json(Low, LowJ)),
    (High = none -> HighJ = @(null) ; ast_to_json(High, HighJ)),
    (Var = none -> VarJ = @(null) ; ast_to_json(Var, VarJ)).

ast_to_json0(sum(Var, Low, High), json(['_type'="Sum", index_var=VarJ, lower=LowJ, upper=HighJ])) :-
    !,
    (Var = none -> VarJ = @(null) ; ast_to_json(Var, VarJ)),
    (Low = none -> LowJ = @(null) ; ast_to_json(Low, LowJ)),
    (High = none -> HighJ = @(null) ; ast_to_json(High, HighJ)).
ast_to_json0(product(Var, Low, High), json(['_type'="Product", index_var=VarJ, lower=LowJ, upper=HighJ])) :-
    !,
    (Var = none -> VarJ = @(null) ; ast_to_json(Var, VarJ)),
    (Low = none -> LowJ = @(null) ; ast_to_json(Low, LowJ)),
    (High = none -> HighJ = @(null) ; ast_to_json(High, HighJ)).

ast_to_json0(big_op(OpName, Var, Low, High), json(['_type'="BigOp", op=OpStr, index_var=VarJ, lower=LowJ, upper=HighJ])) :-
    !,
    atom_string(OpName, OpStr),
    (Var = none -> VarJ = @(null) ; ast_to_json(Var, VarJ)),
    (Low = none -> LowJ = @(null) ; ast_to_json(Low, LowJ)),
    (High = none -> HighJ = @(null) ; ast_to_json(High, HighJ)).

ast_to_json0(conditional(L, R), json(['_type'="Conditional", expr=LJ, given=RJ])) :-
    !,
    ast_to_json(L, LJ),
    ast_to_json(R, RJ).

ast_to_json(T, J) :-
    ast_to_json0(T, J0),
    (   compound(T), rqsl_parser:paren_marked(T), J0 = json(Fields)
    ->  append(Fields, [in_parens= @(true)], Fields1),
        J = json(Fields1)
    ;   J = J0
    ).

ast_to_json0(Other, _) :-
    functor(Other, Kind, _),
    format(string(Msg), "a fault in rqsl, not in the program: nothing is made of ~w", [Kind]),
    throw(error(internal(ast_to_json), context(json, Msg))).

row_to_json(Row, RowJ) :- maplist(ast_to_json, Row, RowJ).
case_to_json(case(Expr, Cond), json([expr=EJ, condition=CJ])) :-
    ast_to_json(Expr, EJ),
    (Cond = otherwise -> CJ = @(null) ; ast_to_json(Cond, CJ)).

:- initialization(main, main).

main(Argv) :-
    set_stream(user_output, encoding(utf8)),
    catch(
        run_main(Argv),
        Error,
        handle_error(Error)
    ).

run_main([Filename | _]) :- !,
    parse_program_file(Filename, Result),
    output_result(Result).
run_main(_) :-
    throw(error(no_program, context(main, "usage: swipl rqsl_lang.pl PROGRAM"))).

output_result(Result) :-
    program_to_json(Result, JSON),
    json_write(current_output, JSON, [width(0)]),
    nl.

message_text(Msg, Str) :- string(Msg), !, Str = Msg.
message_text(Msg, Str) :- atom(Msg), !, atom_string(Msg, Str).
message_text(Msg, Str) :- term_string(Msg, Str).

handle_error(Error0) :-
    unseal_term(Error0, Error),
    (   Error = error(_, Ctx), nonvar(Ctx), Ctx = context(_, Msg), nonvar(Msg)
    ->  message_text(Msg, ErrStr)
    ;
        Error = error(syntax_error(Msg), _), atom(Msg)
    ->  message_text(Msg, ErrStr)
    ;   Error = error(_, Msg), atom(Msg)
    ->  atom_string(Msg, ErrStr)
    ;   Error = error(Formal, _)
    ->  term_string(Formal, ErrStr)
    ;   term_string(Error, ErrStr)
    ),
    json_write(current_output, json([error=ErrStr]), [width(0)]),
    nl,
    halt(1).

unseen(C) :- unseen_range(Lo, Hi), C >= Lo, C =< Hi, !.

unseen_range(0x80, 0xA0).
unseen_range(0xAD, 0xAD).
unseen_range(0x300, 0x36F).
unseen_range(0x483, 0x489).
unseen_range(0x591, 0x5BD).
unseen_range(0x5BF, 0x5BF).
unseen_range(0x5C1, 0x5C2).
unseen_range(0x5C4, 0x5C5).
unseen_range(0x5C7, 0x5C7).
unseen_range(0x600, 0x605).
unseen_range(0x610, 0x61A).
unseen_range(0x61C, 0x61C).
unseen_range(0x64B, 0x65F).
unseen_range(0x670, 0x670).
unseen_range(0x6D6, 0x6DD).
unseen_range(0x6DF, 0x6E4).
unseen_range(0x6E7, 0x6E8).
unseen_range(0x6EA, 0x6ED).
unseen_range(0x70F, 0x70F).
unseen_range(0x711, 0x711).
unseen_range(0x730, 0x74A).
unseen_range(0x7A6, 0x7B0).
unseen_range(0x7EB, 0x7F3).
unseen_range(0x7FD, 0x7FD).
unseen_range(0x816, 0x819).
unseen_range(0x81B, 0x823).
unseen_range(0x825, 0x827).
unseen_range(0x829, 0x82D).
unseen_range(0x859, 0x85B).
unseen_range(0x890, 0x891).
unseen_range(0x898, 0x89F).
unseen_range(0x8CA, 0x902).
unseen_range(0x93A, 0x93A).
unseen_range(0x93C, 0x93C).
unseen_range(0x941, 0x948).
unseen_range(0x94D, 0x94D).
unseen_range(0x951, 0x957).
unseen_range(0x962, 0x963).
unseen_range(0x981, 0x981).
unseen_range(0x9BC, 0x9BC).
unseen_range(0x9C1, 0x9C4).
unseen_range(0x9CD, 0x9CD).
unseen_range(0x9E2, 0x9E3).
unseen_range(0x9FE, 0x9FE).
unseen_range(0xA01, 0xA02).
unseen_range(0xA3C, 0xA3C).
unseen_range(0xA41, 0xA42).
unseen_range(0xA47, 0xA48).
unseen_range(0xA4B, 0xA4D).
unseen_range(0xA51, 0xA51).
unseen_range(0xA70, 0xA71).
unseen_range(0xA75, 0xA75).
unseen_range(0xA81, 0xA82).
unseen_range(0xABC, 0xABC).
unseen_range(0xAC1, 0xAC5).
unseen_range(0xAC7, 0xAC8).
unseen_range(0xACD, 0xACD).
unseen_range(0xAE2, 0xAE3).
unseen_range(0xAFA, 0xAFF).
unseen_range(0xB01, 0xB01).
unseen_range(0xB3C, 0xB3C).
unseen_range(0xB3F, 0xB3F).
unseen_range(0xB41, 0xB44).
unseen_range(0xB4D, 0xB4D).
unseen_range(0xB55, 0xB56).
unseen_range(0xB62, 0xB63).
unseen_range(0xB82, 0xB82).
unseen_range(0xBC0, 0xBC0).
unseen_range(0xBCD, 0xBCD).
unseen_range(0xC00, 0xC00).
unseen_range(0xC04, 0xC04).
unseen_range(0xC3C, 0xC3C).
unseen_range(0xC3E, 0xC40).
unseen_range(0xC46, 0xC48).
unseen_range(0xC4A, 0xC4D).
unseen_range(0xC55, 0xC56).
unseen_range(0xC62, 0xC63).
unseen_range(0xC81, 0xC81).
unseen_range(0xCBC, 0xCBC).
unseen_range(0xCBF, 0xCBF).
unseen_range(0xCC6, 0xCC6).
unseen_range(0xCCC, 0xCCD).
unseen_range(0xCE2, 0xCE3).
unseen_range(0xD00, 0xD01).
unseen_range(0xD3B, 0xD3C).
unseen_range(0xD41, 0xD44).
unseen_range(0xD4D, 0xD4D).
unseen_range(0xD62, 0xD63).
unseen_range(0xD81, 0xD81).
unseen_range(0xDCA, 0xDCA).
unseen_range(0xDD2, 0xDD4).
unseen_range(0xDD6, 0xDD6).
unseen_range(0xE31, 0xE31).
unseen_range(0xE34, 0xE3A).
unseen_range(0xE47, 0xE4E).
unseen_range(0xEB1, 0xEB1).
unseen_range(0xEB4, 0xEBC).
unseen_range(0xEC8, 0xECE).
unseen_range(0xF18, 0xF19).
unseen_range(0xF35, 0xF35).
unseen_range(0xF37, 0xF37).
unseen_range(0xF39, 0xF39).
unseen_range(0xF71, 0xF7E).
unseen_range(0xF80, 0xF84).
unseen_range(0xF86, 0xF87).
unseen_range(0xF8D, 0xF97).
unseen_range(0xF99, 0xFBC).
unseen_range(0xFC6, 0xFC6).
unseen_range(0x102D, 0x1030).
unseen_range(0x1032, 0x1037).
unseen_range(0x1039, 0x103A).
unseen_range(0x103D, 0x103E).
unseen_range(0x1058, 0x1059).
unseen_range(0x105E, 0x1060).
unseen_range(0x1071, 0x1074).
unseen_range(0x1082, 0x1082).
unseen_range(0x1085, 0x1086).
unseen_range(0x108D, 0x108D).
unseen_range(0x109D, 0x109D).
unseen_range(0x115F, 0x1160).
unseen_range(0x135D, 0x135F).
unseen_range(0x1680, 0x1680).
unseen_range(0x1712, 0x1714).
unseen_range(0x1732, 0x1733).
unseen_range(0x1752, 0x1753).
unseen_range(0x1772, 0x1773).
unseen_range(0x17B4, 0x17B5).
unseen_range(0x17B7, 0x17BD).
unseen_range(0x17C6, 0x17C6).
unseen_range(0x17C9, 0x17D3).
unseen_range(0x17DD, 0x17DD).
unseen_range(0x180B, 0x180F).
unseen_range(0x1885, 0x1886).
unseen_range(0x18A9, 0x18A9).
unseen_range(0x1920, 0x1922).
unseen_range(0x1927, 0x1928).
unseen_range(0x1932, 0x1932).
unseen_range(0x1939, 0x193B).
unseen_range(0x1A17, 0x1A18).
unseen_range(0x1A1B, 0x1A1B).
unseen_range(0x1A56, 0x1A56).
unseen_range(0x1A58, 0x1A5E).
unseen_range(0x1A60, 0x1A60).
unseen_range(0x1A62, 0x1A62).
unseen_range(0x1A65, 0x1A6C).
unseen_range(0x1A73, 0x1A7C).
unseen_range(0x1A7F, 0x1A7F).
unseen_range(0x1AB0, 0x1ACE).
unseen_range(0x1B00, 0x1B03).
unseen_range(0x1B34, 0x1B34).
unseen_range(0x1B36, 0x1B3A).
unseen_range(0x1B3C, 0x1B3C).
unseen_range(0x1B42, 0x1B42).
unseen_range(0x1B6B, 0x1B73).
unseen_range(0x1B80, 0x1B81).
unseen_range(0x1BA2, 0x1BA5).
unseen_range(0x1BA8, 0x1BA9).
unseen_range(0x1BAB, 0x1BAD).
unseen_range(0x1BE6, 0x1BE6).
unseen_range(0x1BE8, 0x1BE9).
unseen_range(0x1BED, 0x1BED).
unseen_range(0x1BEF, 0x1BF1).
unseen_range(0x1C2C, 0x1C33).
unseen_range(0x1C36, 0x1C37).
unseen_range(0x1CD0, 0x1CD2).
unseen_range(0x1CD4, 0x1CE0).
unseen_range(0x1CE2, 0x1CE8).
unseen_range(0x1CED, 0x1CED).
unseen_range(0x1CF4, 0x1CF4).
unseen_range(0x1CF8, 0x1CF9).
unseen_range(0x1DC0, 0x1DFF).
unseen_range(0x2000, 0x200F).
unseen_range(0x2028, 0x202F).
unseen_range(0x205F, 0x206F).
unseen_range(0x20D0, 0x20F0).
unseen_range(0x2CEF, 0x2CF1).
unseen_range(0x2D7F, 0x2D7F).
unseen_range(0x2DE0, 0x2DFF).
unseen_range(0x3000, 0x3000).
unseen_range(0x302A, 0x302D).
unseen_range(0x3099, 0x309A).
unseen_range(0x3164, 0x3164).
unseen_range(0xA66F, 0xA672).
unseen_range(0xA674, 0xA67D).
unseen_range(0xA69E, 0xA69F).
unseen_range(0xA6F0, 0xA6F1).
unseen_range(0xA802, 0xA802).
unseen_range(0xA806, 0xA806).
unseen_range(0xA80B, 0xA80B).
unseen_range(0xA825, 0xA826).
unseen_range(0xA82C, 0xA82C).
unseen_range(0xA8C4, 0xA8C5).
unseen_range(0xA8E0, 0xA8F1).
unseen_range(0xA8FF, 0xA8FF).
unseen_range(0xA926, 0xA92D).
unseen_range(0xA947, 0xA951).
unseen_range(0xA980, 0xA982).
unseen_range(0xA9B3, 0xA9B3).
unseen_range(0xA9B6, 0xA9B9).
unseen_range(0xA9BC, 0xA9BD).
unseen_range(0xA9E5, 0xA9E5).
unseen_range(0xAA29, 0xAA2E).
unseen_range(0xAA31, 0xAA32).
unseen_range(0xAA35, 0xAA36).
unseen_range(0xAA43, 0xAA43).
unseen_range(0xAA4C, 0xAA4C).
unseen_range(0xAA7C, 0xAA7C).
unseen_range(0xAAB0, 0xAAB0).
unseen_range(0xAAB2, 0xAAB4).
unseen_range(0xAAB7, 0xAAB8).
unseen_range(0xAABE, 0xAABF).
unseen_range(0xAAC1, 0xAAC1).
unseen_range(0xAAEC, 0xAAED).
unseen_range(0xAAF6, 0xAAF6).
unseen_range(0xABE5, 0xABE5).
unseen_range(0xABE8, 0xABE8).
unseen_range(0xABED, 0xABED).
unseen_range(0xE000, 0xF8FF).
unseen_range(0xFB1E, 0xFB1E).
unseen_range(0xFE00, 0xFE0F).
unseen_range(0xFE20, 0xFE2F).
unseen_range(0xFEFF, 0xFEFF).
unseen_range(0xFFA0, 0xFFA0).
unseen_range(0xFFF0, 0xFFFB).
unseen_range(0x101FD, 0x101FD).
unseen_range(0x102E0, 0x102E0).
unseen_range(0x10376, 0x1037A).
unseen_range(0x10A01, 0x10A03).
unseen_range(0x10A05, 0x10A06).
unseen_range(0x10A0C, 0x10A0F).
unseen_range(0x10A38, 0x10A3A).
unseen_range(0x10A3F, 0x10A3F).
unseen_range(0x10AE5, 0x10AE6).
unseen_range(0x10D24, 0x10D27).
unseen_range(0x10EAB, 0x10EAC).
unseen_range(0x10EFD, 0x10EFF).
unseen_range(0x10F46, 0x10F50).
unseen_range(0x10F82, 0x10F85).
unseen_range(0x11001, 0x11001).
unseen_range(0x11038, 0x11046).
unseen_range(0x11070, 0x11070).
unseen_range(0x11073, 0x11074).
unseen_range(0x1107F, 0x11081).
unseen_range(0x110B3, 0x110B6).
unseen_range(0x110B9, 0x110BA).
unseen_range(0x110BD, 0x110BD).
unseen_range(0x110C2, 0x110C2).
unseen_range(0x110CD, 0x110CD).
unseen_range(0x11100, 0x11102).
unseen_range(0x11127, 0x1112B).
unseen_range(0x1112D, 0x11134).
unseen_range(0x11173, 0x11173).
unseen_range(0x11180, 0x11181).
unseen_range(0x111B6, 0x111BE).
unseen_range(0x111C9, 0x111CC).
unseen_range(0x111CF, 0x111CF).
unseen_range(0x1122F, 0x11231).
unseen_range(0x11234, 0x11234).
unseen_range(0x11236, 0x11237).
unseen_range(0x1123E, 0x1123E).
unseen_range(0x11241, 0x11241).
unseen_range(0x112DF, 0x112DF).
unseen_range(0x112E3, 0x112EA).
unseen_range(0x11300, 0x11301).
unseen_range(0x1133B, 0x1133C).
unseen_range(0x11340, 0x11340).
unseen_range(0x11366, 0x1136C).
unseen_range(0x11370, 0x11374).
unseen_range(0x11438, 0x1143F).
unseen_range(0x11442, 0x11444).
unseen_range(0x11446, 0x11446).
unseen_range(0x1145E, 0x1145E).
unseen_range(0x114B3, 0x114B8).
unseen_range(0x114BA, 0x114BA).
unseen_range(0x114BF, 0x114C0).
unseen_range(0x114C2, 0x114C3).
unseen_range(0x115B2, 0x115B5).
unseen_range(0x115BC, 0x115BD).
unseen_range(0x115BF, 0x115C0).
unseen_range(0x115DC, 0x115DD).
unseen_range(0x11633, 0x1163A).
unseen_range(0x1163D, 0x1163D).
unseen_range(0x1163F, 0x11640).
unseen_range(0x116AB, 0x116AB).
unseen_range(0x116AD, 0x116AD).
unseen_range(0x116B0, 0x116B5).
unseen_range(0x116B7, 0x116B7).
unseen_range(0x1171D, 0x1171F).
unseen_range(0x11722, 0x11725).
unseen_range(0x11727, 0x1172B).
unseen_range(0x1182F, 0x11837).
unseen_range(0x11839, 0x1183A).
unseen_range(0x1193B, 0x1193C).
unseen_range(0x1193E, 0x1193E).
unseen_range(0x11943, 0x11943).
unseen_range(0x119D4, 0x119D7).
unseen_range(0x119DA, 0x119DB).
unseen_range(0x119E0, 0x119E0).
unseen_range(0x11A01, 0x11A0A).
unseen_range(0x11A33, 0x11A38).
unseen_range(0x11A3B, 0x11A3E).
unseen_range(0x11A47, 0x11A47).
unseen_range(0x11A51, 0x11A56).
unseen_range(0x11A59, 0x11A5B).
unseen_range(0x11A8A, 0x11A96).
unseen_range(0x11A98, 0x11A99).
unseen_range(0x11C30, 0x11C36).
unseen_range(0x11C38, 0x11C3D).
unseen_range(0x11C3F, 0x11C3F).
unseen_range(0x11C92, 0x11CA7).
unseen_range(0x11CAA, 0x11CB0).
unseen_range(0x11CB2, 0x11CB3).
unseen_range(0x11CB5, 0x11CB6).
unseen_range(0x11D31, 0x11D36).
unseen_range(0x11D3A, 0x11D3A).
unseen_range(0x11D3C, 0x11D3D).
unseen_range(0x11D3F, 0x11D45).
unseen_range(0x11D47, 0x11D47).
unseen_range(0x11D90, 0x11D91).
unseen_range(0x11D95, 0x11D95).
unseen_range(0x11D97, 0x11D97).
unseen_range(0x11EF3, 0x11EF4).
unseen_range(0x11F00, 0x11F01).
unseen_range(0x11F36, 0x11F3A).
unseen_range(0x11F40, 0x11F40).
unseen_range(0x11F42, 0x11F42).
unseen_range(0x13430, 0x13440).
unseen_range(0x13447, 0x13455).
unseen_range(0x16AF0, 0x16AF4).
unseen_range(0x16B30, 0x16B36).
unseen_range(0x16F4F, 0x16F4F).
unseen_range(0x16F8F, 0x16F92).
unseen_range(0x16FE4, 0x16FE4).
unseen_range(0x1BC9D, 0x1BC9E).
unseen_range(0x1BCA0, 0x1BCA3).
unseen_range(0x1CF00, 0x1CF2D).
unseen_range(0x1CF30, 0x1CF46).
unseen_range(0x1D167, 0x1D169).
unseen_range(0x1D173, 0x1D182).
unseen_range(0x1D185, 0x1D18B).
unseen_range(0x1D1AA, 0x1D1AD).
unseen_range(0x1D242, 0x1D244).
unseen_range(0x1DA00, 0x1DA36).
unseen_range(0x1DA3B, 0x1DA6C).
unseen_range(0x1DA75, 0x1DA75).
unseen_range(0x1DA84, 0x1DA84).
unseen_range(0x1DA9B, 0x1DA9F).
unseen_range(0x1DAA1, 0x1DAAF).
unseen_range(0x1E000, 0x1E006).
unseen_range(0x1E008, 0x1E018).
unseen_range(0x1E01B, 0x1E021).
unseen_range(0x1E023, 0x1E024).
unseen_range(0x1E026, 0x1E02A).
unseen_range(0x1E08F, 0x1E08F).
unseen_range(0x1E130, 0x1E136).
unseen_range(0x1E2AE, 0x1E2AE).
unseen_range(0x1E2EC, 0x1E2EF).
unseen_range(0x1E4EC, 0x1E4EF).
unseen_range(0x1E8D0, 0x1E8D6).
unseen_range(0x1E944, 0x1E94A).
unseen_range(0xE0000, 0xE0FFF).
unseen_range(0xF0000, 0xFFFFD).
unseen_range(0x100000, 0x10FFFD).
