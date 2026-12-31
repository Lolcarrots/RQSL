:- encoding(utf8).

:- module(rqsl_parser, [
    parse_math_string/2,
    read_string_content/3,
    read_template_content/3,
    seal_codes/2,
    unseal_term/2,
    decimal_written/2,
    normal_codes/2,
    mathnormal_outside/1,
    written_form/2,
    operator_cmd/1,
    mathnormal_error/1
]).

:- dynamic decimal_written/2.

:- use_module(library(lists)).
:- use_module(library(dcg/basics)).

:- discontiguous atom_expr/3.
:- discontiguous cases_rows/3.
:- discontiguous power_rest/4.

parse_math(String, AST) :-
    (string(String) -> string_codes(String, Codes) ; atom_codes(String, Codes)),
    tokenize(Codes, Tokens0),
    known_commands(Tokens0),
    overset_methods(Tokens0, Tokens),
    phrase(program(AST), Tokens).

overset_methods(T0, T) :-
    (   memberchk(cmd('\\overset'), T0)
    ->  ov_tokens(T0, T)
    ;   T = T0
    ).

ov_tokens([], []) :- !.
ov_tokens([cmd('\\overset'), sym('{')|R0], Out) :- !,
    (   R0 = [code_name(M)|R1]
    ->  true
    ;   syntax_message("\\overset is written over an integral or a limit with its bounds, naming its method: \\overset{\\texttt{GaussKronrod}}{\\int_{0}^{1}} x \\mathrm{d}x")
    ),
    (   R1 = [sym('^')|R2]
    ->  (   R2 = [sym('{')|R2b]
        ->  (   group_end(R2b, '{', '}', 0, CloseCell, R3)
            ->  copy_cells(R2, CloseCell, OptT0),
                append(OptT0, [sym('}')], OptT)
            ;   syntax_message("A method's options are not closed")
            )
        ;   syntax_message("A method's options are in braces after its name: \\texttt{GaussKronrod}^{(10^{-12}, 10^{-14})}")
        )
    ;   OptT = [], R3 = R1
    ),
    (   R3 = [sym('}'), sym('{')|R4]
    ->  true
    ;   syntax_message("\\overset{\\texttt{METHOD}}{...} takes the method, then the operator with its bounds in braces of their own: \\overset{\\texttt{GaussKronrod}}{\\int_{0}^{1}}")
    ),
    (   group_end(R4, '{', '}', 0, InnerClose, R5)
    ->  copy_cells(R4, InnerClose, Inner)
    ;   syntax_message("\\overset{\\texttt{METHOD}}{...}: the braces around the operator and its bounds are not closed")
    ),
    (   Inner = [cmd(Op)|InnerRest], memberchk(Op, ['\\int', '\\iint', '\\iiint', '\\oint', '\\lim'])
    ->  true
    ;   syntax_message("\\overset names the method of an integral or a limit, written over the operator with its bounds (\\overset{\\texttt{GaussKronrod}}{\\int_{0}^{1}} x \\mathrm{d}x), and nothing else")
    ),
    overset_method_check(Op, M, OptT),
    ov_tokens(InnerRest, InnerRest1),
    ov_tokens(R5, Rest1),
    (   M == 'Exact'
    ->  append([cmd(Op)|InnerRest1], Rest1, Out)
    ;   append([cmd(Op), int_method(M, OptT)|InnerRest1], Rest1, Out)
    ).
ov_tokens(Cell, Out) :-
    Cell = [T|R],
    Out = [T|R1],
    carry_implicit(Cell, Out),
    ov_tokens(R, R1).

carry_implicit(Old, New) :-
    (   nb_current(implicit_cdots, L), member(X, L), same_term(X, Old)
    ->  b_setval(implicit_cdots, [New|L])
    ;   true
    ).

group_end(L, _, C, 0, L, R) :- L = [sym(C)|R], !.
group_end([sym(C)|R], O, C, D, Cell, Rest) :- !, D1 is D - 1, group_end(R, O, C, D1, Cell, Rest).
group_end([sym(O)|R], O, C, D, Cell, Rest) :- !, D1 is D + 1, group_end(R, O, C, D1, Cell, Rest).
group_end([_|R], O, C, D, Cell, Rest) :- group_end(R, O, C, D, Cell, Rest).

copy_cells(Cell, Stop, []) :- same_term(Cell, Stop), !.
copy_cells(Cell, Stop, Out) :-
    Cell = [T|R],
    Out = [T|R1],
    carry_implicit(Cell, Out),
    copy_cells(R, Stop, R1).

overset_method_check(Op, 'Exact', OptT) :- !,
    (   OptT == []
    ->  true
    ;   format(string(Msg), "\\texttt{Exact} takes no options (over ~w)", [Op]), syntax_message(Msg)
    ).
overset_method_check('\\lim', M, _) :- !,
    format(string(Msg), "\\texttt{~w} is not a method of a limit: a limit is always worked out exactly", [M]),
    syntax_message(Msg).
overset_method_check('\\oint', M, _) :- !,
    format(string(Msg), "\\texttt{~w} is not a method of a line integral around a graph: it is always worked out exactly", [M]),
    syntax_message(Msg).
overset_method_check(_, M, _) :-
    (   memberchk(M, ['GaussKronrod', 'TanhSinh'])
    ->  true
    ;   format(string(Msg), "\\texttt{~w} is not a method of an integral: the methods are \\texttt{Exact} (the one with none named), \\texttt{GaussKronrod} and \\texttt{TanhSinh}", [M]),
        syntax_message(Msg)
    ).

parse_math_string(String, AST) :-
    rqsl_preprocess:open_groups(String, Opened),
    parse_math(Opened, AST).

tokenize([0'\\, 0'c, 0'd, 0'o, 0't, 0xE002|Rs], Cell) :- !,
    Cell = [cmd('\\cdot')|Tokens],
    ( nb_current(implicit_cdots, L) -> true ; L = [] ),
    b_setval(implicit_cdots, [Cell|L]),
    tokenize(Rs, Tokens).
tokenize([0'\\, 0't, 0'e, 0'x, 0't, 0'r, 0'm, 0'{ | Rs], [rich_text(Atom)|Tokens]) :-
    !,
    read_template_content(Rs, Codes, Rest),
    atom_codes(Atom, Codes),
    tokenize(Rest, Tokens).
tokenize([0'\\, 0't, 0'e, 0'x, 0't, 0's, 0'f, 0'{ | Rs], [str(Atom)|Tokens]) :-
    !,
    read_text_content(Rs, Codes, Rest),
    atom_codes(Atom, Codes),
    check_role_name(Atom),
    tokenize(Rest, Tokens).
tokenize([0'\\, 0't, 0'e, 0'x, 0't, 0't, 0't, 0'{ | Rs], [code_name(Atom)|Tokens]) :-
    !,
    read_text_content(Rs, Codes, Rest),
    atom_codes(Atom, Codes),
    tokenize(Rest, Tokens).
tokenize([0'\\, 0't, 0'e, 0'x, 0't, 0'i, 0't, 0'{ | Rs], [textit_content(Atom)|Tokens]) :-
    !,
    read_text_content(Rs, Codes, Rest),
    atom_codes(Atom, Codes),
    tokenize(Rest, Tokens).
tokenize([], []) :- !.
tokenize([1|Rs], [word(Atom)|Tokens]) :- !,
    unseal_piece(Rs, Codes, Rest),
    atom_codes(Atom, Codes),
    tokenize(Rest, Tokens).
tokenize([0'!|Rs], [sym('!')|Tokens]) :- !, tokenize(Rs, Tokens).
tokenize([0'\\, 0't, 0'e, 0'x, 0't, 0'{ | Rs], [text_literal(Atom)|Tokens]) :-
    !,
    read_string_content(Rs, Codes, Rest),
    atom_codes(Atom, Codes),
    tokenize(Rest, Tokens).
tokenize([C|Rs], Tokens) :- code_type(C, space), !, tokenize(Rs, Tokens).
tokenize([0'%|_], _) :- !, percent_error.
tokenize([0'\\|Rs], [cmd(Name)|Tokens]) :-
    peek_next(Rs, C),
    code_type(C, alpha), !,
    read_word(Rs, Codes, Rest),
    atom_codes(Atom, Codes),
    atom_concat('\\', Atom, Name),
    (   ( Name == '\\left', Rest \= [0'||_], Rest \= [0'.|_]
        ; Name == '\\right', Rest \= [0'||_] )
    ->  syntax_message("\\left and \\right are written only as \\left| .. \\right| and \\left. .. \\right|_{..}")
    ;   true
    ),
    (   style_map(Name, _), Rest \= [0'{|_]
    ->  format(string(SMsg), "A style's brace follows it directly: ~w{x}, never ~w {x} or ~w x", [Name, Name, Name]),
        syntax_message(SMsg)
    ;   true
    ),
    tokenize(Rest, Tokens).

tokenize([0'\\, C|Rs], [cmd(Name)|Tokens]) :- !, atom_codes(Name, [0'\\, C]), tokenize(Rs, Tokens).
tokenize([C|Rs], [num(N)|Tokens]) :- code_type(C, digit), !, read_number([C|Rs], N, Rest), tokenize(Rest, Tokens).
tokenize([0xE000|Rs], Cell) :- !,
    Cell = [sym('(')|Tokens],
    ( nb_current(inserted_parens, L) -> true ; L = [] ),
    b_setval(inserted_parens, [Cell|L]),
    tokenize(Rs, Tokens).
tokenize([0xE001|Rs], [sym(')')|Tokens]) :- !, tokenize(Rs, Tokens).
tokenize([C|Rs], [word(Atom)|Tokens]) :- code_type(C, alpha), !, read_word([C|Rs], Codes, Rest), atom_codes(Atom, Codes), tokenize(Rest, Tokens).
tokenize([C|Rs], [sym(Atom)|Tokens]) :- atom_codes(Atom, [C]), tokenize(Rs, Tokens).

known_commands([]).
known_commands([cmd(N)|Ts]) :- !,
    (   atom_concat('\\', A, N), atom_codes(A, [C|_]), code_type(C, alpha), \+ language_command(A)
    ->  no_command(N)
    ;   true
    ),
    known_commands(Ts).
known_commands([_|Ts]) :- known_commands(Ts).

known_command(_, Atom) :- language_command(Atom), !.
known_command(Name, _) :- memberchk(Name, ['\\#', '\\{', '\\}']).

no_command(Name) :-
    (   command_hint(Name, Hint)
    ->  format(string(Msg), "There is no command by the name of: ~w (~w)", [Name, Hint])
    ;   format(string(Msg), "There is no command by the name of: ~w", [Name])
    ),
    throw(error(no_command(Name), context(tokenize, Msg))).

command_hint('\\\\', "it stands only between two rows of a table, of a matrix or of \\begin{cases}").
command_hint('\\[', "a block's \\[ is written once, and closed with \\] before the next").
command_hint('\\ ', "a backslash is followed at once by a command's name").
command_hint('\\dfrac', "a quotient is \\frac{a}{b}").
command_hint('\\tfrac', "a quotient is \\frac{a}{b}").
command_hint('\\lvert', "an absolute value is \\left| .. \\right|").
command_hint('\\rvert', "an absolute value is \\left| .. \\right|").
command_hint('\\vert', "an absolute value is \\left| .. \\right|").
command_hint('\\Vert', "a norm is \\lVert .. \\rVert").
command_hint('\\|', "a norm is \\lVert .. \\rVert").
command_hint('\\mod', "a remainder is a \\bmod b").
command_hint('\\pmod', "a remainder is a \\bmod b").
command_hint('\\partial', "a derivative is written with primes, F^{\\prime}(x), and a function's gradient is \\nabla F(x, y)").
command_hint('\\lparen', "parentheses are written ( and )").
command_hint('\\rparen', "parentheses are written ( and )").
command_hint('\\lbrack', "brackets are written [ and ]").
command_hint('\\rbrack', "brackets are written [ and ]").

syntax_message(Msg) :-
    string_concat(Msg, ".", Text),
    throw(error(syntax_message, context(parse, Text))).

percent_error :-
    throw(error(percent_sign, context(percent,
        "% does not start a comment: a comment is a line that starts with #"))).

read_word([C|Rs], [C|Cs], Rest) :- code_type(C, alpha), !, read_word(Rs, Cs, Rest).
read_word(Rs, [], Rs).

read_number([C|Rs], N, Rest) :- 
    code_type(C, digit), 
    read_digits([C|Rs], Digits, Rest), 
    number_codes(N, Digits),
    (   float(N), \+ decimal_written(N, _)
    ->  atom_codes(Text, Digits), atom_string(Text, Str), assertz(decimal_written(N, Str))
    ;   true
    ).

read_digits([C|Rs], [C|Ds], Rest) :- code_type(C, digit), !, read_digits(Rs, Ds, Rest).
read_digits([0'.|Rs], [0'.|Ds], Rest) :- 
    Rs = [D|_], code_type(D, digit), !,
    read_digits_part(Rs, Ds, Rest).
read_digits(Rs, [], Rs).
read_digits_part([C|Rs], [C|Ds], Rest) :- code_type(C, digit), !, read_digits_part(Rs, Ds, Rest).
read_digits_part(Rs, [], Rs).

peek_next([C|_], C).
peek_next([], -1).

program(program(Stmts)) --> statements(Stmts), { Stmts \= [] }.
statements([S|Ss]) --> statement(S), !, statements_rest(Ss).
statements_rest([S|Ss]) --> statement(S), !, statements_rest(Ss).
statements_rest([]) --> [].
statement(Expr) --> expression(Expr), !.

expression(E) --> comma_seq(E).

comma_seq(E) --> relation(L), !, comma_seq_rest(L, E).
comma_seq_rest(L, bin_op(',', L, R)) --> [sym(',')], !, comma_seq(R).
comma_seq_rest(E, E) --> [].

relation(E) --> comparison(L), !, logic_rest(L, E).

logic_rest(L, E) -->
    logic_op_sym(Op),
    !,
    comparison(R),
    !,
    logic_rest(logic_op(Op, L, R), E).
logic_rest(E, E) --> [].

comparison(E) --> merged(L), !, comparison_rest(L, E).
comparison_rest(L, rel_op('\\neq', L, R)) -->
    [sym(=)], [cmd('\\lnot')], !,
    comparison(R).
comparison_rest(L, rel_op('\\neq', L, R)) -->
    [sym(=)], [cmd('\\neg')], !,
    comparison(R).
comparison_rest(L, labeled_edge(Label, L, R)) -->
    [cmd('\\xrightarrow')], [sym('{')], expression(Label), [sym('}')], !,
    merged(R).
comparison_rest(L, rel_op(Op, L, R)) --> rel_op(Op), !, comparison(R).
comparison_rest(E, E) --> [].

merged(E) --> additive(L), !, merged_rest(L, E).
merged_rest(L, E) --> [cmd('\\merge')], !, additive(R), !, merged_rest(logic_op('\\merge', L, R), E).
merged_rest(E, E) --> [].

logic(E) --> relation(E).

rel_op('=') --> [sym(=)].
rel_op('>') --> [sym(>)].
rel_op('<') --> [sym(<)].
rel_op('\\colonequals') --> [cmd('\\colonequals')].
rel_op('\\neq') --> [cmd('\\neq')].
rel_op('\\leq') --> [cmd('\\leq')].
rel_op('\\geq') --> [cmd('\\geq')].
rel_op('\\subset') --> [cmd('\\subset')].
rel_op('\\subseteq') --> [cmd('\\subseteq')].
rel_op('\\supset') --> [cmd('\\supset')].
rel_op('\\supseteq') --> [cmd('\\supseteq')].
rel_op('\\in') --> [cmd('\\in')].
rel_op('\\notin') --> [cmd('\\notin')].
rel_op('\\ni') --> [cmd('\\ni')].
rel_op('\\le') --> [cmd('\\le')].
rel_op('\\ge') --> [cmd('\\ge')].
rel_op('\\neq') --> [cmd('\\ne')].
rel_op('<') --> [cmd('\\lt')].
rel_op('>') --> [cmd('\\gt')].
rel_op('\\sim') --> [cmd('\\sim')].
rel_op('\\triangleright') --> [cmd('\\triangleright')].
rel_op('\\to') --> [cmd('\\to')].
rel_op('\\rightarrow') --> [cmd('\\rightarrow')].
rel_op('\\nrightarrow') --> [cmd('\\nrightarrow')].
rel_op('\\leftrightarrow') --> [cmd('\\leftrightarrow')].
rel_op('\\mapsto') --> [cmd('\\mapsto')].
rel_op('\\Mapsto') --> [cmd('\\Mapsto')].
rel_op('\\Rsh') --> [cmd('\\Rsh')].
rel_op('\\leftharpoonup') --> [cmd('\\leftharpoonup')].
rel_op('\\leadsto') --> [cmd('\\leadsto')].
rel_op('\\looparrowleft') --> [cmd('\\looparrowleft')].
rel_op('\\prec') --> [cmd('\\prec')].
rel_op('\\rightarrowtriangle') --> [cmd('\\rightarrowtriangle')].

additive(E) --> multiplicative(L), !, additive_rest(L, E).
additive_rest(L, E) --> [sym('+')], !, one_sign, multiplicative(R), !, additive_rest(bin_op('+', L, R), E).
additive_rest(L, E) --> [sym('-')], !, one_sign, multiplicative(R), !, additive_rest(bin_op('-', L, R), E).
additive_rest(_, _) --> [sym('|')], !,
    { syntax_message("| is not used by itself: what holds in a brace goes after \\mid, \\lbrace VALUE \\mid CONDITION \\rbrace, and an absolute value is \\left| .. \\right|") }.
additive_rest(L, E) --> [cmd('\\mid')], !, multiplicative(R), !, additive_rest(conditional(L, R), E).
additive_rest(L, E) --> [cmd('\\cup')], !, multiplicative(R), !, additive_rest(bin_op('\\cup', L, R), E).
additive_rest(L, E) --> [cmd('\\uplus')], !, multiplicative(R), !, additive_rest(bin_op('\\uplus', L, R), E).
additive_rest(E, E) --> [].

one_sign --> [sym(S)], { memberchk(S, ['+', '-']) }, !,
    { syntax_message("Two signs are not written in a row: where both are meant, the second is in parentheses with its value, a - (-b)") }.
one_sign --> [].

multiplicative(E) --> power(L), !, multiplicative_rest(L, E).
multiplicative_rest(L, E) --> [cmd('\\bold')], [sym('{')], [cmd('\\times')], [sym('}')], !, mult_step('\\bold{times}', L, E).
multiplicative_rest(L, E) --> [cmd('\\otimes')], !, mult_step('\\otimes', L, E).
multiplicative_rest(L, E) --> [cmd('\\odot')], !, mult_step('\\odot', L, E).
multiplicative_rest(L, E) --> [cmd('\\boxdot')], !, mult_step('\\boxdot', L, E).
multiplicative_rest(L, E) --> [cmd('\\cap')], !, mult_step('\\cap', L, E).
multiplicative_rest(L, E) --> [cmd('\\sqcap')], !, mult_step('\\sqcap', L, E).
multiplicative_rest(L, E) --> cdot_token(Implicit), !, mult_step_implicit(Implicit, L, E).
multiplicative_rest(L, E) --> [cmd('\\times')], !, mult_step('*', L, E).
multiplicative_rest(L, E) --> [cmd('\\div')], !, mult_step('\\div', L, E).
multiplicative_rest(L, E) --> [cmd('\\setminus')], !, mult_step('\\setminus', L, E).
multiplicative_rest(L, E) --> [cmd('\\operatorname'), sym('{'), word(mod), sym('}')], !, mult_step('\\bmod', L, E).
multiplicative_rest(L, E) --> [cmd('\\bmod')], !, mult_step('\\bmod', L, E).
multiplicative_rest(_, _) --> list_opener, !, { list_juxtaposed }.
multiplicative_rest(L, E) --> paren_next, !, mult_step_implicit(true, L, E).
multiplicative_rest(E, E) --> [].

paren_next, [sym('(')] --> [sym('(')].

list_body_taker(big_op(Op, _, _, _)) :-
    memberchk(Op, ['\\bigcup', '\\bigcap', '\\bigsqcap', '\\biguplus', '\\bigodot', '\\bigotimes']).

call_head_name(symbol(S), S) :- atom(S), \+ operator_cmd(S).
call_head_name(styled_var(Style, N), Name) :- atom(N),
    \+ memberchk(Style, [small, underparen, underbrack, overbrack, underbrace]),
    format(atom(Name), '\\~w{~w}', [Style, N]).
list_call_head(B, Name) :- call_head_name(B, Name), !.
list_call_head(func_call(Fn, [], none, none), Fn) :- atom(Fn), !.
list_call_head(operatorname(N), Name) :- format(atom(Name), '\\operatorname{~w}', [N]).

list_opener, [T] --> [T], { T = cmd('\\lbrace') ; T = cmd('\\{') }, !.
list_opener, [cmd('\\bold'), sym('{'), T] --> [cmd('\\bold'), sym('{'), T],
    { T = cmd('\\lbrace') ; T = sym('(') }, !.

list_juxtaposed :-
    throw(error(list_juxtaposed, context(parse,
        "A list is not multiplied by writing a value right next to it: a product with a list is written with \\cdot."))).

cdot_token(Implicit, S0, S) :-
    S0 = [cmd('\\cdot')|S],
    (   nb_current(implicit_cdots, L), member(X, L), same_term(X, S0)
    ->  Implicit = true
    ;   Implicit = false
    ).

mult_step_implicit(true, L, E) --> power(R), !,
    { ( L = tuple(_) ; R = tuple(_) ), \+ list_body_taker(L) -> list_juxtaposed ; true },
    (   { lim_term(R) }
    ->  multiplicative_rest(R, Rest), { E = beside(L, Rest) }
    ;   multiplicative_rest(beside(L, R), E)
    ).
mult_step_implicit(false, L, E) --> mult_step('*', L, E).

mult_step(Op, L, E) --> power(R), !,
    (   { lim_term(R) }
    ->  multiplicative_rest(R, Rest), { E = bin_op(Op, L, Rest) }
    ;   multiplicative_rest(bin_op(Op, L, R), E)
    ).

lim_term(subscript(func_call('\\lim', [], none, none), _)).

logic_op_sym('\\land') --> [cmd('\\land')].
logic_op_sym('\\lor')  --> [cmd('\\lor')].
logic_op_sym('\\land') --> [cmd('\\wedge')].
logic_op_sym('\\lor')  --> [cmd('\\vee')].
logic_op_sym('\\oplus') --> [cmd('\\oplus')].
logic_op_sym('\\forall') --> [cmd('\\forall')].

power(E) --> atom_expr(B), !, power_rest(B, E).
power_rest(B, E) --> [cmd('\\llparenthesis')], !,
    (   { list_call_head(B, Name) }
    ->  []
    ;   { syntax_message("What is before \\llparenthesis is a function's name, F\\llparenthesis LIST, .. \\rrparenthesis") }
    ),
    comma_args(Args),
    (   [cmd('\\rrparenthesis')]
    ->  []
    ;   { syntax_message("\\llparenthesis .. \\rrparenthesis: the lists are separated by commas and closed by \\rrparenthesis") }
    ),
    power_rest(func_call(Name, Args, none, list_call), E).
power_rest(B, E) --> [sym('!')], !,
    (   [sym('!')]
    ->  { syntax_message("A ! is written right after the one value it takes, as in 5!, and another ! is not a value: the factorial of a factorial is written (5!)!") }
    ;   power_rest(factorial(B), E)
    ).
power_rest(B, E) --> [sym('^')], [sym('{')], [cmd('\\blacktriangleleft')], [sym('}')], !, power_rest(rev_scan_dir(B), E).
power_rest(B, E) --> [sym('^')], [sym('{')], [cmd('\\circ')], !,
    (   { list_call_head(B, Name) }
    ->  []
    ;   { syntax_message("What is before ^{\\circ N} is a function's name, F^{\\circ N}(x)") }
    ),
    (   expression(N), [sym('}')]
    ->  []
    ;   { syntax_message("In F^{\\circ N}, \\circ is followed by one value, then }") }
    ),
    (   [sym('(')]
    ->  comma_args(Args), [sym(')')], { Kind = none }
    ;   [cmd('\\llparenthesis')]
    ->  comma_args(Args),
        (   [cmd('\\rrparenthesis')]
        ->  []
        ;   { syntax_message("\\llparenthesis .. \\rrparenthesis: the lists are separated by commas and closed by \\rrparenthesis") }
        ),
        { Kind = list_call }
    ;   { syntax_message("F^{\\circ N} is called on its input, F^{\\circ N}(x), or over lists, F^{\\circ N}\\llparenthesis LIST \\rrparenthesis") }
    ),
    power_rest(composed(N, func_call(Name, Args, none, Kind)), E).
power_rest(B, E) --> [sym('^')], [sym('{')], [cmd('\\prime')], !, prime_cmd_rest(1, Count), [sym('}')],
    prime_func_or_deriv(B, Count, E).

power_rest(B, E) --> transpose_mark, !, {
    T = func_call('\\operatorname{transpose}', [B], none, none), paren_mark(T, T) },
    power_rest(T, E).
power_rest(B, E) --> [sym('^')], !, superscript(P),
    (   { call_head_name(B, Name) }, [sym('(')]
    ->  comma_args(Args), [sym(')')],
        power_rest(func_call(Name, Args, P, none), E)
    ;   [sym('^')]
    ->
        { syntax_message("A power has one superscript: a^{b}^{c} is written a^{b^{c}}, or (a^{b})^{c}") }
    ;   power_rest(bin_op('^', B, P), E)
    ).
power_rest(B, E) --> { B == func_call('\\lim', [], none, none) },
    [sym('_'), sym('{')], lim_one_sided(S), [sym('}')], !,
    power_rest(subscript(B, S), E).
power_rest(B, E) --> { B = styled_var(mathcal, 'G') },
    [sym('_')], subscript(S), [sym('(')], !, comma_args(Args), [sym(')')],
    power_rest(func_call('\\mathcal{G}', Args, none, S), E).
power_rest(B, E) --> [sym('_')], [sym('{')], [cmd('\\circ')], !,
    (   expression(N), [sym('}')]
    ->  []
    ;   { syntax_message("In TOKEN_{\\circ N}, \\circ is followed by one value, then }") }
    ),
    power_rest(spawn_count(B, N), E).
power_rest(B, E) --> [sym('_')], !, subscript(S), power_rest(subscript(B, S), E).
power_rest(B, E) --> [sym('''')], !, prime_seq(1, Count), prime_func_or_deriv(B, Count, E).
power_rest(E, E) --> [].

superscript(E) --> braced(E), !, { whole_values([E]) }.
superscript(_) --> [T], { T \== sym('{'), syntax_message("A superscript is written in braces, as in x^{2} and x^{22}") }.

subscript(E) --> braced(E), !.
subscript(_) --> [T], { T \== sym('{'), syntax_message("A subscript is written in braces, as in LIST_{\\small{2}} and \\sum_{i=1}^{3}") }.

braced(_) --> [sym('{'), sym('}')], !, { empty_group_error }.
braced(E) --> [sym('{')], expression(E), [sym('}')].

transpose_mark --> [sym('^'), sym('{'), cmd('\\mathsf'), sym('{'), word('T'), sym('}'), sym('}')].

lim_one_sided(rel_op('\\to', V, one_sided(P, Side))) -->
    power(V), [cmd('\\to')],
    (   [sym('-')] -> one_sign, atom_expr(A), { P = unary_minus(A) } ; atom_expr(P) ),
    [sym('^')], side_mark(Side).

side_mark(S) --> [sym('{'), sym(S), sym('}')], { S == '+' ; S == '-' }, !.

prime_func_or_deriv(B, Count, E) -->
    [sym('(')], !,
    comma_args(Args), [sym(')')],
    { format_prime_func_name(B, Count, FuncName) },
    power_rest(func_call(FuncName, Args, none, none), E).
prime_func_or_deriv(B, Count, E) -->
    power_rest(derivative(B, number(Count)), E).

prime_seq(N, Total) --> [sym('''')], !, { N1 is N + 1 }, prime_seq(N1, Total).
prime_seq(N, N) --> [].

prime_cmd_rest(N, Total) --> [cmd('\\prime')], !, { N1 is N + 1 }, prime_cmd_rest(N1, Total).
prime_cmd_rest(N, N) --> [].

atom_expr(Result) --> paren_open(Written), !, expression(E), [sym(')')],
    (   transpose_mark
    ->
        { paren_wrap(E, Arg), Result = func_call('\\operatorname{transpose}', [Arg], none, none) }
    ;   { paren_wrap(E, Result), ( Written == true -> paren_mark(E, Result) ; true ) }
    ).

paren_open(Written, S0, S) :-
    S0 = [sym('(')|S],
    (   nb_current(inserted_parens, L), member(X, L), same_term(X, S0)
    ->  Written = false
    ;   Written = true
    ).

paren_mark(E, R) :-
    (   compound(E), same_term(E, R)
    ->  ( nb_current(paren_marks, L) -> true ; L = [] ),
        b_setval(paren_marks, [E|L])
    ;   true
    ).

paren_marked(T) :-
    nb_current(paren_marks, L),
    member(X, L), same_term(X, T), !.

atom_expr(_) --> [sym('{')], [sym('}')], !, { empty_group_error }.
atom_expr(_) --> [sym('{')], expression(bin_op(',', _, _)), [sym('}')], { bare_comma_error }.

atom_expr(Result) -->
    [cmd('\\operatorname')], !, [sym('{')], [word(Name)], [sym('}')],
    operatorname_rest(Name, Result).

operatorname_rest(Name, func_call(OpName, Args, none, none)) -->
    [sym('(')], !,
    comma_args(Args), [sym(')')],
    { format(atom(OpName), '\\operatorname{~w}', [Name]) }.
operatorname_rest(Name, _) -->
    [sym('[')],
    { format(atom(OpName), '\\operatorname{~w}', [Name]), function_in_brackets(OpName) }.

operatorname_rest(Name, func_call(OpName, Args, Pow, Base)) -->
    [sym('_')], !,
    subscript(Base),
    ([sym('^')] -> superscript(Pow) ; { Pow = none }),
    [sym('(')], comma_args(Args), [sym(')')],
    { format(atom(OpName), '\\operatorname{~w}', [Name]) }.
operatorname_rest(Name, func_call(OpName, Args, Pow, none)) -->
    [sym('^')], !,
    superscript(Pow),
    [sym('(')], comma_args(Args), [sym(')')],
    { format(atom(OpName), '\\operatorname{~w}', [Name]) }.
operatorname_rest(Name, operatorname(Name)) --> [].
atom_expr(Bare) -->
    [cmd('\\mathcal')], arg_atom(Name), { memberchk(Name, ['N', 'U', 'B', 'E', 'P']) },
    { atom_concat('\\mathcal{', Name, Open), atom_concat(Open, '}', Dist) },
    (   [sym('_')]
    ->  { format(string(Msg), "~w takes no subscript: its parameters are in parentheses, ~w(..)", [Dist, Dist]),
          syntax_message(Msg) }
    ;   \+ [sym('(')], \+ [sym('^')], { Bare = func_call(Dist, [], none, none) }
    ).
atom_expr(func_call(StyledName, Args, Pow, code_name(Solver))) -->
    [cmd(Cmd)], { style_map(Cmd, Style) },
    arg_atom(Name),
    [sym('_')], [sym('{')], [code_name(Solver)], [sym('}')], !,
    (   [sym('^')]
    ->  superscript(Pow)
    ;   { Pow = none }
    ),
    [sym('(')], comma_args(Args), [sym(')')],
    { format(atom(StyledName), '\\~w{~w}', [Style, Name]) }.
atom_expr(func_call(StyledName, Args, none, none)) -->
    [cmd(Cmd)], { style_map(Cmd, Style) },
    arg_atom(Name),
    [sym('(')], !,
    { Style = mathrm, Name = d
    ->  syntax_message("\\mathrm{d} is the d of an integral, never a function's name")
    ;   true },
    comma_args(Args), [sym(')')],
    { format(atom(StyledName), '\\~w{~w}', [Style, Name]) }.
atom_expr(_) -->
    [cmd(Cmd)], { style_map(Cmd, _) }, arg_atom(Name), [sym('[')],
    { format(atom(Shown), '~w{~w}', [Cmd, Name]), called_in_brackets(Shown) }.
atom_expr(styled_var(Style, Var)) --> 
    [cmd(Cmd)], { style_map(Cmd, Style) }, 
    arg_atom(Var),
    { \+ (Style = mathrm, Var = d),
      \+ (Style = mathsf, Var = 'T') }.
atom_expr(styled_var(textit, Content)) --> [textit_content(Content)].
atom_expr(styled_var(small, E)) --> [cmd('\\small')], !, placeholder_arg(E).
atom_expr(node_id(Node, Id)) -->
    [cmd('\\overparen')], [sym('{')],
    node_part(Node),
    colon,
    node_part(Id),
    [sym('}')], !.
atom_expr(styled_var(underparen, E)) --> [cmd('\\underparen')], !, placeholder_arg(E).
atom_expr(styled_var(underbrack, E)) --> [cmd('\\underbrack')], !, placeholder_arg(E).
atom_expr(styled_var(overbrack, E)) --> [cmd('\\overbrack')], !, placeholder_arg(E).
atom_expr(styled_var(underbrace, E)) --> [cmd('\\underbrace')], !, placeholder_arg(E).
atom_expr(boxed(symbol(Cmd))) --> [cmd('\\boxed')], [sym('{')], [cmd(Cmd)], [sym('}')], !,
    { atom_concat('\\', A, Cmd), ( known_command(Cmd, A) -> true ; no_command(Cmd) ) }.

node_part(E) --> braced(E), !, { whole_values([E]) }.
node_part(E) --> power(E).

placeholder_arg(E) -->
    [sym('{')], placeholder_item(E), [sym('}')], !.
placeholder_arg(position_runs(Runs)) -->
    [sym('{')], [cmd('\\bold')], [sym('{')], [sym('[')], [sym('}')], !,
    ( position_run_list(Runs), [cmd('\\bold')], [sym('{')], [sym(']')], [sym('}')], [sym('}')]
    -> []
    ;  { syntax_message("Runs of positions together are written alone in a position\'s wrapper, as in LIST_{\\small{\\bold{[}\\llbracket FIRST, LAST \\rrbracket, \\llbracket FIRST, LAST \\rrbracket\\bold{]}}}, with runs only") } ).
placeholder_arg(position_range(A, B)) -->
    [sym('{')], [cmd('\\llbracket')], !,
    ( expression(bin_op(',', A, B)), [cmd('\\rrbracket')], [sym('}')],
      { B \= bin_op(',', _, _) }
    -> []
    ;  { syntax_message("A run of positions is written alone in a position\'s wrapper, as in LIST_{\\small{\\llbracket FIRST, LAST \\rrbracket}}") } ).
placeholder_arg(_) --> [T], { T \== sym('{'), syntax_message("A position's wrapper has it in braces, as in LIST_{\\small{1}}") }.
placeholder_arg(E) --> braced(E),
    {   E = styled_var(W, _), memberchk(W, [small, underparen, underbrack, overbrack, underbrace])
    ->  syntax_message("A position is written in one wrapper, \\small{idx}, and never in a wrapper inside another")
    ;   true
    }.

some_name(Name) --> [cmd('\\bullet')], ( [num(N)], { integer(N), N >= 0 } -> { atom_concat('\\bullet', N, Name) } ; { Name = '\\bullet' } ).

colon --> [cmd('\\colon')], !.
colon --> [sym(':')].

typed_bindings([bind(N, T)|Bs]) -->
    atom_expr(N), colon, typed_role(T),
    ( [sym(',')] -> typed_bindings(Bs) ; { Bs = [] } ).

typed_role(T) --> [str(T)].
typed_role('\\textcircled{t}') --> [cmd('\\textcircled')], [sym('{')], [word(t)], [sym('}')].

position_run_list([run(A, B)|Rs]) -->
    [cmd('\\llbracket')], expression(bin_op(',', A, B)), [cmd('\\rrbracket')],
    { B \= bin_op(',', _, _) },
    ( [sym(',')] -> position_run_list(Rs) ; { Rs = [] } ).

placeholder_item(symbol(Combined)) -->
    [word(W)], [num(N)], !,
    { number_codes(N, NCodes), atom_codes(W, WCodes),
      append(WCodes, NCodes, CCodes), atom_codes(Combined, CCodes) }.
placeholder_item(symbol(W)) --> some_name(W), !.
placeholder_item(symbol(W)) --> [word(W)], !.
placeholder_item(number(N)) --> [num(N)], !.
placeholder_item(unary_minus(number(N))) --> [sym('-')], [num(N)], !.

atom_expr(_) --> [cmd('\\bold')], [sym('{')], [sym(Br)], [sym('}')], { memberchk(Br, ['[', ']']) }, !,
    { syntax_message("\\bold{[} .. \\bold{]} is written alone in a position\'s wrapper, as in LIST_{\\small{\\bold{[}\\llbracket FIRST, LAST \\rrbracket, ..\\bold{]}}}") }.
atom_expr(_) --> [cmd('\\circ')], !,
    { syntax_message("\\circ is written only as F^{\\circ N} and TOKEN_{\\circ N}") }.
atom_expr(_) --> [cmd('\\llbracket')], !,
    { syntax_message("\\llbracket FIRST, LAST \\rrbracket is written alone in a position\'s wrapper, as in LIST_{\\small{\\llbracket FIRST, LAST \\rrbracket}}") }.
atom_expr(_) --> [cmd('\\rrbracket')], !,
    { syntax_message("\\rrbracket closes \\llbracket FIRST, LAST \\rrbracket, written alone in a position\'s wrapper, as in LIST_{\\small{\\llbracket FIRST, LAST \\rrbracket}}") }.

atom_expr(unary_minus(E)) --> [sym('-')], !, one_sign, power(E).
atom_expr(E) --> [sym('+')], !, one_sign, atom_expr(E).
atom_expr(abs(E)) --> [cmd('\\left'), sym('|')], !, expression(E), [cmd('\\right'), sym('|')],
    (   { E = bin_op(',', _, _) }
    ->  { syntax_message("\\left| .. \\right| is the absolute value of one number, and this has a comma in it: a list's norm is \\lVert .. \\rVert, with the list in parentheses, \\lVert (3, 4) \\rVert") }
    ;   []
    ).
atom_expr(typed_as(Binds, E)) --> [cmd('\\left'), sym('.')], !,
    (   expression(E), [cmd('\\right'), sym('|')], [sym('_'), sym('{')],
        typed_bindings(Binds), [sym('}')]
    ->  []
    ;   { syntax_message("A row read with roles is written \\left. ROW \\right|_{NAME \\colon \\textsf{ROLE}, ..}, where a name that is a token is NAME \\colon \\textcircled{t}") }
    ).

atom_expr(round_nearest_int(E)) -->
    [cmd('\\bold')], [sym('{')], [cmd('\\lfloor')], [sym('}')],
    expression(E),
    [cmd('\\bold')], [sym('{')], [cmd('\\rceil')], [sym('}')], !.
atom_expr(floor_int(E)) -->
    [cmd('\\bold')], [sym('{')], [cmd('\\lfloor')], [sym('}')], !,
    expression(E),
    [cmd('\\bold')], [sym('{')], [cmd('\\rfloor')], [sym('}')].
atom_expr(ceiling_int(E)) -->
    [cmd('\\bold')], [sym('{')], [cmd('\\lceil')], [sym('}')], !,
    expression(E),
    [cmd('\\bold')], [sym('{')], [cmd('\\rceil')], [sym('}')].
atom_expr(BoldParens) -->
    [cmd('\\bold')], [sym('{')], [sym('(')], [sym('}')], !,
    expression(E),
    [cmd('\\bold')], [sym('{')], [sym(')')], [sym('}')],
    { bold_paren_inner(E, BoldParens) }.
atom_expr(round_nearest(E)) --> [cmd('\\lfloor')], expression(E), [cmd('\\rceil')], !.
atom_expr(floor(E)) --> [cmd('\\lfloor')], !, expression(E), [cmd('\\rfloor')].
atom_expr(ceiling(E)) --> [cmd('\\lceil')], !, expression(E), [cmd('\\rceil')].
atom_expr(Norm) --> [cmd('\\lVert')], !, expression(E), [cmd('\\rVert')], { whole_values([E]) }, norm_order(E, Norm).
atom_expr(finv(E)) --> [cmd('\\Finv')], !, atom_expr(E).
atom_expr(bullet) --> [cmd('\\bullet')], !.
atom_expr(_) --> [cmd('\\textcircled')], !,
    { syntax_message("\\textcircled{t} is written only as a role below a row\'s bar, \\left. ROW \\right|_{NAME \\colon \\textcircled{t}}: NAME is a token there") }.
atom_expr(char_len(T)) --> [cmd('\\l')], !,
    (   [sym('_'), sym('{')], expression(T), [sym('}')]
    ->  []
    ;   { throw(error(char_len_syntax, context(parse,
            "\\l is a token's character count, written with the token below it: \\l_{\\mathrm{s}}."))) }
    ).
atom_expr(not_node(E)) --> [cmd('\\neg')], !, atom_expr(E).
atom_expr(not_node(E)) --> [cmd('\\lnot')], !, atom_expr(E).
atom_expr(boolean(true)) --> [cmd('\\top')], !.
atom_expr(boolean(false)) --> [cmd('\\bot')], !.

atom_expr(_) --> [cmd('\\forall')], !,
    { syntax_message("\\forall is written only between two values of an evaluator's rule, V \\forall A") }.
atom_expr(cardinality(E)) --> [cmd('\\#')], !, atom_expr(E).
atom_expr(binomial(N, K)) --> [cmd('\\binom')], !, braced(N), braced(K).

function_in_brackets(Name) :-
    format(string(Msg), "~w[ .. ]: square brackets hold a statement, true or false, and a function's arguments are in parentheses, ~w(..)", [Name, Name]),
    syntax_message(Msg).

called_in_brackets(Name) :-
    format(string(Msg), "~w[ .. ]: square brackets hold a statement, true or false. A function's arguments are in parentheses, ~w(..), and an element of a list is ~w_{\\small{1}}", [Name, Name, Name]),
    syntax_message(Msg).

norm_order(E, norm(E, Ord)) --> [sym('_')], !, subscript(Ord), { whole_values([Ord]) }.
norm_order(E, norm(E, none)) --> [].

atom_expr(number(N)) --> [num(N)], !.
atom_expr(func_call(Fn, Args, none, none)) --> 
    [word(Fn)], [sym('(')], !, comma_args(Args), [sym(')')],
    { validate_func_name(Fn) }.
atom_expr(_) --> [word(Fn)], [sym('[')], { called_in_brackets(Fn) }.
atom_expr(symbol(S)) --> [word(S)], { validate_var_name(S) }, !.
atom_expr(func_call(CmdName, Args, none, none)) -->
    [cmd(Cmd)], { is_greek_or_symbol(Cmd) },
    [sym('(')], !,
    comma_args(Args), [sym(')')],
    { atom_string(Cmd, CmdName) }.
atom_expr(_) --> [cmd(Cmd)], { is_greek_or_symbol(Cmd) }, [sym('[')], { called_in_brackets(Cmd) }.
atom_expr(symbol(S)) --> [cmd(S)], { is_greek_or_symbol(S) }, !.

atom_expr(graph_set(Elements)) --> 
    [cmd('\\bold')], [sym('{')], [cmd('\\lbrace')], [sym('}')], !,
    set_elements(Elements), 
    [cmd('\\bold')], [sym('{')], [cmd('\\rbrace')], [sym('}')].

atom_expr(set(Elements)) --> 
    [cmd('\\lbrace')], !, set_elements(Elements), [cmd('\\rbrace')],
    { Elements \== [] -> true ; empty_brace_error }.
atom_expr(_) --> [cmd('\\{')], !,
    { syntax_message("\\{ is not used: a brace is \\lbrace .. \\rbrace") }.

empty_brace_error :-
    throw(error(empty_brace, context(lbrace,
        "A brace holds at least one value: the empty list is \\emptyset."))).

set_elements([conditional(tuple([E1, E2 | Es]), Cond)]) -->
    set_builder_expr(E1),
    [sym(',')],
    set_builder_expr(E2),
    set_builder_more_slots(Es),
    [cmd('\\mid')], !,
    expression(Cond).

set_elements([conditional(Expr, Cond)]) --> 
    set_builder_expr(Expr), 
    [cmd('\\mid')], !,
    expression(Cond),
    { whole_values([Expr]) }.

set_elements([E|Es]) --> relation(E), !, set_elements_rest(Es), { whole_values([E|Es]) }.
set_elements([]) --> [].
set_elements_rest([E|Es]) --> [sym(',')], !, relation(E), !, set_elements_rest(Es).
set_elements_rest([]) --> [].

set_builder_more_slots([E|Es]) --> [sym(',')], !, set_builder_expr(E), set_builder_more_slots(Es).
set_builder_more_slots([]) --> [].

set_builder_expr(E) --> multiplicative(E).

atom_expr(string(S)) --> [str(S)], !.
atom_expr(code_name(S)) --> [code_name(S)], !.
atom_expr(string_literal(S)) --> [text_literal(S)], !.

atom_expr(list(Elements)) -->
    [rich_text(Content)],
    { parse_rich_text(Content, Elements) }.

atom_expr(symbol(S)) --> [cmd(S)], { \+ is_reserved_cmd(S), \+ is_func(S), \+ operator_cmd(S) },
    { written_form(S, Form)
    ->  format(string(Msg), "~w by itself is nothing: it is written ~w", [S, Form]), syntax_message(Msg)
    ;   no_command(S) }.

written_form('\\text', "\\text{..}").
written_form('\\textrm', "\\textrm{..}").
written_form('\\textsf', "\\textsf{Int}").
written_form('\\texttt', "\\texttt{..}").
written_form('\\xrightarrow', "A \\xrightarrow{WEIGHT} B").
written_form('\\overset', "\\overset{\\texttt{GaussKronrod}}{\\int_{0}^{1}} x \\mathrm{d}x").
written_form('\\blacktriangleleft', "ACTION^{\\blacktriangleleft}").
written_form('\\llparenthesis', "F\\llparenthesis LIST, .. \\rrparenthesis").
written_form('\\rrparenthesis', "F\\llparenthesis LIST, .. \\rrparenthesis").
written_form('\\prime', "F^{\\prime}(x)").
written_form('\\operatorname', "\\operatorname{concat}(..)").
written_form('\\bold', "\\bold{(} .. \\bold{)}").
written_form('\\small', "LIST_{\\small{1}}").
written_form('\\underparen', "GRAPH_{\\underparen{1}}").
written_form('\\underbrack', "GRAPH_{\\underbrack{1}}").
written_form('\\overbrack', "GRAPH_{\\overbrack{1}}").
written_form('\\underbrace', "TOKEN_{\\underbrace{1}}").
written_form('\\overparen', "\\overparen{NODE \\colon ID}").
written_form('\\colon', "\\overparen{NODE \\colon ID}").
written_form('\\begin', "\\begin{pmatrix} 1 & 2 \\\\ 3 & 4 \\end{pmatrix}").
written_form('\\end', "\\begin{pmatrix} 1 & 2 \\\\ 3 & 4 \\end{pmatrix}").
written_form('\\hline', "\\begin{tabular}{|l} NAMES \\\\ \\hline ROWS \\end{tabular}").
written_form('\\Finv', "NAME \\in \\Finv(..)").
written_form('\\iint', "\\iint_{(x, y) \\in REGION} x \\mathrm{d}x \\mathrm{d}y").
written_form('\\iiint', "\\iiint_{(x, y, z) \\in REGION} x \\mathrm{d}x \\mathrm{d}y \\mathrm{d}z").
written_form('\\oint', "\\oint_{(A \\looparrowleft B) \\in GRAPH} x \\mathrm{d}x").

operator_cmd(C) :-
    atom_concat('\\', Bare, C),
    memberchk(Bare, [colonequals, neq, leq, geq, subset, subseteq, supset, supseteq,
        in, notin, ni, le, ge, ne, lt, gt, sim, triangleright,
        to, rightarrow, nrightarrow, leftrightarrow, mapsto, 'Mapsto', 'Rsh', leftharpoonup,
        leadsto, looparrowleft, prec, rightarrowtriangle,
        land, lor, wedge, vee, oplus, merge, forall,
        cup, uplus, mid,
        cdot, times, div, setminus, bmod, otimes, odot, boxdot, cap, sqcap,
        rbrace, rfloor, rceil, hline, colon, rangle, rVert]).

atom_expr(square_bracket(E)) --> [sym('[')], !, expression(E), [sym(']')].

atom_expr(_) --> [cmd('\\frac')], [sym('{')], [cmd(Cmd)], { style_map(Cmd, mathrm) },
    [sym('{')], [word(d)], [sym('}')], !,
    { syntax_message("A derivative is written with primes, F^{\\prime}(x), not as a fraction") }.

atom_expr(_) --> [cmd('\\frac')], derivative_as_fraction,
    { syntax_message("A derivative is written with primes, F^{\\prime}(x), not as a fraction (and a product with d in it is d \\cdot x)") }.
atom_expr(fraction(N, D)) --> [cmd('\\frac')], !, braced(N), braced(D).

derivative_as_fraction([sym('{'), word(d)|Above], _) :-
    ( Above = [sym('}')|_] ; Above = [sym('^')|_] ; written_side_by_side(Above) ), !,
    group_end(Above, '{', '}', 0, _, [sym('{'), word(d)|Below]),
    written_side_by_side(Below).

written_side_by_side(S) :-
    S = [cmd('\\cdot')|_], nb_current(implicit_cdots, L), member(X, L), same_term(X, S), !.

atom_expr(sqrt_n(N, X)) --> [cmd('\\sqrt')], [sym('[')], !, expression(N), [sym(']')], braced(X).
atom_expr(sqrt(X)) --> [cmd('\\sqrt')], !, braced(X).

atom_expr(_) --> [cmd('\\lim'), sym('(')], { func_parens_error('\\lim', '') }.
atom_expr(func_call(Fn, Args, none, none)) --> 
    [cmd(Fn)], { is_func(Fn) }, 
    [sym('(')], !, comma_args(Args), [sym(')')].

atom_expr(_) --> [cmd(Fn)], { is_func(Fn) }, [sym('[')], { function_in_brackets(Fn) }.

atom_expr(func_call(Name, Args, none, none)) -->
    [cmd(Fn)], { is_func(Fn) },
    [sym('^')], [sym('{')], [cmd('\\prime')], !, prime_cmd_rest(1, Count), [sym('}')],
    [sym('(')], comma_args(Args), [sym(')')],
    { make_prime_string(Count, P), atom_concat(Fn, P, Name) }.
atom_expr(func_call(Name, Args, none, none)) -->
    [cmd(Fn)], { is_func(Fn) },
    [sym('''')], !, prime_seq(1, Count),
    [sym('(')], comma_args(Args), [sym(')')],
    { make_prime_string(Count, P), atom_concat(Fn, P, Name) }.

atom_expr(func_call(Fn, Args, Pow, none)) -->
    [cmd(Fn)], { is_func(Fn) },
    [sym('^')], superscript(Pow),
    [sym('(')], !, comma_args(Args), [sym(')')].

atom_expr(func_call('\\log', Args, none, Base)) -->
    [cmd('\\log')], [sym('_')], !, subscript(Base),
    [sym('(')], comma_args(Args), [sym(')')].

atom_expr(func_call(Fn, [], none, none)) --> 
    [cmd(Fn)], { is_func(Fn) }, 
    \+ [sym('(')], \+ [sym('^')],
    (   ( func_runs_into_operand ; [sym('{')] ; { Fn == '\\lim' }, \+ [sym('_')] )
    ->  { func_parens_error(Fn, '') }
    ;   []
    ).
atom_expr(_) -->
    [cmd(Fn)], { is_func(Fn) }, [sym('^')], superscript(Pow),
    \+ [sym('(')],
    ( func_runs_into_operand ; [sym('{')] ), !,
    { power_text(Pow, PT), format(atom(P), '^{~w}', [PT]), func_parens_error(Fn, P) }.

func_parens_error('\\lim', _) :-
    syntax_message("\\lim is written with its point below it and its body in parentheses, \\lim_{x \\to 0} (\\frac{\\sin(x)}{x})").
func_parens_error(Fn, '') :-
    format(atom(Msg), "A function takes its argument in parentheses, ~w(x)", [Fn]),
    syntax_message(Msg).
func_parens_error(Fn, Pow) :-
    format(atom(Msg), "A function's argument is in parentheses, and a power on its name in braces, ~w~w(x).", [Fn, Pow]),
    throw(error(func_parens, context(parse, Msg))).

power_text(number(N), T) :- !, format(atom(T), '~w', [N]).
power_text(symbol(S), S) :- !.
power_text(_, '..').

func_runs_into_operand(S, S) :-
    (   S = [cmd('\\cdot')|_], nb_current(implicit_cdots, L), member(X, L), same_term(X, S)
    ->  true
    ;   S = [T|_], operand_start(T)
    ).

operand_start(num(_)).
operand_start(word(_)).
operand_start(cmd(C)) :-
    atom_concat('\\', Bare, C),
    \+ rqsl_preprocess:skip_mult_cmd(Bare).

atom_expr(sum(Var, Low, High)) --> [cmd('\\sum')], !, bounds(Var, Low, High).
atom_expr(product(Var, Low, High)) --> [cmd('\\prod')], !, bounds(Var, Low, High).
atom_expr(big_op('\\bigwedge', Var, Low, High)) --> [cmd('\\bigwedge')], !, bounds(Var, Low, High).
atom_expr(big_op('\\bigvee', Var, Low, High)) --> [cmd('\\bigvee')], !, bounds(Var, Low, High).
atom_expr(big_op('\\bigoplus', Var, Low, High)) --> [cmd('\\bigoplus')], !, bounds(Var, Low, High).
atom_expr(big_op('\\bigcup', Var, Low, High)) --> [cmd('\\bigcup')], !, bounds(Var, Low, High).
atom_expr(big_op('\\bigcap', Var, Low, High)) --> [cmd('\\bigcap')], !, bounds(Var, Low, High).
atom_expr(big_op('\\bigsqcap', Var, Low, High)) --> [cmd('\\bigsqcap')], !, bounds(Var, Low, High).
atom_expr(big_op('\\biguplus', Var, Low, High)) --> [cmd('\\biguplus')], !, bounds(Var, Low, High).
atom_expr(big_op('\\bigodot', Var, Low, High)) --> [cmd('\\bigodot')], !, bounds(Var, Low, High).
atom_expr(big_op('\\bigotimes', Var, Low, High)) --> [cmd('\\bigotimes')], !, bounds(Var, Low, High).
atom_expr(inner_product([L, R])) --> 
    [cmd('\\langle')], !, 
    relation(L),
    [sym(',')], 
    relation(R),
    [cmd('\\rangle')],
    { whole_values([L, R]) }.

atom_expr(R) --> 
    [cmd('\\int')], !, int_method(Meth), bounds(_, Low, High), 
    optional_cdot,
    mult_until_diff(Body),
    optional_cdot,
    diff_var(Var),
    { with_method(Meth, integral(Body, Var, Low, High), R) }.
atom_expr(R) --> 
    [cmd('\\iiint')], !, int_method(Meth), bounds(_, Low, High), 
    optional_cdot,
    mult_until_diff(Body),
    diff_vars_with_cdot(Diffs),
    { with_method(Meth, multi_integral(iiint, Body, Diffs, Low, High), R) }.
atom_expr(R) --> 
    [cmd('\\iint')], !, int_method(Meth), bounds(_, Low, High), 
    optional_cdot,
    mult_until_diff(Body),
    diff_vars_with_cdot(Diffs),
    { with_method(Meth, multi_integral(iint, Body, Diffs, Low, High), R) }.

int_method(m(M, O)) --> [int_method(M, OT)], !,
    {   OT == []
    ->  O = none
    ;   phrase(superscript(O), OT)
    ->  true
    ;   syntax_message("A method's options are numbers in a tuple: \\texttt{GaussKronrod}^{(10^{-12}, 10^{-14})}")
    }.
int_method(none) --> [].
with_method(none, E, E) :- !.
with_method(m(M, O), E, with_method(M, O, E)).
atom_expr(integral(line, Body, Var, Low, High)) --> 
    [cmd('\\oint')], !, bounds(_, Low, High), 
    optional_cdot,
    mult_until_diff(Body),
    optional_cdot,
    diff_var(Var).

optional_cdot --> [cmd('\\cdot')], !.
optional_cdot --> [].

mult_until_diff(E) --> power(L), !, mult_until_diff_rest(L, E).

mult_until_diff_rest(L, L, [cmd('\\cdot')|Rest], [cmd('\\cdot')|Rest]) :-
    phrase(diff_var(_), Rest, _), !.
mult_until_diff_rest(L, E) --> 
    cdot_token(Implicit), !,
    power(R), 
    { Implicit == true -> LR = beside(L, R) ; LR = bin_op('*', L, R) },
    mult_until_diff_rest(LR, E).
mult_until_diff_rest(E, E) --> [].

diff_vars_with_cdot([V|Vs]) --> optional_cdot, diff_var(V), !, diff_vars_rest(Vs).
diff_vars_rest([V|Vs]) --> optional_cdot, diff_var(V), !, diff_vars_rest(Vs).
diff_vars_rest([]) --> [].

atom_expr(gradient(Body, Vars)) --> [cmd('\\nabla')], [sym('_')], !, [sym('{')], nabla_var_list(Vars), [sym('}')], optional_cdot, power(Body).

atom_expr(func_call(laplacian, [Body], none, none)) -->
    [cmd('\\nabla')], [sym('^')], [sym('{')], [num(2)], [sym('}')], !,
    optional_cdot, atom_expr(Body).

atom_expr(divergence(Body)) -->
    [cmd('\\nabla')], [cmd('\\cdot')], !,
    optional_cdot, power(Body).

atom_expr(curl(Body)) -->
    [cmd('\\nabla')], [cmd('\\times')], !,
    optional_cdot, power(Body).

atom_expr(gradient(Body, [])) -->
    [cmd('\\nabla')], \+ [sym('_')], \+ [sym('^')], \+ [cmd('\\cdot')], \+ [cmd('\\times')],
    power(Body), !.
atom_expr(_) --> [cmd('\\nabla')], \+ [sym('_')], \+ [sym('^')],
    { syntax_message("\\nabla by itself is nothing: it is written \\nabla F(1, 2)") }.

atom_expr(matrix(Rows)) --> matrix_env(Type), !, matrix_rows(Rows), !, matrix_end(Type).

atom_expr(cases(Pieces)) --> [cmd('\\begin')], [sym('{')], [word(cases)], [sym('}')], !, cases_rows(Pieces), !, [cmd('\\end')], [sym('{')], [word(cases)], [sym('}')].

arg_atom(Atom) --> [sym('{')], [word(Atom)], [sym('}')].

whole_values(Es) :-
    (   member(bin_op(',', _, _), Es)
    ->  bare_comma_error
    ;   true
    ).

bare_comma_error :-
    syntax_message("A comma with nothing around it makes no list, and one value is written here: a list as that value is written in parentheses, (1, 2)").

comma_args([A|As]) --> relation(A), !, comma_args_rest(As), { whole_values([A|As]) }.
comma_args([]) --> [].
comma_args_rest([A|As]) --> [sym(',')], !, relation(A), !, comma_args_rest(As).
comma_args_rest([]) --> [].

paren_wrap(bin_op(',', L, R), tuple(Elems)) :- !,
    paren_comma_flatten(bin_op(',', L, R), Elems),
    whole_values(Elems).
paren_wrap(E, parens(E)) :- access_like_with_placeholder(E), !.
paren_wrap(E, E).

bold_paren_inner(bin_op(',', L, R), bold_parens(tuple(Elems))) :- !,
    paren_comma_flatten(bin_op(',', L, R), Elems),
    whole_values(Elems).
bold_paren_inner(E, bold_parens(E)).

access_like_with_placeholder(subscript(_, S))     :- subscript_uses_placeholder(S), !.
access_like_with_placeholder(parens(_)).

subscript_uses_placeholder(styled_var(small, _))      :- !.
subscript_uses_placeholder(styled_var(underparen, _)) :- !.
subscript_uses_placeholder(styled_var(underbrack, _)) :- !.
subscript_uses_placeholder(styled_var(overbrack, _))  :- !.
subscript_uses_placeholder(styled_var(underbrace, _)) :- !.
subscript_uses_placeholder(symbol(N))                 :- placeholder_name(N), !.
subscript_uses_placeholder(bin_op(_, L, R))           :-
    ( subscript_uses_placeholder(L) ; subscript_uses_placeholder(R) ), !.
subscript_uses_placeholder(beside(L, R))              :-
    ( subscript_uses_placeholder(L) ; subscript_uses_placeholder(R) ), !.
subscript_uses_placeholder(unary_minus(E))            :- subscript_uses_placeholder(E), !.
subscript_uses_placeholder(tuple(Es))                 :- member(E, Es), subscript_uses_placeholder(E), !.
subscript_uses_placeholder(rel_op(_, L, R))           :-
    ( subscript_uses_placeholder(L) ; subscript_uses_placeholder(R) ), !.
subscript_uses_placeholder(logic_op(_, L, R))         :-
    ( subscript_uses_placeholder(L) ; subscript_uses_placeholder(R) ), !.

placeholder_name(N) :- atom(N), atom_concat(idx, _, N), !.
placeholder_name(N) :- atom(N), atom_concat(node, _, N), !.
placeholder_name(N) :- atom(N), atom_concat(edge, _, N), !.
placeholder_name(N) :- atom(N), atom_concat(weight, _, N), !.

paren_comma_flatten(bin_op(',', L, R), [L|Rest]) :- !,
    paren_comma_flatten(R, Rest).
paren_comma_flatten(E, [E]).

nabla_var(V) --> [word(V)], !.
nabla_var(A) --> [cmd(Cmd)], { style_map(Cmd, Style) }, !, [sym('{')], [word(V)], [sym('}')],
    { format(atom(A), "\\~w{~w}", [Style, V]) }.
nabla_var(V) --> [cmd(V)], { is_greek_or_symbol(V) }, !.
nabla_var_list([V|Vs]) --> nabla_var(V), ( [sym(',')] -> nabla_var_list(Vs) ; { Vs = [] } ).

diff_var(symbol(V)) --> [cmd(Cmd)], { style_map(Cmd, mathrm) }, [sym('{')], [word(d)], [sym('}')], [word(V)], !.
diff_var(symbol(V)) --> [cmd(Cmd)], { style_map(Cmd, mathrm) }, [sym('{')], [word(d)], [sym('}')], [cmd(V)], { is_greek_or_symbol(V) }, !.
diff_var(styled_var(Style, V)) --> [cmd(Cmd)], { style_map(Cmd, mathrm) }, [sym('{')], [word(d)], [sym('}')], 
    [cmd(Cmd2)], { style_map(Cmd2, Style) }, [sym('{')], [word(V)], [sym('}')], !.

bounds(Var, Low, High) --> 
    ([sym('_')] -> subscript(LowRaw), { extract_var_val(LowRaw, Var, Low) } ; { Var=none, Low=none }),
    ([sym('^')] -> superscript(High) ; { High=none }).

extract_var_val(rel_op('=', V, Val), V, Val) :- !.
extract_var_val(E, none, E).

matrix_rows([R|Rs]) --> matrix_row(R), !, matrix_rows_rest(Rs).
matrix_rows_rest([R|Rs]) --> [cmd(RowSep)], { is_row_separator(RowSep) }, !, matrix_row(R), !, matrix_rows_rest(Rs).
matrix_rows_rest([]) --> [].

matrix_row([C|Cs]) --> matrix_entry(C), !, matrix_row_rest(Cs).
matrix_row_rest([C|Cs]) --> [sym('&')], !, matrix_entry(C), !, matrix_row_rest(Cs).
matrix_row_rest([]) --> [].

matrix_entry(E) --> expression(E),
    (   { E = bin_op(',', _, _) }
    ->  { syntax_message("An entry of a matrix is one value, and this one has a comma with nothing around it: entries are separated by &, as in 1 & 2, and a list as one entry is written in parentheses, (1, 2)") }
    ;   []
    ).

cases_rows(Rows) --> cases_row(Expr, Cond), !, cases_rows_from(Cond, Expr, Rows).
cases_rows_from(otherwise, Expr, [case(Expr, otherwise)]) --> !,
    (   [cmd(RowSep)], { is_row_separator(RowSep) }, cases_row(_, _)
    ->  { syntax_message("\\operatorname{otherwise} is written in the last row of a \\begin{cases}: the rows are read from the top until a condition holds, and it holds wherever it is reached, so a row below it is never used") }
    ;   []
    ).
cases_rows_from(Cond, Expr, [case(Expr, Cond)|Rs]) --> [cmd(RowSep)], { is_row_separator(RowSep) }, !, cases_rows(Rs).
cases_rows_from(_, _, _) --> [cmd('\\end')],
    { syntax_message("A \\begin{cases} ends with a row VALUE & \\operatorname{otherwise}, the value where no condition above it holds, and this one has no such row (where there is no value to give, the row is \\varnothing & \\operatorname{otherwise})") }.

cases_row(Expr, Cond) --> cases_value(Expr), !, cases_amp, cases_condition(Cond).

cases_amp --> [sym('&')], !.
cases_amp --> { syntax_message("A row of cases is VALUE & \\operatorname{if} CONDITION, or VALUE & \\operatorname{otherwise}: this row has no &") }.

is_row_separator(Cmd) :- 
    atom_codes(Cmd, Codes),
    (   Codes = [92, 92]
    ;   Codes = [92]
    ).

cases_condition(Cond) -->
    operatorname_if, !,
    expression(Cond).
cases_condition(otherwise) -->
    operatorname_otherwise, !.
cases_condition(_) --> cases_condition_wrong.

cases_condition_wrong -->
    [cmd(C), sym('{'), word(W), sym('}')], { memberchk(W, [if, otherwise]) }, !,
    { format(string(M), "~w{~w} is not \\operatorname{~w}: a row of cases is VALUE & \\operatorname{if} CONDITION, or VALUE & \\operatorname{otherwise}", [C, W, W]),
      syntax_message(M) }.
cases_condition_wrong -->
    [text_literal(W)], { memberchk(W, [if, otherwise]) }, !,
    { format(string(M), "\\text{~w} is a text, not \\operatorname{~w}: a row of cases is VALUE & \\operatorname{if} CONDITION, or VALUE & \\operatorname{otherwise}", [W, W]),
      syntax_message(M) }.
cases_condition_wrong -->
    [word(W)], { memberchk(W, [if, otherwise]) }, !,
    { format(string(M), "~w, written on its own, is not \\operatorname{~w}: a row of cases is VALUE & \\operatorname{if} CONDITION, or VALUE & \\operatorname{otherwise}", [W, W]),
      syntax_message(M) }.
cases_condition_wrong -->
    { syntax_message("A row of cases has its condition after \\operatorname{if} (VALUE & \\operatorname{if} CONDITION), or is VALUE & \\operatorname{otherwise}: this row's condition has no \\operatorname{if}") }.

operatorname_if --> [cmd('\\operatorname'), sym('{'), word(if), sym('}')].

operatorname_otherwise --> [cmd('\\operatorname'), sym('{'), word(otherwise), sym('}')].

cases_value(Expr) --> logic(Expr), no_comma_in_cases.

no_comma_in_cases --> [sym(',')], !,
    { syntax_message("The value of a row of \\begin{cases} is one value with no comma after it, VALUE & \\operatorname{if} CONDITION: a list as the value is written in parentheses, (1, 2)") }.
no_comma_in_cases --> [].

is_greek_or_symbol(Cmd) :- member(Cmd, [
    '\\alpha', '\\beta', '\\gamma', '\\delta', '\\epsilon', '\\varepsilon',
    '\\zeta', '\\eta', '\\theta', '\\vartheta', '\\iota', '\\kappa',
    '\\lambda', '\\mu', '\\nu', '\\xi', '\\omicron', '\\pi', '\\varpi',
    '\\rho', '\\varrho', '\\sigma', '\\varsigma', '\\tau', '\\upsilon',
    '\\phi', '\\varphi', '\\chi', '\\psi', '\\omega',
    '\\Gamma', '\\Delta', '\\Theta', '\\Lambda', '\\Xi', '\\Pi',
    '\\Sigma', '\\Upsilon', '\\Phi', '\\Psi', '\\Omega',
    '\\Alpha', '\\Beta', '\\Epsilon', '\\Zeta', '\\Eta', '\\Iota', '\\Kappa',
    '\\Mu', '\\Nu', '\\Omicron', '\\Rho', '\\Tau', '\\Chi',
    '\\infty', '\\emptyset', '\\varnothing'
]).

is_func(Cmd) :- rqsl_preprocess:func_command(Cmd).

is_reserved_cmd(Cmd) :- member(Cmd, ['\\frac', '\\sqrt', '\\sum', '\\prod', '\\int', '\\iint', '\\iiint', 
                                      '\\oint', '\\begin', '\\end', '\\left', '\\right',
                                      '\\cdot', '\\times',
                                      '\\small', '\\underparen', '\\overparen', '\\underbrack', '\\overbrack', '\\underbrace', '\\boxed', '\\prime', '\\colon',
                                      '\\langle', '\\rangle',
                                      '\\mathbf', '\\mathrm', '\\mathtt', '\\mathcal', '\\mathbb', '\\mathds',
                                      '\\mathsf',
                                      '\\#',
                                      '\\lfloor', '\\rfloor', '\\lceil', '\\rceil',
                                      '\\lbrace', '\\rbrace', '\\{', '\\}', '\\bold',
                                      '\\operatorname', '\\nabla',
                                      '\\bigwedge', '\\bigvee', '\\bigoplus',
                                      '\\bigcup', '\\bigcap', '\\bigsqcap',
                                      '\\biguplus', '\\bigodot', '\\bigotimes']).

validate_var_name(Name) :-
    atom(Name),
    atom_length(Name, Len),
    (   Len =:= 1 
    ->  true 
    ;
        memberchk(Name, [idx, node, edge, weight])
    ->  true
    ;   format(atom(Msg), 'A name of several letters is written in a style, such as \\mathrm{~w}.', [Name]),
        throw(error(syntax_error(Msg), _))
    ).

validate_func_name(Name) :-
    atom(Name),
    atom_length(Name, Len),
    (   Len =:= 1
    ->  true
    ;   format(atom(Msg), 'A function name of several letters is written in a style, such as \\mathrm{~w}.', [Name]),
        throw(error(syntax_error(Msg), _))
    ).

matrix_env(_) --> [cmd('\\begin')], [sym('{')], [word(T)], [sym('}')],
    { \+ memberchk(T, [pmatrix, bmatrix, cases, tabular]) }, !,
    { format(string(M), "There is no environment by the name of: ~w", [T]),
      throw(error(no_environment(T), context(parse, M))) }.
matrix_env(Type) --> [cmd('\\begin')], [sym('{')], [word(Type)], [sym('}')], { is_matrix_type(Type) }.

is_matrix_type(bmatrix).
is_matrix_type(pmatrix).

matrix_end(Type) --> [cmd('\\end')], [sym('{')], [word(Type)], [sym('}')].

style_map('\\mathbf', mathbf).
style_map('\\mathrm', mathrm).
style_map('\\mathsf', mathsf).
style_map('\\mathtt', mathtt).
style_map('\\mathcal', mathcal).
style_map('\\mathbb', mathbb).
style_map('\\mathfrak', mathfrak).
style_map('\\mathit', mathit).
style_map('\\mathscr', mathscr).
style_map('\\mathds', mathds).
style_map('\\textit', textit).

format_prime_func_name(B, Count, Name) :-
    make_prime_string(Count, PrimeStr),
    (   B = symbol(S)
    ->  atom_concat(S, PrimeStr, Name)
    ;   B = styled_var(Style, S)
    ->  format(atom(Name), '\\~w{~w}~w', [Style, S, PrimeStr])
    ;   syntax_message("What is before a prime is a function's name, F^{\\prime}(x)")
    ).

make_prime_string(1, "'") :- !.
make_prime_string(N, Str) :-
    N > 1,
    N1 is N - 1,
    make_prime_string(N1, Rest),
    atom_concat('\'', Rest, Str).

read_text_content(Input, Codes, Rest) :-
    read_text_content(Input, 1, Codes, Rest).

language_command(Name) :-
    memberchk(Name, [
    'Alpha', 'Beta', 'Epsilon', 'Zeta', 'Eta', 'Iota', 'Kappa', 'Mu', 'Nu', 'Omicron', 'Rho', 'Tau', 'Chi',
    'Delta', 'Finv', 'Gamma', 'Lambda', 'Mapsto', 'Omega', 'Phi', 'Pi', 'Pr', 'Psi',
    'Rsh', 'Sigma', 'Theta', 'Upsilon', 'Xi', 'alpha', 'arccos',
    'arcsin', 'arctan', 'begin', 'beta', 'bigcap', 'bigcup',
    'bigodot', 'bigoplus', 'bigotimes', 'bigsqcap', 'biguplus', 'bigvee',
    'bigwedge', 'binom', 'blacktriangleleft', 'bmod', 'bold', 'bot',
    'boxdot', 'boxed', 'bullet', 'cap', 'cdot', 'chi', 'circ', 'colon', 'colonequals', 'cos', 'cosh',
    'cot', 'csc', 'cup', 'delta', 'det', 'dim', 'div', 'emptyset', 'end',
    'epsilon', 'eta', 'exp', 'forall', 'frac', 'gamma', 'ge', 'geq', 'gt',
    'hline', 'iiint', 'iint', 'in', 'infty', 'int', 'iota', 'kappa',
    'ker', 'l', 'lVert', 'lambda', 'land', 'langle', 'lbrace', 'lceil', 'le',
    'leadsto', 'left', 'leftharpoonup', 'leftrightarrow', 'leq', 'lfloor',
    'lg', 'lim', 'llbracket', 'llparenthesis', 'ln', 'lnot', 'log', 'looparrowleft',
    'lor', 'lt', 'mapsto', 'mathbb', 'mathbf', 'mathcal', 'mathds',
    'mathfrak', 'mathit', 'mathnormal', 'mathrm', 'mathscr', 'mathsf',
    'mathtt', 'max', 'merge', 'mid', 'min', 'mu', 'nabla', 'ne', 'neg',
    'neq', 'ni', 'notin', 'nrightarrow', 'nu', 'odot', 'oint', 'omega',
    'omicron', 'operatorname', 'oplus', 'otimes', 'overbrack', 'overparen', 'overset', 'phi', 'pi', 'prec', 'prime', 'prod', 'psi',
    'qquad', 'quad', 'rVert', 'rangle', 'rbrace', 'rceil', 'rfloor', 'rho',
    'right', 'rightarrow', 'rightarrowtriangle', 'rrbracket', 'rrparenthesis', 'sec',
    'setminus', 'sigma', 'sim', 'sin', 'sinh', 'small', 'sqcap', 'sqrt',
    'subset', 'subseteq', 'sum', 'supset', 'supseteq',
    'tan', 'tanh', 'tau', 'text', 'textcircled', 'textit', 'textrm', 'textsf', 'texttt',
    'theta', 'times', 'to', 'top', 'triangleright', 'underbrace',
    'underbrack', 'underparen', 'uplus', 'upsilon', 'varepsilon',
    'varnothing', 'varphi', 'varpi', 'vee', 'varrho', 'varsigma', 'vartheta', 'wedge',
    'xi', 'xrightarrow', 'zeta'
    ]).

role_name(Sym) :-
    memberchk(Sym, [
        'Int',
        'Word', 'String', 'Float', 'f64',
        'Hex', 'Alpha',
        'Graph', 'Bool', 'Distribution',
        'List',
        'Tab', 'Whitespace', 'Newline', 'Space',
        'IdentBoundary', 'StartOfLine', 'EndOfLine',
        'System',
        'Originator',
        'Lower', 'Upper', 'Punct',
        'Alone',
        'CharCount',
        'Unshared'
    ]).

check_role_name(S) :-
    role_name(S), !.
check_role_name(S) :-
    format(string(Msg), "There is no role by the name of: \\textsf{~w}", [S]),
    throw(error(no_role(S), context(parse, Msg))).

read_string_content([1|Rs], Codes, Rest) :- !,
    unseal_piece(Rs, Codes, [0'}|Rest]).
read_string_content([0'}|Rs], [], Rs) :- !.
read_string_content([0'{|_], _, _) :- !, string_brace_error.
read_string_content([C|Rs], [C|Cs], Rest) :- !, read_string_content(Rs, Cs, Rest).
read_string_content([], _, _) :-
    throw(error(string_unclosed, context(text,
        "A string (\\text{...}) is never closed: its closing brace is missing."))).

string_brace_error :-
    throw(error(string_brace, context(text,
        "A brace cannot be written inside \\text{..}: in a template, \\textrm{..}, it is $\\mathnormal{\\lbrace}$ or $\\mathnormal{\\rbrace}$."))).

read_template_content(Input, Codes, Rest) :-
    tmpl_chars(Input, text, Codes, Rest).

tmpl_chars([], _, _, _) :- !,
    throw(error(template_unclosed, context(textrm,
        "A template (\\textrm{...}) is never closed: its closing brace or a closing $ is missing."))).
tmpl_chars([1|Rs], text, Codes, Rest) :- !,
    unseal_piece(Rs, Text, After),
    append(Text, Cs, Codes),
    tmpl_chars(After, text, Cs, Rest).
tmpl_chars([0'}|Rs], text, [], Rs) :- !.
tmpl_chars([0'{|_], text, _, _) :- !, template_brace_error.
tmpl_chars([0'$|Rs], text, [0'$|Cs], Rest) :- !,
    tmpl_chars(Rs, math(0), Cs, Rest).
tmpl_chars([0'\\, 0'$|Rs], math(D), [0'\\, 0'$|Cs], Rest) :- !,
    tmpl_chars(Rs, math(D), Cs, Rest).
tmpl_chars([0'$|Rs], math(0), [0'$|Cs], Rest) :- !,
    tmpl_chars(Rs, text, Cs, Rest).
tmpl_chars([0'{|Rs], math(D), [0'{|Cs], Rest) :- !,
    D1 is D + 1, tmpl_chars(Rs, math(D1), Cs, Rest).
tmpl_chars([0'}|Rs], math(D), [0'}|Cs], Rest) :- D > 0, !,
    D1 is D - 1, tmpl_chars(Rs, math(D1), Cs, Rest).
tmpl_chars([0'}|_], math(0), _, _) :- !,
    throw(error(template_math_unclosed, context(textrm,
        "A template (\\textrm{...}) ends while a $...$ inside it is still open."))).
tmpl_chars([C|Rs], M, [C|Cs], Rest) :- tmpl_chars(Rs, M, Cs, Rest).

template_brace_error :-
    throw(error(template_brace, context(textrm,
        "A brace in a template, \\textrm{..}, is written $\\mathnormal{\\lbrace}$ or $\\mathnormal{\\rbrace}$."))).

seal_codes(Codes, Sealed) :-
    phrase(seal_hex(Codes), Hex),
    append([1|Hex], [1], Sealed).

seal_hex([]) --> [].
seal_hex([C|Cs]) --> seal_digits(6, C), seal_hex(Cs).

seal_digits(0, _) --> !, [].
seal_digits(N, C) -->
    { N1 is N - 1, D is (C >> (4 * N1)) /\ 15,
      ( D < 10 -> H is 0'0 + D ; H is 0'a + D - 10 ) },
    [H], seal_digits(N1, C).

unseal_piece([1|Rest], [], Rest) :- !.
unseal_piece([A, B, C, D, E, F|Cs], [Code|Codes], Rest) :-
    foldl(seal_hex_value, [A, B, C, D, E, F], 0, Code),
    unseal_piece(Cs, Codes, Rest).

seal_hex_value(H, V0, V) :-
    ( H >= 0'a -> D is H - 0'a + 10 ; D is H - 0'0 ),
    V is V0 * 16 + D.

empty_group_error :-
    syntax_message("An empty group {} holds no value").

unseal_term(T0, T) :- string(T0), !,
    string_codes(T0, C0), unseal_all(C0, C), string_codes(T, C).
unseal_term(T0, T) :- atom(T0), !,
    atom_codes(T0, C0), unseal_all(C0, C), atom_codes(T, C).
unseal_term(T0, T) :- compound(T0), !,
    T0 =.. [F|As0], maplist(unseal_term, As0, As), T =.. [F|As].
unseal_term(T, T).

unseal_all([], []).
unseal_all([1|Cs], Out) :- unseal_piece(Cs, Text, Rest), !,
    append(Text, More, Out), unseal_all(Rest, More).
unseal_all([C|Cs], [C|Out]) :- unseal_all(Cs, Out).

normal_char(`\\lbrace`, 0'{).
normal_char(`\\rbrace`, 0'}).
normal_char(`\\backslash`, 0'\\).
normal_char(`\\$`, 0'$).

normal_codes(Cs, [C]) :- normal_char(Cs, C), !.
normal_codes(Cs, Codes) :- phrase(code_points(Codes), Cs).

code_points([C|Cs]) -->
    code_point(C), blanks,
    (   "\\shortmid" -> blanks, code_points(Cs)
    ;   { Cs = [] }
    ).

code_point(C) -->
    "U+", hex_digits(Ds),
    { length(Ds, N), N >= 4, N =< 6,
      ( N > 4 -> Ds = [D0|_], D0 \== 0'0 ; true ),
      atom_codes(A, [0'0, 0'x|Ds]), atom_number(A, C),
      C >= 0x80, C =< 0x10FFFF, \+ ( C >= 0xD800, C =< 0xDFFF ) }.

hex_digits([D|Ds]) --> [D], { code_type(D, digit) ; between(0'A, 0'F, D) }, !, hex_digits(Ds).
hex_digits([]) --> [].

mathnormal_error(Cs) :-
    atom_codes(I, Cs),
    format(string(Msg), "\\mathnormal{~w} is not a character: in a template, \\textrm{..}, \\mathnormal holds \\lbrace, \\rbrace, \\backslash or \\$, or characters by their codes, U+ and four to six capital hex digits with no 0 first past four (U+00E9, U+1F600), from U+0080 to U+10FFFF but not U+D800 to U+DFFF, several joined by \\shortmid", [I]),
    syntax_message(Msg).

mathnormal_outside(Cs) :-
    atom_codes(I, Cs),
    format(string(Msg), "\\mathnormal{~w} is written only in a template, \\textrm{..}, by itself between $ and $, as $\\mathnormal{~w}$. A text with that character in it is made from a template, \\operatorname{translate}(\\emptyset, \\textrm{$\\mathnormal{~w}$})", [I, I, I]),
    syntax_message(Msg).

read_text_content([0'}|Rs], 1, [], Rs) :- !.
read_text_content([0'{|Rs], Depth, [0'{|Cs], Rest) :-
    !, NewDepth is Depth + 1,
    read_text_content(Rs, NewDepth, Cs, Rest).
read_text_content([0'}|Rs], Depth, [0'}|Cs], Rest) :-
    Depth > 1, !, NewDepth is Depth - 1,
    read_text_content(Rs, NewDepth, Cs, Rest).
read_text_content([C|Rs], Depth, [C|Cs], Rest) :-
    read_text_content(Rs, Depth, Cs, Rest).

parse_rich_text(Content, Elements) :-
    atom_codes(Content, Codes),
    phrase(rich_items(Elements0), Codes),
    merge_rich_strings(Elements0, Elements).

merge_rich_strings([], []).
merge_rich_strings([string(A), string(B)|Rest], Out) :- !,
    atomic_list_concat([A, B], AB),
    merge_rich_strings([string(AB)|Rest], Out).
merge_rich_strings([E|Rest], [E|Out]) :- merge_rich_strings(Rest, Out).

rich_items(_) -->
    ( "$\\backslash$" -> { Ch = '\\', W = '$\\backslash$', N = '$\\mathnormal{\\backslash}$' }
    ; "$\\$$" -> { Ch = '$', W = '$\\$$', N = '$\\mathnormal{\\$}$' } ), !,
    { format(string(Msg), "In a template a literal ~w is written ~w, not ~w, as { and } are $\\mathnormal{\\lbrace}$ and $\\mathnormal{\\rbrace}$", [Ch, N, W]),
      syntax_message(Msg) }.

rich_items([string(S)|Rest]) -->
    "$", blanks, "\\mathnormal{", normal_inner(Cs), "}", blanks, "$", !,
    { normal_codes(Cs, Codes), atom_codes(S, Codes) },
    rich_items(Rest).

rich_items([Node|Rest]) -->
    "$", !,
    read_math_content(ContentCodes),
    "$", !,
    { 
        (   append(_, Back, ContentCodes), append(`\\mathnormal`, _, Back)
        ->  syntax_message("In a template \\mathnormal{..} is by itself between $ and $, as $\\mathnormal{\\lbrace}$")
        ;   true ),
        atom_codes(Content, ContentCodes),
        parse_math_string(Content, Program),
        Program = program([Node]),
        (   Node = string(T)
        ->  format(string(M), "\\textsf{~w} is not a piece of a template: a template is made of text and tokens. Describe a token, NAME \\in \\textsf{~w}, and write $NAME$", [T, T]),
            syntax_message(M)
        ;   true )
    },
    rich_items(Rest).

rich_items([string(S)|Rest]) -->
    rich_string_chars(Codes),
    { Codes \= [], atom_codes(S, Codes) },
    rich_items(Rest).

rich_items([]) --> [].

rich_string_chars([C|Cs]) --> [C], { C \= 0'$ }, !, rich_string_chars(Cs).
rich_string_chars([]) --> [].

normal_inner([0'\\, C|Cs]) --> "\\", [C], !, normal_inner(Cs).
normal_inner([C|Cs]) --> [C], { C \== 0'}, C \== 0'$ }, !, normal_inner(Cs).
normal_inner([]) --> [].

read_math_content([0'\\, 0'$|Cs]) --> "\\$", !, read_math_content(Cs).
read_math_content([C|Cs]) --> [C], { C \= 0'$ }, !, read_math_content(Cs).
read_math_content([]) --> [].
