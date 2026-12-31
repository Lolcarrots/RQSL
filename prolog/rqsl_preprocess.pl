:- encoding(utf8).

:- module(rqsl_preprocess, [
    preprocess_string/2,
    preprocess_with_context/3,
    open_groups/2
]).

:- use_module(library(lists)).

:- discontiguous add_mult_codes/2.

% initial rewrites for things like implicit multiplication
preprocess(Input, Output) :-
    open_groups(Input, S),
    wrap_matrix_after_det(S, S8),
    normalize_set_builder(S8, S9),
    brace_to_paren_after_funcs(S9, S10),
    split_multi_index_wrappers(S10, S13),
    add_implicit_multiplication(S13, Output).

preprocess_string(Input, Output) :-
    preprocess(Input, Output).

preprocess_with_context(Input, FuncNames, Output) :-
    open_groups(Input, S),
    protect_func_calls(S, FuncNames, Protected0),
    protect_sub_calls(Protected0, Protected),
    preprocess(Protected, Preprocessed),
    unprotect_func_calls(Preprocessed, Output).

open_groups(Input, Output) :-
    text_to_string(Input, S),
    string_codes(S, Codes),
    open_codes(Codes, Opened),
    string_codes(Output, Opened).

open_codes([], []) :- !.
open_codes([0'\\, C|Cs], Out) :- code_type(C, alpha), !,
    read_alpha_seq([C|Cs], NameCs, After),
    atom_codes(Name, NameCs),
    append([0'\\|NameCs], Rest, Out),
    (   argument_groups(Name, N, Way) -> true ; N = 0, Way = opened ),
    (   Name == sqrt, skip_whitespace(After, [0'[|InOrder]), bracket_body(InOrder, 1, Order, After1)
    ->  open_codes(Order, OrderOut),
        append([0'[|OrderOut], [0']|Rest1], Rest)
    ;   After1 = After, Rest1 = Rest
    ),
    open_arguments(N, Way, After1, Rest1).
open_codes([0'\\, C|Cs], [0'\\, C|Out]) :- !, open_codes(Cs, Out).
open_codes([C|Cs], [C|Out]) :- memberchk(C, [0'^, 0'_]), !, open_arguments(1, opened, Cs, Out).
open_codes([0'{|Cs], Out) :- brace_body(Cs, 1, Inside0, After), !,
    open_codes(Inside0, Inside),
    (   ( skip_whitespace(Inside, []) ; bare_comma(Inside, 0) )
    ->  append([0'{|Inside], [0'}|Rest], Out)
    ;   append([0' |Inside], [0' |Rest], Out)
    ),
    open_codes(After, Rest).
open_codes([C|Cs], [C|Out]) :- open_codes(Cs, Out).

open_arguments(N, Way, Cs, Out) :-
    N > 0, skip_whitespace(Cs, [0'{|Rest]), brace_body(Rest, 1, Inside0, After), !,
    (   Way == opened -> open_codes(Inside0, Inside)
    ;   Way == parts -> open_parts(Inside0, Inside)
    ;   Inside = Inside0
    ),
    append(Space, [0'{|Rest], Cs),
    append(Space, [0'{|Inside], Head),
    append(Head, [0'}|Out1], Out),
    N1 is N - 1,
    open_arguments(N1, Way, After, Out1).
open_arguments(_, _, Cs, Out) :- open_codes(Cs, Out).

open_parts(Cs, Out) :-
    skip_whitespace(Cs, [0'{|Rest]), brace_body(Rest, 1, Inside0, After), !,
    open_codes(Inside0, Inside),
    append([0'{|Inside], [0'}|Out1], Out),
    open_parts(After, Out1).
open_parts(Cs, Out) :-
    append(Before, [0'{|Rest], Cs), ends_with_colon(Before), !,
    open_codes(Before, BeforeOut),
    open_parts([0'{|Rest], Out1),
    append(BeforeOut, Out1, Out).
open_parts(Cs, Out) :- open_codes(Cs, Out).

ends_with_colon(Cs) :-
    reverse(Cs, Rev0), skip_whitespace(Rev0, Rev),
    ( Rev = [0':|_] ; append(`noloc\\`, _, Rev) ), !.

bracket_body([0']|Cs], 1, [], Cs) :- !.
bracket_body([C|Cs], D, [C|Body], After) :-
    ( C == 0'[ -> D1 is D + 1 ; C == 0'] -> D1 is D - 1 ; D1 = D ),
    bracket_body(Cs, D1, Body, After).

argument_groups(Name, 1, as_written) :-
    memberchk(Name, [text, textrm, textsf, texttt, textit, textcircled, operatorname, begin, end, bold, boxed,
        mathbf, mathrm, mathsf, mathtt, mathcal, mathbb, mathfrak, mathit, mathscr, mathds, mathnormal]), !.
argument_groups(Name, 2, opened) :- memberchk(Name, [frac, binom, overset]), !.
argument_groups(overparen, 1, parts) :- !.
argument_groups(Name, 1, opened) :-
    memberchk(Name, [sqrt, xrightarrow, small, underparen, underbrack, overbrack, underbrace, iota]), !.
argument_groups(Name, 1, opened) :- atom_concat('\\', Name, Cmd), func_command(Cmd), !.

bare_comma([0',|_], 0) :- !.
bare_comma([0'\\, C|Cs], D) :- !,
    read_alpha_seq([C|Cs], NameCs, After),
    (   NameCs == [] -> bare_comma(Cs, D)
    ;   atom_codes(Name, NameCs),
        (   memberchk(Name, [lbrace, langle, llparenthesis, llbracket]) -> D1 is D + 1
        ;   memberchk(Name, [rbrace, rangle, rrparenthesis, rrbracket]) -> D1 is D - 1
        ;   D1 = D
        ),
        bare_comma(After, D1)
    ).
bare_comma([C|Cs], D) :-
    (   memberchk(C, [0'{, 0'(, 0'[]) -> D1 is D + 1
    ;   memberchk(C, [0'}, 0'), 0']]) -> D1 is D - 1
    ;   D1 = D
    ),
    bare_comma(Cs, D1).

protect_func_calls(Input, [], Input) :- !.
protect_func_calls(Input, [FuncName|Rest], Output) :-
    atom_string(FuncName, FuncStr),
    string_concat(FuncStr, "(", Pattern),
    string_concat(FuncStr, "\u0002(", Replacement),
    simple_replace(Input, Pattern, Replacement, Temp),
    protect_func_calls(Temp, Rest, Output).

protect_sub_calls(Input, Output) :-
    string_codes(Input, Codes),
    protect_sub_codes(Codes, Out),
    string_codes(Output, Out).

protect_sub_codes([], []).
protect_sub_codes(Codes, Out) :-
    sub_call_name(Name),
    string_codes(Name, NC),
    append(NC, [0'_, 0'{|Rest], Codes),
    brace_body(Rest, 1, Body, After), !,
    append(NC, [0'_, 0'{|Body], Head0),
    append(Head0, [0'}], Head),
    (   After = [0'(|_]
    ->  string_codes("\u0002", M), append(Head, M, Head1)
    ;   Head1 = Head
    ),
    protect_sub_codes(After, Out1),
    append(Head1, Out1, Out).
protect_sub_codes([C|Rest], [C|Out]) :- protect_sub_codes(Rest, Out).

sub_call_name("\\mathcal{G}").

brace_body([0'}|Rest], 1, [], Rest) :- !.
brace_body([0'}|Rest], D, [0'}|Body], After) :- !, D1 is D - 1, brace_body(Rest, D1, Body, After).
brace_body([0'{|Rest], D, [0'{|Body], After) :- !, D1 is D + 1, brace_body(Rest, D1, Body, After).
brace_body([C|Rest], D, [C|Body], After) :- brace_body(Rest, D, Body, After).

unprotect_func_calls(Input, Output) :-
    simple_replace(Input, "\u0002(", "(", Output).

add_implicit_multiplication(In, Out) :-
    string_codes(In, Codes0),
    own_parens(Codes0, Codes1, Opens, Closes),
    one_space(Codes1, Codes2),
    delim_products(Codes2, Codes),
    add_mult_codes(Codes, OutCodes0),
    put_own_parens(OutCodes0, OutCodes, Opens, Closes),
    string_codes(Out, OutCodes).

ends_operand(Rev0) :-
    skip_whitespace(Rev0, [C|Rest]),
    (   memberchk(C, [0'}, 0')]) -> true
    ;   code_type(C, digit) -> true
    ;   code_type(C, alpha),
        take_letters([C|Rest], Letters, Before),
        (   Before = [0'\\|_]
        ->  reverse(Letters, NameCs), atom_codes(Name, NameCs), name_cmd(Name)
        ;   true
        )
    ).

take_letters([C|Cs], [C|Ls], Rest) :- code_type(C, alpha), !, take_letters(Cs, Ls, Rest).
take_letters(Rest, [], Rest).

delim_products(Cs, Out) :- dp(Cs, [], Rev), reverse(Rev, Out).

dp([], Acc, Acc).
dp(Cs, Acc, R) :-
    text_open(Cs, Open, Rest), !,
    skip_until_brace(Rest, Inside, After),
    append(Open, Inside, Kept),
    reverse(Kept, RKept),
    append(RKept, Acc, Acc1),
    dp(After, Acc1, R).
dp(Cs, Acc, R) :-
    (   delim_open(Cs), ends_factor(Acc)
    ;   starts_factor(Cs), skip_whitespace(Acc, A0), ends_closer(A0)
    ), !,
    skip_whitespace(Acc, A1),
    Acc1 = [0' , 0xE002, 0't, 0'o, 0'd, 0'c, 0'\\, 0' |A1],
    dp_copy_one(Cs, Acc1, R).
dp([C|Cs], Acc, R) :- dp(Cs, [C|Acc], R).

dp_copy_one([C|Cs], Acc, R) :- dp(Cs, [C|Acc], R).

text_open(Cs, Open, Rest) :-
    member(Open, [`\\textrm{`, `\\textit{`, `\\texttt{`, `\\textsf{`, `\\text{`]),
    append(Open, Rest, Cs), !.

delim_open(Cs) :-
    (   append(`\\left|`, _, Cs)
    ;   append(`\\lfloor`, R, Cs), \+ alpha_first(R)
    ;   append(`\\lceil`, R, Cs), \+ alpha_first(R)
    ;   append(`\\lVert`, R, Cs), \+ alpha_first(R)
    ;   append(`\\langle`, R, Cs), \+ alpha_first(R)
    ), !.

alpha_first([C|_]) :- code_type(C, alpha).

ends_closer(Rev) :-
    (   Rev = [0'||Rest], append(`thgir\\`, _, Rest)
    ;   append(`roolfr\\`, _, Rev)
    ;   append(`liecr\\`, _, Rev)
    ;   append(`treVr\\`, _, Rev)
    ;   append(`elgnar\\`, _, Rev)
    ;   Rev = [0'!|_]
    ), !.

ends_factor(Rev0) :-
    skip_whitespace(Rev0, Rev),
    (   ends_closer(Rev) -> true
    ;   ends_begin(Rev) -> fail
    ;   ends_opener(Rev) -> fail
    ;   ends_operand(Rev)
    ).

ends_begin([0'}|Rev]) :-
    group_open(Rev, 0, Before),
    (   append(`nigeb\\`, _, Before) -> true
    ;   Before = [0'}|Rev2],
        group_open(Rev2, 0, Before2),
        append(`nigeb\\`, _, Before2)
    ).

ends_opener(Rev) :- append(`}fi{emanrotarepo\\`, _, Rev), !.
ends_opener([0'}|Rev]) :-
    member(Open, [`(`, `ecarbl\\`, `roolfl\\`, `liecl\\`]),
    append(Open, Before, Rev),
    append(`{dlob\\`, _, Before), !.

group_open([0'{|Before], 0, Before) :- !.
group_open([0'{|Rev], D, Before) :- !, D1 is D - 1, group_open(Rev, D1, Before).
group_open([0'}|Rev], D, Before) :- !, D1 is D + 1, group_open(Rev, D1, Before).
group_open([_|Rev], D, Before) :- group_open(Rev, D, Before).

starts_factor([C|_]) :- code_type(C, alpha), !.
starts_factor([C|_]) :- code_type(C, digit), !.
starts_factor([0'(|_]) :- !.
starts_factor(Cs) :- delim_open(Cs), !.
starts_factor([0'\\|Cs]) :-
    \+ append(`mathrm{d}`, _, Cs),
    read_alpha_seq(Cs, Name, _), Name \== [],
    atom_codes(Cmd, Name),
    \+ skip_mult_cmd(Cmd),
    \+ memberchk(Cmd, [right, rfloor, rceil, mid, colon, hline, end]).

one_space([], []).
one_space([0'\\, 0't, 0'e, 0'x, 0't, T1, T2, 0'{|Cs], [0'\\, 0't, 0'e, 0'x, 0't, T1, T2, 0'{|Out]) :-
    memberchk([T1, T2], [`it`, `tt`, `sf`]), !,
    skip_until_brace(Cs, Inside, After),
    append(Inside, Rest, Out),
    one_space(After, Rest).
one_space([C|Cs], [0' |Out]) :- code_type(C, space), !,
    skip_whitespace(Cs, Rest),
    one_space(Rest, Out).
one_space([C|Cs], [C|Out]) :- one_space(Cs, Out).

own_parens([], [], [], []).
own_parens([0xE000|Cs], [0'(|Ds], [true|Os], Cl) :- !, own_parens(Cs, Ds, Os, Cl).
own_parens([0'(|Cs], [0'(|Ds], [false|Os], Cl) :- !, own_parens(Cs, Ds, Os, Cl).
own_parens([0xE001|Cs], [0')|Ds], Os, [true|Cl]) :- !, own_parens(Cs, Ds, Os, Cl).
own_parens([0')|Cs], [0')|Ds], Os, [false|Cl]) :- !, own_parens(Cs, Ds, Os, Cl).
own_parens([C|Cs], [C|Ds], Os, Cl) :- own_parens(Cs, Ds, Os, Cl).

put_own_parens([], [], [], []) :- !.
put_own_parens([0'(|Cs], [D|Ds], [Own|Os], Cl) :- !,
    ( Own == true -> D = 0xE000 ; D = 0'( ), put_own_parens(Cs, Ds, Os, Cl).
put_own_parens([0')|Cs], [D|Ds], Os, [Own|Cl]) :- !,
    ( Own == true -> D = 0xE001 ; D = 0') ), put_own_parens(Cs, Ds, Os, Cl).
put_own_parens([C|Cs], [C|Ds], Os, Cl) :- C \== 0'(, C \== 0'), !, put_own_parens(Cs, Ds, Os, Cl).
put_own_parens(_, _, _, _) :-
    throw(error(internal(own_parens), context(preprocess,
        'a fault in rqsl, not in the program: the implicit products changed the parentheses'))).

add_mult_codes([], []).

add_mult_codes(Codes, Out) :-
    append(`^{\\mathsf{T}}`, Rest, Codes), !,
    add_mult_codes([0')|Rest], [0')|RestOut]),
    append(`^{\\mathsf{T}}`, RestOut, Out).

styled_var_continue(After, Skipped, Out) :-
    skip_whitespace(After, AfterWs),
    (
        AfterWs = [0'(|_]
    ->  append(Skipped, RestOut, Out),
        add_mult_codes(After, RestOut)
    ;
        AfterWs = [0'\\, 0'\\|_]
    ->  append(Skipped, RestOut, Out),
        add_mult_codes(After, RestOut)
    ;
        (   AfterWs = [0'\\|CmdRest],
            CmdRest \= [0'\\|_],
            read_alpha_seq(CmdRest, CmdCodes, _),
            CmdCodes \= [],
            atom_codes(Cmd, CmdCodes),
            skip_mult_cmd(Cmd)
        )
    ->
        append(Skipped, RestOut, Out),
        add_mult_codes(After, RestOut)
    ;
        AfterWs = [C|Rest],
        (code_type(C, alpha) ; code_type(C, digit) ; (C = 0'\\, Rest \= [0'\\|_]))
    ->  append(Skipped, [0' , 0'\\, 0'c, 0'd, 0'o, 0't, 0xE002, 0' |RestOut], Out),
        add_mult_codes(After, RestOut)
    ;
        append(Skipped, RestOut, Out),
        add_mult_codes(After, RestOut)
    ).

add_mult_codes([0'\\, 0't, 0'e, 0'x, 0't, 0'r, 0'm, 0'{|Rest], [0'\\, 0't, 0'e, 0'x, 0't, 0'r, 0'm, 0'{|Out]) :-
    !, 
    skip_until_brace(Rest, Skipped, After),
    append(Skipped, OutRest, Out),
    add_mult_codes(After, OutRest).

add_mult_codes([0'\\, 0't, 0'e, 0'x, 0't, 0's, 0'f, 0'{|Rest], [0'\\, 0't, 0'e, 0'x, 0't, 0's, 0'f, 0'{|Out]) :-
    !, 
    skip_until_brace(Rest, Skipped, After),
    append(Skipped, OutRest, Out),
    add_mult_codes(After, OutRest).

add_mult_codes([0'\\, 0't, 0'e, 0'x, 0't, 0't, 0't, 0'{|Rest], [0'\\, 0't, 0'e, 0'x, 0't, 0't, 0't, 0'{|Out]) :-
    !,
    skip_until_brace(Rest, Skipped, After),
    append(Skipped, OutRest, Out),
    add_mult_codes(After, OutRest).

add_mult_codes([0'\\, 0'm, 0'a, 0't, 0'h, 0's, 0'f, 0'{|Rest], [0'\\, 0'm, 0'a, 0't, 0'h, 0's, 0'f, 0'{|Out]) :-
    !, 
    skip_until_brace(Rest, Skipped, After),
    styled_var_continue(After, Skipped, Out).

add_mult_codes([0'\\, 0'm, 0'a, 0't, 0'h, 0'b, 0'f, 0'{|Rest], [0'\\, 0'm, 0'a, 0't, 0'h, 0'b, 0'f, 0'{|Out]) :-
    !, 
    skip_until_brace(Rest, Skipped, After),
    styled_var_continue(After, Skipped, Out).

add_mult_codes([0'\\, 0'b, 0'o, 0'l, 0'd, 0'{|Rest], [0'\\, 0'b, 0'o, 0'l, 0'd, 0'{|Out]) :-
    !, 
    skip_until_brace(Rest, Skipped, After),
    append(Skipped, OutRest, Out),
    add_mult_codes(After, OutRest).

add_mult_codes([0'\\, 0'm, 0'a, 0't, 0'h, 0'r, 0'm, 0'{, 0'd, 0'}|Rest], 
               [0'\\, 0'm, 0'a, 0't, 0'h, 0'r, 0'm, 0'{, 0'd, 0'}|Out]) :-
    !,
    add_mult_codes(Rest, Out).

add_mult_codes([0'\\, 0'm, 0'a, 0't, 0'h, 0'r, 0'm, 0'{|Rest], [0'\\, 0'm, 0'a, 0't, 0'h, 0'r, 0'm, 0'{|Out]) :-
    !, 
    skip_until_brace(Rest, Skipped, After),
    styled_var_continue(After, Skipped, Out).

add_mult_codes([0'\\, 0'm, 0'a, 0't, 0'h, 0'c, 0'a, 0'l, 0'{|Rest], [0'\\, 0'm, 0'a, 0't, 0'h, 0'c, 0'a, 0'l, 0'{|Out]) :-
    !, 
    skip_until_brace(Rest, Skipped, After),
    styled_var_continue(After, Skipped, Out).

add_mult_codes([0'\\, 0'm, 0'a, 0't, 0'h, 0'b, 0'b, 0'{|Rest], [0'\\, 0'm, 0'a, 0't, 0'h, 0'b, 0'b, 0'{|Out]) :-
    !, 
    skip_until_brace(Rest, Skipped, After),
    styled_var_continue(After, Skipped, Out).

add_mult_codes([0'\\, 0'm, 0'a, 0't, 0'h, 0't, 0't, 0'{|Rest], [0'\\, 0'm, 0'a, 0't, 0'h, 0't, 0't, 0'{|Out]) :-
    !, 
    skip_until_brace(Rest, Skipped, After),
    styled_var_continue(After, Skipped, Out).

add_mult_codes([0'\\, 0'm, 0'a, 0't, 0'h, 0'f, 0'r, 0'a, 0'k, 0'{|Rest], [0'\\, 0'm, 0'a, 0't, 0'h, 0'f, 0'r, 0'a, 0'k, 0'{|Out]) :-
    !, 
    skip_until_brace(Rest, Skipped, After),
    styled_var_continue(After, Skipped, Out).

add_mult_codes([0'\\, 0'm, 0'a, 0't, 0'h, 0'i, 0't, 0'{|Rest], [0'\\, 0'm, 0'a, 0't, 0'h, 0'i, 0't, 0'{|Out]) :-
    !, 
    skip_until_brace(Rest, Skipped, After),
    styled_var_continue(After, Skipped, Out).

add_mult_codes([0'\\, 0'm, 0'a, 0't, 0'h, 0's, 0'c, 0'r, 0'{|Rest], [0'\\, 0'm, 0'a, 0't, 0'h, 0's, 0'c, 0'r, 0'{|Out]) :-
    !, 
    skip_until_brace(Rest, Skipped, After),
    styled_var_continue(After, Skipped, Out).

add_mult_codes([0'\\, 0'm, 0'a, 0't, 0'h, 0'd, 0's, 0'{|Rest], [0'\\, 0'm, 0'a, 0't, 0'h, 0'd, 0's, 0'{|Out]) :-
    !, 
    skip_until_brace(Rest, Skipped, After),
    styled_var_continue(After, Skipped, Out).

add_mult_codes([0'\\, 0't, 0'e, 0'x, 0't, 0'i, 0't, 0'{|Rest], [0'\\, 0't, 0'e, 0'x, 0't, 0'i, 0't, 0'{|Out]) :-
    !, 
    skip_until_brace(Rest, Skipped, After),
    styled_var_continue(After, Skipped, Out).

add_mult_codes([0'\\, 0's, 0'm, 0'a, 0'l, 0'l, 0'{|Rest],
               [0'\\, 0's, 0'm, 0'a, 0'l, 0'l, 0'{|Out]) :-
    !,
    skip_until_brace(Rest, Skipped, After),
    styled_var_continue(After, Skipped, Out).

add_mult_codes([0'\\, 0'u, 0'n, 0'd, 0'e, 0'r, 0'p, 0'a, 0'r, 0'e, 0'n, 0'{|Rest],
               [0'\\, 0'u, 0'n, 0'd, 0'e, 0'r, 0'p, 0'a, 0'r, 0'e, 0'n, 0'{|Out]) :-
    !,
    skip_until_brace(Rest, Skipped, After),
    styled_var_continue(After, Skipped, Out).

add_mult_codes([0'\\, 0'o, 0'v, 0'e, 0'r, 0'p, 0'a, 0'r, 0'e, 0'n, 0'{|Rest],
               [0'\\, 0'o, 0'v, 0'e, 0'r, 0'p, 0'a, 0'r, 0'e, 0'n, 0'{|Out]) :-
    !,
    skip_until_brace(Rest, Skipped, After),
    styled_var_continue(After, Skipped, Out).

add_mult_codes([0'\\, 0'u, 0'n, 0'd, 0'e, 0'r, 0'b, 0'r, 0'a, 0'c, 0'k, 0'{|Rest],
               [0'\\, 0'u, 0'n, 0'd, 0'e, 0'r, 0'b, 0'r, 0'a, 0'c, 0'k, 0'{|Out]) :-
    !,
    skip_until_brace(Rest, Skipped, After),
    styled_var_continue(After, Skipped, Out).

add_mult_codes([0'\\, 0'o, 0'v, 0'e, 0'r, 0'b, 0'r, 0'a, 0'c, 0'k, 0'{|Rest],
               [0'\\, 0'o, 0'v, 0'e, 0'r, 0'b, 0'r, 0'a, 0'c, 0'k, 0'{|Out]) :-
    !,
    skip_until_brace(Rest, Skipped, After),
    styled_var_continue(After, Skipped, Out).

add_mult_codes([0'\\, 0'u, 0'n, 0'd, 0'e, 0'r, 0'b, 0'r, 0'a, 0'c, 0'e, 0'{|Rest],
               [0'\\, 0'u, 0'n, 0'd, 0'e, 0'r, 0'b, 0'r, 0'a, 0'c, 0'e, 0'{|Out]) :-
    !,
    skip_until_brace(Rest, Skipped, After),
    styled_var_continue(After, Skipped, Out).

add_mult_codes([0'\\, 0't, 0'e, 0'x, 0't, 0'{|Rest], [0'\\, 0't, 0'e, 0'x, 0't, 0'{|Out]) :-
    !, 
    skip_until_brace(Rest, Skipped, After),
    append(Skipped, OutRest, Out),
    add_mult_codes(After, OutRest).

add_mult_codes([0'\\, 0'x, 0'r, 0'i, 0'g, 0'h, 0't, 0'a, 0'r, 0'r, 0'o, 0'w, 0'{|Rest], Out) :-
    !,
    skip_until_brace(Rest, ContentWithBrace, After),
    (   append(Content, [0'}], ContentWithBrace)
    ->  true
    ;   Content = ContentWithBrace
    ),
    add_mult_codes(Content, ProcessedContent),
    append([0'\\, 0'x, 0'r, 0'i, 0'g, 0'h, 0't, 0'a, 0'r, 0'r, 0'o, 0'w, 0'{], ProcessedContent, Part1),
    append(Part1, [0'}|RestOut], Out),
    add_mult_codes(After, RestOut).

add_mult_codes([0'\\, 0'o, 0'p, 0'e, 0'r, 0'a, 0't, 0'o, 0'r, 0'n, 0'a, 0'm, 0'e, 0'{|Rest], Out) :-
    !,
    skip_until_brace(Rest, Content, After),
    append([0'\\, 0'o, 0'p, 0'e, 0'r, 0'a, 0't, 0'o, 0'r, 0'n, 0'a, 0'm, 0'e, 0'{], Content, Part1),
    append(Part1, [0' |RestOut], Out),
    skip_whitespace(After, AfterWs),
    add_mult_codes(AfterWs, RestOut).

add_mult_codes([0'\\, 0'b, 0'e, 0'g, 0'i, 0'n, 0'{|Rest], [0'\\, 0'b, 0'e, 0'g, 0'i, 0'n, 0'{|Out]) :-
    !, skip_until_brace(Rest, Skipped, After),
    append(Skipped, OutRest, Out),
    add_mult_codes(After, OutRest).
add_mult_codes([0'\\, 0'e, 0'n, 0'd, 0'{|Rest], [0'\\, 0'e, 0'n, 0'd, 0'{|Out]) :-
    !, skip_until_brace(Rest, Skipped, After),
    append(Skipped, OutRest, Out),
    add_mult_codes(After, OutRest).

add_mult_codes([0'\\, 0'n, 0'a, 0'b, 0'l, 0'a, 0' , C|Rest], 
               [0'\\, 0'n, 0'a, 0'b, 0'l, 0'a, 0' |Out]) :-
    !,
    add_mult_codes([C|Rest], Out).

add_mult_codes([C1, 0' , 0'\\, 0'c, 0'd, 0'o, 0't|Rest], [C1, 0' , 0'\\, 0'c, 0'd, 0'o, 0't|Out]) :-
    !,
    add_mult_codes(Rest, Out).
add_mult_codes([C1, 0' , 0'\\, 0't, 0'i, 0'm, 0'e, 0's|Rest], [C1, 0' , 0'\\, 0't, 0'i, 0'm, 0'e, 0's|Out]) :-
    !,
    add_mult_codes(Rest, Out).

add_mult_codes([C1, 0' , 0'\\, 0'm, 0'a, 0't, 0'h, 0'r, 0'm, 0'{, 0'd, 0'}|Rest], 
               [C1, 0' , 0'\\, 0'm, 0'a, 0't, 0'h, 0'r, 0'm, 0'{, 0'd, 0'}|Out]) :-
    memberchk(C1, [0'}, 0'), 0']]),
    !,
    add_mult_codes(Rest, Out).

add_mult_codes([C1, 0'\\, 0'm, 0'a, 0't, 0'h, 0'r, 0'm, 0'{, 0'd, 0'}|Rest], 
               [C1, 0'\\, 0'm, 0'a, 0't, 0'h, 0'r, 0'm, 0'{, 0'd, 0'}|Out]) :-
    memberchk(C1, [0'}, 0'), 0']]),
    !,
    add_mult_codes(Rest, Out).

add_mult_codes([C1, 0' , C2|Rest], Out) :-
    ( code_type(C1, alpha) ; memberchk(C1, [0'}, 0'), 0']]) ),
    code_type(C2, digit),
    !,
    add_mult_codes([C2|Rest], RestOut),
    Out = [C1, 0' , 0'\\, 0'c, 0'd, 0'o, 0't, 0xE002, 0' |RestOut].

add_mult_codes([C1, 0' , C2|Rest], Out) :-
    memberchk(C1, [0'}, 0'), 0']]),
    code_type(C2, alpha),
    C2 \= 0'&,
    !,
    add_mult_codes([C2|Rest], RestOut),
    Out = [C1, 0' , 0'\\, 0'c, 0'd, 0'o, 0't, 0xE002, 0' |RestOut].

add_mult_codes([C1, 0' , 0'(|Rest], Out) :-
    memberchk(C1, [0'}, 0'), 0']]),
    !,
    add_mult_codes([0'(|Rest], RestOut),
    Out = [C1, 0' , 0'\\, 0'c, 0'd, 0'o, 0't, 0xE002, 0' |RestOut].

add_mult_codes([C1, 0' , 0'|, C2|Rest], Out) :-
    memberchk(C1, [0'}, 0'), 0']]),
    (code_type(C2, alpha) ; code_type(C2, digit) ; C2 = 0'( ; C2 = 0'\\),
    !,
    add_mult_codes([0'|, C2|Rest], RestOut),
    Out = [C1, 0' , 0'\\, 0'c, 0'd, 0'o, 0't, 0xE002, 0' |RestOut].

add_mult_codes([C1, 0' , 0'\\|Rest], Out) :-
    memberchk(C1, [0'}, 0'), 0']]),
    Rest \= [0'\\|_],
    \+ peek_is_skip_cmd([0'\\|Rest]),
    !,
    add_mult_codes([0'\\|Rest], RestOut),
    Out = [C1, 0' , 0'\\, 0'c, 0'd, 0'o, 0't, 0xE002, 0' |RestOut].

add_mult_codes([C1, 0' , C2|Rest], Out) :-
    code_type(C1, alpha),
    code_type(C2, alpha),
    C2 \= 0'&,
    !,
    add_mult_codes([C2|Rest], RestOut),
    Out = [C1, 0' , 0'\\, 0'c, 0'd, 0'o, 0't, 0xE002, 0' |RestOut].

add_mult_codes([C1, 0' , 0'\\|Rest], Out) :-
    code_type(C1, alpha),
    Rest \= [0'\\|_],
    \+ peek_is_skip_cmd([0'\\|Rest]),
    !,
    add_mult_codes([0'\\|Rest], RestOut),
    Out = [C1, 0' , 0'\\, 0'c, 0'd, 0'o, 0't, 0xE002, 0' |RestOut].

add_mult_codes([C1, 0'\\, C2|Rest], Out) :-
    code_type(C1, alpha),
    code_type(C2, alpha),
    \+ peek_is_mathrm_d([0'\\, C2|Rest]),
    \+ peek_is_skip_cmd([0'\\, C2|Rest]),
    !,
    add_mult_codes([0'\\, C2|Rest], RestOut),
    Out = [C1, 0' , 0'\\, 0'c, 0'd, 0'o, 0't, 0xE002, 0' |RestOut].

add_mult_codes([C1, 0' , C2|Rest], Out) :-
    code_type(C1, digit),
    (code_type(C2, alpha) ; C2 = 0'\\),
    (C2 = 0'\\ -> Rest \= [0'\\|_] ; true),
    \+ peek_is_skip_cmd([C2|Rest]),
    !,
    add_mult_codes([C2|Rest], RestOut),
    Out = [C1, 0' , 0'\\, 0'c, 0'd, 0'o, 0't, 0xE002, 0' |RestOut].

add_mult_codes([C1, C2|Rest], Out) :-
    code_type(C1, digit),
    code_type(C2, alpha),
    !,
    add_mult_codes([C2|Rest], RestOut),
    Out = [C1, 0' , 0'\\, 0'c, 0'd, 0'o, 0't, 0xE002, 0' |RestOut].

add_mult_codes([C1, 0'\\|Rest], Out) :-
    code_type(C1, digit),
    Rest \= [0'\\|_],
    \+ peek_is_mathrm_d([0'\\|Rest]),
    \+ peek_is_skip_cmd([0'\\|Rest]),
    !,
    add_mult_codes([0'\\|Rest], RestOut),
    Out = [C1, 0' , 0'\\, 0'c, 0'd, 0'o, 0't, 0xE002, 0' |RestOut].

add_mult_codes([C1, C2|Rest], Out) :-
    ( code_type(C1, alpha) ; memberchk(C1, [0'}, 0'), 0']]) ),
    code_type(C2, digit),
    !,
    add_mult_codes([C2|Rest], RestOut),
    Out = [C1, 0' , 0'\\, 0'c, 0'd, 0'o, 0't, 0xE002, 0' |RestOut].

add_mult_codes([C1, C2|Rest], Out) :-
    memberchk(C1, [0'}, 0')]),
    code_type(C2, alpha),
    !,
    add_mult_codes([C2|Rest], RestOut),
    Out = [C1, 0' , 0'\\, 0'c, 0'd, 0'o, 0't, 0xE002, 0' |RestOut].

add_mult_codes([0'^, 0'{|Rest], [0'^, 0'{|Out]) :-
    skip_until_brace(Rest, Inside, After0),
    skip_whitespace(After0, [0'(|AfterParen]),
    !,
    add_mult_codes(Inside, InsideOut),
    add_mult_codes(AfterParen, ProcessedAfter),
    append(InsideOut, [0'(|ProcessedAfter], Out).
add_mult_codes([0'_, 0'{|Rest], [0'_, 0'{|Out]) :-
    skip_until_brace(Rest, Inside, After0),
    skip_whitespace(After0, [0'(|AfterParen]),
    !,
    add_mult_codes(Inside, InsideOut),
    add_mult_codes(AfterParen, ProcessedAfter),
    append(InsideOut, [0'(|ProcessedAfter], Out).

add_mult_codes([C1, 0'\\, C2|Rest], Out) :-
    memberchk(C1, [0'}, 0')]),
    code_type(C2, alpha),
    \+ peek_is_mathrm_d([0'\\, C2|Rest]),
    \+ peek_is_skip_cmd([0'\\, C2|Rest]),
    !,
    add_mult_codes([0'\\, C2|Rest], RestOut),
    Out = [C1, 0' , 0'\\, 0'c, 0'd, 0'o, 0't, 0xE002, 0' |RestOut].

add_mult_codes([C1, 0'(|Rest], Out) :-
    memberchk(C1, [0'}, 0')]),
    !,
    add_mult_codes([0'(|Rest], RestOut),
    Out = [C1, 0' , 0'\\, 0'c, 0'd, 0'o, 0't, 0xE002, 0' |RestOut].

add_mult_codes([C1, 0'|, C2|Rest], Out) :-
    memberchk(C1, [0'}, 0')]),
    (code_type(C2, alpha) ; code_type(C2, digit) ; C2 = 0'( ; C2 = 0'\\),
    !,
    add_mult_codes([0'|, C2|Rest], RestOut),
    Out = [C1, 0' , 0'\\, 0'c, 0'd, 0'o, 0't, 0xE002, 0' |RestOut].

add_mult_codes([0'\\, C|Rest], Out) :-
    code_type(C, alpha),
    !,
    read_alpha_seq([C|Rest], CmdCodes, After),
    atom_codes(Cmd, CmdCodes),
    (   (   After = [C2|_], code_type(C2, digit)
        ;   After = [0' , C2|_], code_type(C2, digit)
        ),
        name_cmd(Cmd)
    ->
        append([0'\\|CmdCodes], [0' , 0'\\, 0'c, 0'd, 0'o, 0't, 0xE002, 0' |RestOut], Out),
        add_mult_codes(After, RestOut)
    ;   (   After = [0' , Next|AfterNext],
            \+ ( Next == 0'(, name_cmd(Cmd) )
        ;
            After = [0'\\, C2|_], code_type(C2, alpha),
            Cmd \== nabla,
            After = [Next|AfterNext]
        ),
        (code_type(Next, alpha) ; Next = 0'( ; Next = 0'| ; Next = 0'\\),
        \+ skip_mult_cmd(Cmd),
        (Next = 0'\\ -> 
            AfterNext \= [0'\\|_],
            \+ peek_is_skip_cmd([Next|AfterNext])
        ; true)
    ->
        ( After = [0' |_] -> Sep = [] ; Sep = [0' ] ),
        append([0'\\|CmdCodes], [0' , 0'\\, 0'c, 0'd, 0'o, 0't, 0xE002|Sep], Pre),
        append(Pre, RestOut, Out),
        add_mult_codes(After, RestOut)
    ;
        append([0'\\|CmdCodes], RestOut, Out),
        add_mult_codes(After, RestOut)
    ).

add_mult_codes([C1, C2|Rest], Out) :-
    code_type(C1, alpha),
    code_type(C2, alpha),
    !,
    add_mult_codes([C2|Rest], RestOut),
    Out = [C1, 0' , 0'\\, 0'c, 0'd, 0'o, 0't, 0xE002, 0' |RestOut].

add_mult_codes([C1, W|Rest0], Out) :-
    code_type(C1, digit), code_type(W, white),
    skip_whitespace(Rest0, [0'(|Rest]),
    !,
    add_mult_codes([0'(|Rest], RestOut),
    Out = [C1, 0' , 0'\\, 0'c, 0'd, 0'o, 0't, 0xE002, 0' |RestOut].

add_mult_codes([C1, 0'(|Rest], Out) :-
    code_type(C1, digit),
    !,
    add_mult_codes([0'(|Rest], RestOut),
    Out = [C1, 0' , 0'\\, 0'c, 0'd, 0'o, 0't, 0xE002, 0' |RestOut].

add_mult_codes([C|Cs], [C|Out]) :-
    add_mult_codes(Cs, Out).

skip_until_brace(In, Skipped, Rest) :-
    skip_until_brace(In, 1, Skipped, Rest).

skip_until_brace([0'}|Rest], 1, [0'}], Rest) :- !.
skip_until_brace([0'{|Cs], Depth, [0'{|Skipped], Rest) :-
    !, NewDepth is Depth + 1, skip_until_brace(Cs, NewDepth, Skipped, Rest).
skip_until_brace([0'}|Cs], Depth, [0'}|Skipped], Rest) :-
    Depth > 1, !, NewDepth is Depth - 1, skip_until_brace(Cs, NewDepth, Skipped, Rest).
skip_until_brace([C|Cs], Depth, [C|Skipped], Rest) :-
    skip_until_brace(Cs, Depth, Skipped, Rest).
skip_until_brace([], _, [], []).

peek_is_skip_cmd([0'\\|Rest]) :-
    read_alpha_seq(Rest, CmdCodes, _),
    atom_codes(Cmd, CmdCodes),
    skip_mult_cmd(Cmd).

peek_is_mathrm_d([0'\\, 0'm, 0'a, 0't, 0'h, 0'r, 0'm, 0'{, 0'd, 0'}|_]).

read_alpha_seq([C|Cs], [C|More], Rest) :-
    code_type(C, alpha), !,
    read_alpha_seq(Cs, More, Rest).
read_alpha_seq(Rest, [], Rest).

name_cmd(C) :- memberchk(C, [alpha, beta, gamma, delta, epsilon, varepsilon, zeta, eta, theta,
    vartheta, iota, kappa, lambda, mu, nu, xi, omicron, pi, varpi, rho, varrho, sigma, varsigma,
    tau, upsilon, phi, varphi, chi, psi, omega, 'Gamma', 'Delta', 'Theta', 'Lambda', 'Xi', 'Pi',
    'Sigma', 'Upsilon', 'Phi', 'Psi', 'Omega',
    'Alpha', 'Beta', 'Epsilon', 'Zeta', 'Eta', 'Iota', 'Kappa', 'Mu', 'Nu', 'Omicron', 'Rho', 'Tau', 'Chi', infty, emptyset, varnothing]).

skip_mult_cmd(cdot).
skip_mult_cmd(times).
skip_mult_cmd(bold).
skip_mult_cmd(int).
skip_mult_cmd(iint).
skip_mult_cmd(iiint).
skip_mult_cmd(oint).
skip_mult_cmd(begin).
skip_mult_cmd('end').
skip_mult_cmd(left).
skip_mult_cmd(right).
skip_mult_cmd(lVert).
skip_mult_cmd(rVert).
skip_mult_cmd(sim).
skip_mult_cmd(neq).
skip_mult_cmd(leq).
skip_mult_cmd(geq).
skip_mult_cmd(le).
skip_mult_cmd(ge).
skip_mult_cmd(ne).
skip_mult_cmd(lt).
skip_mult_cmd(gt).
skip_mult_cmd(subset).
skip_mult_cmd(in).
skip_mult_cmd(notin).
skip_mult_cmd(to).
skip_mult_cmd(rightarrow).
skip_mult_cmd(nrightarrow).
skip_mult_cmd(leftrightarrow).
skip_mult_cmd(leadsto).
skip_mult_cmd(looparrowleft).
skip_mult_cmd(xrightarrow).
skip_mult_cmd(mapsto).
skip_mult_cmd(det).
skip_mult_cmd('Pr').
skip_mult_cmd(small).
skip_mult_cmd(underparen).
skip_mult_cmd(overparen).
skip_mult_cmd(underbrack).
skip_mult_cmd(overbrack).
skip_mult_cmd(underbrace).
skip_mult_cmd(boxed).
skip_mult_cmd(operatorname).
skip_mult_cmd(prime).
skip_mult_cmd(land).
skip_mult_cmd(lor).
skip_mult_cmd(wedge).
skip_mult_cmd(vee).
skip_mult_cmd(lnot).
skip_mult_cmd(neg).
skip_mult_cmd(otimes).
skip_mult_cmd(odot).
skip_mult_cmd(boxdot).
skip_mult_cmd(oplus).
skip_mult_cmd(merge).
skip_mult_cmd(rightarrowtriangle).
skip_mult_cmd(forall).
skip_mult_cmd(setminus).
skip_mult_cmd(cup).
skip_mult_cmd(cap).
skip_mult_cmd(uplus).
skip_mult_cmd(sqcap).
skip_mult_cmd(bigwedge).
skip_mult_cmd(bigvee).
skip_mult_cmd(bigoplus).
skip_mult_cmd(bigcup).
skip_mult_cmd(bigcap).
skip_mult_cmd(bigsqcap).
skip_mult_cmd(biguplus).
skip_mult_cmd(bigodot).
skip_mult_cmd(bigotimes).
skip_mult_cmd(lfloor).
skip_mult_cmd(lceil).
skip_mult_cmd(lbrace).
skip_mult_cmd(rbrace).
skip_mult_cmd(rfloor).
skip_mult_cmd(rceil).
skip_mult_cmd(langle).
skip_mult_cmd(rangle).
skip_mult_cmd(llbracket).
skip_mult_cmd(circ).
skip_mult_cmd(rrbracket).
skip_mult_cmd(mid).
skip_mult_cmd(bmod).
skip_mult_cmd(div).
skip_mult_cmd(colon).
skip_mult_cmd(prec).
skip_mult_cmd('Mapsto').
skip_mult_cmd('Rsh').
skip_mult_cmd(leftharpoonup).
skip_mult_cmd(llparenthesis).
skip_mult_cmd(rrparenthesis).
skip_mult_cmd(blacktriangleleft).
skip_mult_cmd(ni).
skip_mult_cmd(triangleright).
skip_mult_cmd(subseteq).
skip_mult_cmd(supseteq).
skip_mult_cmd(supset).
skip_mult_cmd(colonequals).
skip_mult_cmd('Finv').

simple_replace(In, Old, New, Out) :-
    (   sub_string(In, Before, _, After, Old)
    ->  sub_string(In, 0, Before, _, Prefix),
        sub_string(In, _, After, 0, Suffix),
        string_concat(Prefix, New, Temp),
        string_concat(Temp, Suffix, Out1),
        simple_replace(Out1, Old, New, Out)
    ;   Out = In
    ).

normalize_set_builder(In, Out) :-
    string_codes(In, Codes),
    normalize_set_builder_codes(Codes, OutCodes),
    string_codes(Out, OutCodes).

normalize_set_builder_codes([], []).
normalize_set_builder_codes(Codes, Out) :-
    append(`\\bold{\\lbrace}`, Rest, Codes), !,
    normalize_set_builder_codes(Rest, RestOut),
    append(`\\bold{\\lbrace}`, RestOut, Out).
normalize_set_builder_codes(Codes, Out) :-
    append(`\\lbrace`, Rest1, Codes),
    find_mid_in_set(Rest1, BeforeMid0, AfterMidRaw),
    find_rbrace_in_set(AfterMidRaw, SetContent0, AfterRbrace),
    !,
    normalize_set_builder_codes(BeforeMid0, BeforeMid),
    normalize_set_builder_codes(SetContent0, SetContent),
    append(`\\lbrace `, [0xE000|BeforeMid], T1),
    append(T1, [0xE001|` \\mid `], T1b),
    append(T1b, [0xE000], T2),
    append(T2, SetContent, T3),
    append(T3, [0xE001|` \\rbrace`], T4),
    normalize_set_builder_codes(AfterRbrace, RestOut),
    append(T4, RestOut, Out).
normalize_set_builder_codes([C|Cs], [C|Out]) :-
    normalize_set_builder_codes(Cs, Out).

accumulate_codes([], Acc, Acc).
accumulate_codes([C|Cs], Acc, Out) :-
    accumulate_codes(Cs, [C|Acc], Out).

find_mid_in_set(Codes, Before, After) :-
    find_mid_in_set(Codes, 0, [], Before, After).

find_mid_in_set(Codes, 0, Acc, Before, After) :-
    append(`\\mid`, Rest, Codes),
    !,
    reverse(Acc, Before),
    After = Rest.
find_mid_in_set(Codes, 0, _, _, _) :-
    append(`\\rbrace`, _, Codes), !, fail.
find_mid_in_set(Codes, Depth, Acc, Before, After) :-
    append(`\\lbrace`, Rest, Codes),
    !,
    D1 is Depth + 1,
    accumulate_codes(`\\lbrace`, Acc, NewAcc),
    find_mid_in_set(Rest, D1, NewAcc, Before, After).
find_mid_in_set(Codes, Depth, Acc, Before, After) :-
    Depth > 0,
    append(`\\rbrace`, Rest, Codes),
    !,
    D1 is Depth - 1,
    accumulate_codes(`\\rbrace`, Acc, NewAcc),
    find_mid_in_set(Rest, D1, NewAcc, Before, After).
find_mid_in_set([C|Cs], Depth, Acc, Before, After) :-
    find_mid_in_set(Cs, Depth, [C|Acc], Before, After).

find_rbrace_in_set(Codes, Content, After) :-
    find_rbrace_in_set(Codes, 0, [], Content, After).

find_rbrace_in_set(Codes, 0, Acc, Content, After) :-
    append(`\\rbrace`, Rest, Codes),
    !,
    reverse(Acc, Content),
    After = Rest.
find_rbrace_in_set(Codes, Depth, Acc, Content, After) :-
    append(`\\lbrace`, Rest, Codes),
    !,
    D1 is Depth + 1,
    accumulate_codes(`\\lbrace`, Acc, NewAcc),
    find_rbrace_in_set(Rest, D1, NewAcc, Content, After).
find_rbrace_in_set(Codes, Depth, Acc, Content, After) :-
    Depth > 0,
    append(`\\rbrace`, Rest, Codes),
    !,
    D1 is Depth - 1,
    accumulate_codes(`\\rbrace`, Acc, NewAcc),
    find_rbrace_in_set(Rest, D1, NewAcc, Content, After).
find_rbrace_in_set([C|Cs], Depth, Acc, Content, After) :-
    find_rbrace_in_set(Cs, Depth, [C|Acc], Content, After).

wrap_matrix_after_det(In, Out) :-
    string_codes(In, Codes),
    wrap_det_matrix_codes(Codes, OutCodes),
    string_codes(Out, OutCodes).

wrap_det_matrix_codes([], []).
wrap_det_matrix_codes(Codes, Out) :-
    Codes = [0'\\, 0'd, 0'e, 0't | Rest],
    !,
    skip_whitespace(Rest, AfterWs),
    (
        starts_with_begin_matrix(AfterWs, EnvName, AfterBegin),
        find_matching_end_matrix(AfterBegin, EnvName, MatrixContent0, AfterEnd)
    ->  wrap_det_matrix_codes(MatrixContent0, MatrixContent),
        append([0'\\, 0'd, 0'e, 0't, 0'(], BeginPart, Part1),
        atom_codes(EnvName, EnvCodes),
        append([0'\\, 0'b, 0'e, 0'g, 0'i, 0'n, 0'{], EnvCodes, BeginPartPre),
        append(BeginPartPre, [0'}], BeginPart),
        append(Part1, MatrixContent, Part2),
        append([0'\\, 0'e, 0'n, 0'd, 0'{], EnvCodes, EndPartPre),
        append(EndPartPre, [0'}, 0')], EndPart),
        append(Part2, EndPart, Part3),
        wrap_det_matrix_codes(AfterEnd, RestOut),
        append(Part3, RestOut, Out)
    ;
        Out = [0'\\, 0'd, 0'e, 0't | RestOut],
        wrap_det_matrix_codes(Rest, RestOut)
    ).
wrap_det_matrix_codes([C|Cs], [C|Out]) :-
    wrap_det_matrix_codes(Cs, Out).

skip_whitespace([C|Cs], Out) :-
    code_type(C, space),
    !,
    skip_whitespace(Cs, Out).
skip_whitespace(Cs, Cs).

starts_with_begin_matrix(Codes, EnvName, Rest) :-
    append([0'\\, 0'b, 0'e, 0'g, 0'i, 0'n, 0'{], AfterBegin, Codes),
    (   append([0'p, 0'm, 0'a, 0't, 0'r, 0'i, 0'x, 0'}], Rest, AfterBegin)
    ->  EnvName = pmatrix
    ;   append([0'b, 0'm, 0'a, 0't, 0'r, 0'i, 0'x, 0'}], Rest, AfterBegin)
    ->  EnvName = bmatrix
    ;   append([0'm, 0'a, 0't, 0'r, 0'i, 0'x, 0'}], Rest, AfterBegin)
    ->  EnvName = matrix
    ).

find_matching_end_matrix(Codes, EnvName, Content, Rest) :-
    atom_codes(EnvName, EnvCodes),
    append([0'\\, 0'e, 0'n, 0'd, 0'{], EnvCodes, EndPatternPre),
    append(EndPatternPre, [0'}], EndPattern),
    find_end_with_nesting(Codes, EnvName, EndPattern, 1, Content, Rest).

find_end_with_nesting(Codes, EnvName, EndPattern, Depth, Content, Rest) :-
    Depth > 0,
    atom_codes(EnvName, EnvCodes),
    append([0'\\, 0'b, 0'e, 0'g, 0'i, 0'n, 0'{], EnvCodes, BeginPatternPre),
    append(BeginPatternPre, [0'}], BeginPattern),
    (   append(EndPattern, AfterEnd, Codes)
    ->  NewDepth is Depth - 1,
        (   NewDepth =:= 0
        ->  Content = [],
            Rest = AfterEnd
        ;   find_end_with_nesting(AfterEnd, EnvName, EndPattern, NewDepth, RestContent, Rest),
            append(EndPattern, RestContent, Content)
        )
    ;   append(BeginPattern, AfterBegin, Codes)
    ->  NewDepth is Depth + 1,
        find_end_with_nesting(AfterBegin, EnvName, EndPattern, NewDepth, RestContent, Rest),
        append(BeginPattern, RestContent, Content)
    ;   Codes = [C|Cs]
    ->  find_end_with_nesting(Cs, EnvName, EndPattern, Depth, RestContent, Rest),
        Content = [C|RestContent]
    ).

brace_to_paren_after_funcs(In, Out) :-
    string_codes(In, Codes),
    brace_to_paren_codes(Codes, OutCodes),
    string_codes(Out, OutCodes).

func_command('\\sin').
func_command('\\cos').
func_command('\\tan').
func_command('\\cot').
func_command('\\sec').
func_command('\\csc').
func_command('\\sinh').
func_command('\\cosh').
func_command('\\tanh').
func_command('\\arcsin').
func_command('\\arccos').
func_command('\\arctan').
func_command('\\log').
func_command('\\ln').
func_command('\\lg').
func_command('\\exp').
func_command('\\max').
func_command('\\min').
func_command('\\lim').
func_command('\\det').
func_command('\\dim').
func_command('\\ker').
func_command('\\Pr').

brace_to_paren_codes([], []).
brace_to_paren_codes([0'\\|Rest], Out) :-
    read_alpha_seq(Rest, CmdName, AfterCmd),
    atom_codes(CmdAtom, [0'\\|CmdName]),
    ( func_command(CmdAtom) ; CmdAtom == '\\iota' ),
    !,
    skip_whitespace(AfterCmd, AfterWs1),
    (   CmdAtom == '\\log',
        AfterWs1 = [0'_|AfterUnderscore]
    ->  skip_whitespace(AfterUnderscore, AfterWs2),
        (   AfterWs2 = [0'{|AfterLBrace]
        ->  find_matching_brace(AfterLBrace, BaseContent0, AfterBase),
            brace_to_paren_codes(BaseContent0, BaseContent),
            skip_whitespace(AfterBase, AfterBaseWs),
            AfterBaseRaw = AfterBase,
            BasePart = [0'_, 0'{|BaseContentBrace],
            append(BaseContent, [0'}], BaseContentBrace)
        ;   BasePart = [],
            AfterBaseWs = AfterWs1, AfterBaseRaw = AfterCmd
        )
    ;   BasePart = [],
        AfterBaseWs = AfterWs1, AfterBaseRaw = AfterCmd
    ),
    (   AfterBaseWs = [0'{|AfterLBrace2], CmdAtom == '\\iota'
    ->  find_matching_brace(AfterLBrace2, ArgContent0, AfterArg),
        brace_to_paren_codes(ArgContent0, ArgContent),
        append([0'\\|CmdName], BasePart, Part1),
        append(Part1, [0'(], Part2),
        append(Part2, ArgContent, Part3),
        append(Part3, [0')], Part4),
        brace_to_paren_codes(AfterArg, RestOut),
        append(Part4, RestOut, Out)
    ;
        append([0'\\|CmdName], BasePart, Part1),
        (   AfterBaseWs = [0'(|_]
        ->  brace_to_paren_codes(AfterBaseWs, RestOut)
        ;   brace_to_paren_codes(AfterBaseRaw, RestOut)
        ),
        append(Part1, RestOut, Out)
    ).
brace_to_paren_codes([C|Cs], [C|Out]) :-
    brace_to_paren_codes(Cs, Out).

find_matching_brace(Codes, Content, Rest) :-
    find_matching_brace(Codes, 1, Content, Rest).

find_matching_brace([0'{|Cs], Depth, [0'{|Content], Rest) :-
    !,
    NewDepth is Depth + 1,
    find_matching_brace(Cs, NewDepth, Content, Rest).
find_matching_brace([0'}|Cs], 1, [], Cs) :- !.
find_matching_brace([0'}|Cs], Depth, [0'}|Content], Rest) :-
    Depth > 1,
    !,
    NewDepth is Depth - 1,
    find_matching_brace(Cs, NewDepth, Content, Rest).
find_matching_brace([C|Cs], Depth, [C|Content], Rest) :-
    find_matching_brace(Cs, Depth, Content, Rest).
find_matching_brace([], _, [], []).

split_multi_index_wrappers(In, Out) :-
    string_codes(In, Codes),
    split_miw_codes(Codes, OutCodes),
    string_codes(Out, OutCodes).

split_miw_codes([], []).
split_miw_codes(Codes, Out) :-
    Codes = [0'\\|Rest],
    try_split_wrapper(Rest, "small", Out), !.
split_miw_codes(Codes, Out) :-
    Codes = [0'\\|Rest],
    try_split_wrapper(Rest, "underparen", Out), !.
split_miw_codes(Codes, Out) :-
    Codes = [0'\\|Rest],
    try_split_wrapper(Rest, "underbrack", Out), !.
split_miw_codes(Codes, Out) :-
    Codes = [0'\\|Rest],
    try_split_wrapper(Rest, "overbrack", Out), !.
split_miw_codes(Codes, Out) :-
    Codes = [0'\\|Rest],
    try_split_wrapper(Rest, "underbrace", Out), !.
split_miw_codes([C|Cs], [C|Out]) :-
    split_miw_codes(Cs, Out).

try_split_wrapper(Rest, CmdName, Out) :-
    atom_codes(CmdName, CmdCodes),
    append(CmdCodes, AfterCmd, Rest),
    AfterCmd = [0'{|ContentAndRest],
    find_matching_brace(ContentAndRest, Content, AfterBrace),
    \+ starts_position_range(Content),
    has_toplevel_comma(Content),
    split_at_toplevel_commas(Content, Parts),
    Parts = [_,_|_],
    rebuild_split_parts(Parts, CmdCodes, RebuiltCodes),
    split_miw_codes(AfterBrace, RestOut),
    append(RebuiltCodes, RestOut, Out).

starts_position_range([C|Cs]) :- code_type(C, space), !, starts_position_range(Cs).
starts_position_range(Cs) :- append(`\\llbracket`, _, Cs).
starts_position_range(Cs) :- append(`\\bold{[}`, _, Cs).

has_toplevel_comma(Codes) :-
    has_toplevel_comma_(Codes, 0, 0).
has_toplevel_comma_([0',|_], 0, 0) :- !.
has_toplevel_comma_([0'{|Cs], BraceD, ParenD) :- !, D1 is BraceD + 1, has_toplevel_comma_(Cs, D1, ParenD).
has_toplevel_comma_([0'}|Cs], BraceD, ParenD) :- BraceD > 0, !, D1 is BraceD - 1, has_toplevel_comma_(Cs, D1, ParenD).
has_toplevel_comma_([0'(|Cs], BraceD, ParenD) :- !, D1 is ParenD + 1, has_toplevel_comma_(Cs, BraceD, D1).
has_toplevel_comma_([0')|Cs], BraceD, ParenD) :- ParenD > 0, !, D1 is ParenD - 1, has_toplevel_comma_(Cs, BraceD, D1).
has_toplevel_comma_([_|Cs], BraceD, ParenD) :- has_toplevel_comma_(Cs, BraceD, ParenD).

split_at_toplevel_commas(Codes, Parts) :-
    split_at_toplevel_commas_(Codes, 0, 0, [], [], Parts).
split_at_toplevel_commas_([], _, _, CurrentRev, Acc, Parts) :-
    reverse(CurrentRev, Current),
    reverse([Current|Acc], Parts).
split_at_toplevel_commas_([0',|Cs], 0, 0, CurrentRev, Acc, Parts) :- !,
    reverse(CurrentRev, Current),
    split_at_toplevel_commas_(Cs, 0, 0, [], [Current|Acc], Parts).
split_at_toplevel_commas_([0'{|Cs], BraceD, ParenD, Cur, Acc, Parts) :- !,
    D1 is BraceD + 1,
    split_at_toplevel_commas_(Cs, D1, ParenD, [0'{|Cur], Acc, Parts).
split_at_toplevel_commas_([0'}|Cs], BraceD, ParenD, Cur, Acc, Parts) :-
    BraceD > 0, !, D1 is BraceD - 1,
    split_at_toplevel_commas_(Cs, D1, ParenD, [0'}|Cur], Acc, Parts).
split_at_toplevel_commas_([0'(|Cs], BraceD, ParenD, Cur, Acc, Parts) :- !,
    D1 is ParenD + 1,
    split_at_toplevel_commas_(Cs, BraceD, D1, [0'(|Cur], Acc, Parts).
split_at_toplevel_commas_([0')|Cs], BraceD, ParenD, Cur, Acc, Parts) :-
    ParenD > 0, !, D1 is ParenD - 1,
    split_at_toplevel_commas_(Cs, BraceD, D1, [0')|Cur], Acc, Parts).
split_at_toplevel_commas_([C|Cs], BraceD, ParenD, Cur, Acc, Parts) :-
    split_at_toplevel_commas_(Cs, BraceD, ParenD, [C|Cur], Acc, Parts).

rebuild_split_parts([Part], CmdCodes, Out) :-
    !, append([0'\\|CmdCodes], [0'{|Rest1], Prefix),
    append(Part, [0'}], Rest1),
    append(Prefix, [], Out).
rebuild_split_parts([Part|Parts], CmdCodes, Out) :-
    append([0'\\|CmdCodes], [0'{|Rest1], Prefix),
    append(Part, [0'}], Rest1),
    rebuild_split_parts(Parts, CmdCodes, RestOut),
    append(Prefix, [0',|RestOut], Out).
