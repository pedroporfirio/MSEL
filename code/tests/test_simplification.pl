% Simplification tests; explicitly loaded and separate from the core.
:- ensure_loaded('execution_support.pl').
:- use_module(library(plunit)).

:- begin_tests(msel_simplification).

test(conjunctive_paths) :-
    conjunctively_related([left(or),left(and)],[right(and)]).

test(disjunctive_paths, [fail]) :-
    conjunctively_related([left(and),left(or)],[right(or)]).

test(probing_and_sorting_do_not_instantiate_formula) :-
    F = ((p(X) or q) and not p(a)) and not p(b),
    find_internal_pairs(formula(t,b,F),L), order_pairs(L,P),
    assertion(var(X)), length(L,2), length(P,2).

test(size_of_open_binary_atom) :-
    call_with_inference_limit(formula_size(p(X,Y),T),1000,Status),
    assertion(Status \== inference_limit_exceeded),
    assertion(T == 1), assertion(var(X)), assertion(var(Y)).

test(size_ignores_predicate_arguments) :-
    formula_size(p(f(a,b),g(X,Y)),T),
    assertion(T == 1), assertion(var(X)), assertion(var(Y)).

test(compound_size_counts_logical_leaves) :-
    formula_size((p(X,Y) and not q(f(X),Y)) implies r(a,b,c),T),
    assertion(T == 3), assertion(var(X)), assertion(var(Y)).

test(size_does_not_instantiate_root_variable) :-
    formula_size(X,T), assertion(T == 1), assertion(var(X)).

test(normalization_preserves_terms_and_sharing) :-
    F = p(X,Y) and true,
    normalize_constants(F,N),
    assertion(N == p(X,Y)), assertion(F == (p(X,Y) and true)),
    assertion(var(X)), assertion(var(Y)),
    normalize_constants(p(not true,true and false),Atom),
    assertion(Atom == p(not true,true and false)).

test(normalization_idempotent_and_noninstantiating) :-
    F = ((true implies p(X,Y)) and not not q(Y)) or false,
    normalize_constants(F,N), normalize_constants(N,N2),
    assertion(N == (p(X,Y) and q(Y))), assertion(N == N2),
    assertion(var(X)), assertion(var(Y)).

test(normalize_constants_through_main_interface) :-
    forall(member(A-B,[(p and true)-p,(p or false)-p,(not true)-false,(not false)-true,
                       (true implies p)-p,(p implies false)-(not p),
                       (p and false)-false,(p or true)-true]),
           (simplify(p,formula(t,b,A),R), assertion(R == formula(t,b,B)))).

test(constants_do_not_generate_literals, [cleanup(clear_base(t_constants))]) :-
    clear_base(t_constants),
    insert_formula((true and p(a)) or false,t_constants),
    insert_formula(true,t_constants), insert_formula(false,t_constants),
    findall(L,literal(L,_,_,t_constants,_,_),Ls), assertion(Ls == [p(a)]),
    collect_literals([],and,p,formula(t,b,true and false),0,LL), assertion(LL == []).

:- end_tests(msel_simplification).
