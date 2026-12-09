% Portability tests; explicitly loaded and separate from the core.
:- ensure_loaded('execution_support.pl').
:- ensure_loaded('test_bases.pl').
:- use_module(library(plunit)).
:- use_module(library(sandbox)).

:- begin_tests(msel_portability).

test(sorting_preserves_duplicates) :-
    qsort([3,1,2,2],S,<), assertion(S == [1,2,2,3]).

test(ties_preserve_order_and_variables) :-
    A=literal(p(X),p,1,testing,[],0), B=literal(q(Y),p,2,testing,[],0),
    qsort([A,B,A],S,literal_precedes),
    assertion(S == [A,B,A]), assertion(var(X)), assertion(var(Y)).

test(priority_by_level) :-
    A=literal_pair(literal(a,p,1,t,[],2),literal(a,n,1,t,[],3)),
    B=literal_pair(literal(b,p,1,t,[],0),literal(b,n,1,t,[],3)),
    qsort([A,B],S,pair_precedes), assertion(S == [B,A]).

test(indexed_base_and_cleanup, [cleanup(clear_base(t_regression))]) :-
    clear_base(t_regression), insert_formula(p(a) and not q(a),t_regression),
    findall(I,literal(_,_,_,t_regression,_,_,I),Ids), assertion(Ids == [1,2]),
    findall(L,literal(L,_,_,t_regression,_,_),Ls), assertion(Ls == [p(a),q(a)]),
    reset_proof_state(t_regression),
    assertion(\+ literal(_,_,_,t_regression,_,_,_)),
    assertion(\+ formula(_,t_regression,_)).

test(repeated_calls_do_not_accumulate_base) :-
    with_output_to(string(_),prove(z,t_chaining,2,R1)),
    findall(F1,formula(_,t_chaining,F1),L1),
    findall(Lit1,literal(Lit1,_,_,t_chaining,_,_,_),I1),
    with_output_to(string(_),prove(z,t_chaining,2,R2)),
    findall(F2,formula(_,t_chaining,F2),L2),
    findall(Lit2,literal(Lit2,_,_,t_chaining,_,_,_),I2),
    assertion(R1 == proved), assertion(R2 == proved),
    assertion(L1 == L2), assertion(I1 == I2).

test(sandbox_queries) :-
    sandbox:safe_goal(user:prove(z,t_chaining,2,_)),
    sandbox:safe_goal(user:qsort([3,1,2],_,<)),
    sandbox:safe_goal(user:order_literals([], _)),
    sandbox:safe_goal(user:order_pairs([], _)),
    sandbox:safe_goal(user:prove_iterative(true,empty_base,2,_)).

% These expected outcomes check the stated bases; they are not a general
% proof of soundness or completeness of the MSEL algorithm.

:- end_tests(msel_portability).
