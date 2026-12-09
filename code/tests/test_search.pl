% Search tests; explicitly loaded and separate from the core.
:- ensure_loaded('execution_support.pl').
:- use_module(library(plunit)).
:- use_module(library(lists),[permutation/2]).

:- begin_tests(msel_search).

test(backtracking_preserves_universal_support,
     [cleanup((clear_base(support),clear_usage(aud)))]) :-
    clear_base(support), clear_usage(aud), insert_formula(p(_),support),
    with_output_to(string(_),
        (record_formula_use(formula(1,aud,q),formula(g,support,p(a))),fail;true)),
    findall(N-F,formula(N,support,F),RemainingItems),
    assertion(RemainingItems = [1-p(X)]),
    formula(1,support,p(Y)), assertion(var(Y)),
    assertion(\+ formula(2,support,_)), assertion(var(X)).

test(backtracking_removes_only_identified_derivation,
     [cleanup((clear_base(support),clear_usage(aud)))]) :-
    clear_base(support), clear_usage(aud), insert_formula(p,support),
    with_output_to(string(_),
        (record_formula_use(formula(1,aud,q),formula(g,support,p)),fail;true)),
    findall(N,formula(N,support,_),Ids), assertion(Ids == [1]),
    usage_count(1,aud,U), assertion(U == 0).

test(simplification_preserves_alternative_unifications) :-
    F = (((p(X) or q(X)) and (not p(a))) and (not p(b))),
    findall(X,(simplify(p,formula(t,b,F),_),nonvar(X)),Choices),
    assertion(memberchk(a,Choices)), assertion(memberchk(b,Choices)).

test(simplification_can_be_deferred) :-
    F = (((p(X) or q(X)) and (not p(a))) and (not p(b))),
    once((simplify(p,formula(t,b,F),formula(t,b,R)),var(X),R == F)).

% Witness b satisfies the goal because p(b) and q(b) are false.
% The old simplification committed the current formula to X=a, preventing
% search from reaching b even when the usage limit was increased.

test(proof_requires_deferring_initial_unification,
     [forall(member(N,[1,2,3])),cleanup(clear_base(aud))]) :-
    prepare_search_base([not p(b),not q(b)]),
    with_output_to(string(_),call_with_inference_limit(
        (start_refutation(some(X,not ((p(X) or q(X)) and (not p(a)))),
                          aud,N)->R=proved;R=not_proved),1000000,Status)),
    assertion(Status \== inference_limit_exceeded), assertion(R == proved).

test(reduction_inside_disjunction) :-
    once(simplify(p,formula(t,b,((not p) or ((not q) and (p and q)))),R)),
    assertion(R == formula(t,b,not p)).

test(reduction_in_negative_context) :-
    once(simplify(p,formula(t,b,not (p and (q or ((not p) or (not q))))),R)),
    assertion(R == formula(t,b,not p)).

test(reduction_in_implication_antecedent) :-
    once(simplify(p,formula(t,b,((p or (not p)) implies q)),R)),
    assertion(R == formula(t,b,q)).

test(tautology_with_two_contradictory_branches) :-
    run_case(not ((p and (not p)) or (q and (not q))),
                 empty_base,1,1000000,R), assertion(R == proved).

test(four_clauses_without_derived_visitors,
     [forall(permutation([(p or q),((not p) or q),(p or (not q))],Premises)),
      cleanup(clear_base(aud))]) :-
    prepare_search_base(Premises),
    with_output_to(string(_),call_with_inference_limit(
        (start_refutation((p and q),aud,2)->R=proved;R=not_proved),
        1000000,Status)),
    assertion(Status \== inference_limit_exceeded), assertion(R == proved).

test(derived_visitors_remain_excluded,
     [cleanup((clear_base(aud),clear_base(support)))]) :-
    prepare_search_base([not p]), insert_formula(not p,support), insert_formula(not p,support),
    findall(B-N,complementary_literal(aud,literal(p,p,g,support,[],0),
                                literal(_,_,N,B,_,_)),Origins),
    assertion(Origins == [aud-1,support-1]).

test(backtracking_tries_next_visitor, [cleanup(clear_base(aud))]) :-
    prepare_search_base([p(a),p(b),q(b)]),
    with_output_to(string(_),start_refutation(some(X,(q(X) and p(X))),aud,1)).

test(truth_simplification_advances_in_conjunction, [cleanup(clear_base(aud))]) :-
    prepare_search_base([not p]),
    with_output_to(string(_),
        find_complements(formula(g,support,p and q),aud,L,_,1,FC)),
    L=literal(p,p,_,_,_,_), assertion(FC == formula(g,support,p)).

test(truth_simplification_returns_to_previous_choice, [cleanup(clear_base(aud))]) :-
    prepare_search_base([p(a),p(b),q(b)]),
    with_output_to(string(T),start_refutation(some(X,(q(X) and p(X))),aud,1)),
    once(sub_string(T,_,_,_,'Vsimplify')), once(sub_string(T,_,_,_,'FAILED')).

test(fixed_limit_is_distinct_from_falsity) :-
    G = (all(X,p(X)) implies (p(a) and p(b) and p(c))),
    run_case(G,empty_base,1,1000000,R1),
    run_case(G,empty_base,3,1000000,R3),
    assertion(R1 == not_proved), assertion(R3 == proved).

test(deepening_restarts_and_finds_proof) :-
    G = (all(X,p(X)) implies (p(a) and p(b) and p(c))),
    with_output_to(string(_),prove_iterative(G,empty_base,3,R)),
    assertion(R == proved(2)),
    with_output_to(string(_),prove_iterative(G,empty_base,N)),
    assertion(N == 2).

test(bounded_deepening_reports_exhaustion) :-
    with_output_to(string(_),prove_iterative(false,empty_base,2,R)),
    assertion(R == usage_limit_exhausted(2)).

% A satisfiable base is an accepted precondition. Behavior outside it
% is documented in test_contract.pl.

prepare_search_base(Fs) :- clear_base(aud), reset_proof_state(aud),
    forall(member(F,Fs),insert_formula(F,aud)).

:- end_tests(msel_search).
