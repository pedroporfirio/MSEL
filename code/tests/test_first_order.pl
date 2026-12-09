% First-order tests; explicitly loaded and separate from the core.
:- ensure_loaded('execution_support.pl').
:- ensure_loaded('test_bases.pl').
:- use_module(library(plunit)).

:- begin_tests(msel_first_order).

test(dynamic_skolem_counter) :-
    reset_skolem, skolem_term([],A), skolem_term([],B),
    assertion(A == skolem_fn(1)), assertion(B == skolem_fn(2)),
    reset_skolem, assertion(skolem_counter(1)).

test(skolem_dependency) :-
    reset_skolem,
    eliminate_quantifiers(p,all(X,some(Y,r(X,Y))),F,[],_),
    F=r(V,skolem_fn(1,W)), assertion(V == W), assertion(var(V)).

test(universal_goal_polarity) :-
    reset_skolem,
    eliminate_quantifiers(n,all(X,p(X)),F,[],_),
    assertion(F == p(skolem_fn(1))).

test(existential_goal_polarity) :-
    eliminate_quantifiers(n,some(X,p(X)),p(V),[],_), assertion(var(V)).

test(inner_quantifier_scope) :-
    substitute_variable(a,X,p(X) and all(X,q(X)),R),
    assertion(R == (p(a) and all(X,q(X)))), assertion(var(X)).

test(expose_negated_atom) :-
    expose_literal(literal(p(a),n,1,t,[neg],0),formula(1,t,not p(a)),L),
    assertion(L == p(a)).

test(reject_cyclic_unification, [fail]) :-
    connectable_pair(literal(p(X,f(X)),p,1,t,[left(and)],0),
          literal(p(f(Y),Y),n,1,t,[right(and)],0)).

test(existential_from_instance) :-
    with_output_to(string(_),prove(some(X,p(X)),t_instance,2,R)),
    assertion(R == proved).

test(instance_does_not_entail_universal) :-
    with_output_to(string(_),prove(all(X,p(X)),t_instance,2,R)),
    assertion(R == not_proved).

test(universal_two_instances) :-
    run_case(all(X,p(X)) implies (p(a) and p(b)),empty_base,2,1000000,R),
    assertion(R == proved).

test(universal_three_instances) :-
    run_case(all(X,p(X)) implies (p(a) and p(b) and p(c)),
                 empty_base,3,1000000,R), assertion(R == proved).

test(support_preserves_universal_and_independent_copies) :-
    run_case(all(X,p(X)) implies (p(a) and p(b)),empty_base,2,1000000,R),
    assertion(R == proved),
    once(formula(1,support,F1)), once(formula(1,support,F2)),
    term_variables(F1,[U1]), term_variables(F2,[U2]),
    assertion(U1 \== U2), U1 = a, assertion(var(U2)).

test(open_query_preserves_answer) :-
    with_output_to(string(_),prove(q(X),t_instance,2,R)),
    assertion(R == proved), assertion(X == a).

test(binary_universal_two_instances) :-
    run_case(all(X,all(Y,r(X,Y))) implies (r(a,b) and r(b,a)),
                 empty_base,2,1000000,R), assertion(R == proved).

test(existential_does_not_guarantee_arbitrary_instances) :-
    run_case(some(X,p(X)) implies (p(a) and p(b)),empty_base,2,1000000,R),
    assertion(R == not_proved).

test(existential_dependency_is_not_shared_witness) :-
    run_case(all(X,some(Y,r(X,Y))) implies some(V,all(U,r(U,V))),
                 empty_base,2,1000000,R), assertion(R == not_proved).

:- end_tests(msel_first_order).
