% Cases created for implementation audits, not attributed to the thesis.
:- if(\+ current_predicate(run_case/5)).
:- ensure_loaded('execution_support.pl').
:- endif.

regression_case(universal_two_instances,
    all(X,p(X)) implies (p(a) and p(b)),empty_base,2,proved).
regression_case(universal_three_instances,
    all(X,p(X)) implies (p(a) and p(b) and p(c)),empty_base,3,proved).
regression_case(binary_universal,
    all(X,all(Y,r(X,Y))) implies (r(a,b) and r(b,a)),empty_base,2,proved).
regression_case(existential_does_not_imply_instances,
    some(X,p(X)) implies (p(a) and p(b)),empty_base,2,not_proved).
regression_case(dependent_witness_is_not_shared,
    all(X,some(Y,r(X,Y))) implies some(V,all(U,r(U,V))),empty_base,2,not_proved).
regression_case(truth,true,empty_base,2,proved).
regression_case(falsity,false,empty_base,2,not_proved).

run_regressions :-
    forall(regression_case(Name,QuantifiedFormula,B,UsageLimit,Expected),
           ( run_case(QuantifiedFormula,B,UsageLimit,1000000,Outcome),
             format('~w: ~w (expected: ~w)~n',[Name,Outcome,Expected]),
             Outcome == Expected )).

