% Semantic tests; explicitly loaded and separate from the core.
:- ensure_loaded('execution_support.pl').
:- use_module(library(plunit)).
:- use_module('boolean_oracle.pl').
:- ensure_loaded('check_propositional.pl').

:- begin_tests(msel_semantics).

test(normalization_preserves_truth_table) :-
    forall((member(A,[p,q,true,false]),member(B,[p,q,true,false]),member(Op,[and,or,implies]),
            F =.. [Op,A,B],
            member(G,[F,not F,(F and true),(false or F),(F implies false),((not true) or F)]),
            member(P,[0,1]),member(Q,[0,1])),
           (normalize_constants(G,N),boolean_value(G,P,Q,V1),
            boolean_value(N,P,Q,V2),assertion(V1 == V2))).

test(internal_reduction_truth_tables) :-
    forall((between(1,3,N),boolean_formula(N,F),simplify(p,formula(t,b,F),formula(t,b,R)),
            member(P,[0,1]),member(Q,[0,1])),
           (boolean_value(F,P,Q,VF),boolean_value(R,P,Q,VR),assertion(VF == VR))).

test(propositional_differential) :-
    check_propositional(Summary,Problems),
    assertion(Summary == summary(568,0)), assertion(Problems == []).

:- end_tests(msel_semantics).
