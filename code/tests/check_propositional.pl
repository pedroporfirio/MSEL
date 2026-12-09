% Bounded differential verification using a propositional truth-table oracle.
:- ensure_loaded('execution_support.pl').
:- use_module('boolean_oracle.pl').

check_propositional(Summary,Problems) :-
    findall(case_result(B,G,E,R),check_case(B,G,E,R),Cases),
    length(Cases,Total),
    findall(case_result(B,G,E,R),
            (member(case_result(B,G,E,R),Cases), E \== R),Problems),
    length(Problems,ProblemCount),
    Summary = summary(Total,ProblemCount).

check_case(B,G,E,R) :-
    audit_clauses(Cs), between(0,3,N), choose_sublist(N,Cs,B),
    audit_satisfiable(B), member(G,Cs),
    ( audit_consequence(B,G) -> E=proved ; E=not_proved ),
    clear_base(aud), reset_proof_state(aud),
    forall(member(F,B),insert_formula(F,aud)),
    with_output_to(string(_),call_with_inference_limit(
        (start_refutation(G,aud,2)->Actual=proved;Actual=not_proved),
        1000000,Status)),
    ( Status == inference_limit_exceeded -> R=inference_limit_reached ; R=Actual ).

audit_clauses([p,not p,q,not q,(p or q),(p or (not q)),
                    ((not p) or q),((not p) or (not q))]).
choose_sublist(0,_,[]) :- !.
choose_sublist(N,[X|Xs],[X|Ys]) :- N>0,M is N-1,choose_sublist(M,Xs,Ys).
choose_sublist(N,[_|Xs],Ys) :- N>0,choose_sublist(N,Xs,Ys).
audit_satisfiable(B) :-
    once((member(P,[0,1]),member(Q,[0,1]),audit_all_true(B,P,Q))).
audit_consequence(B,G) :-
    forall((member(P,[0,1]),member(Q,[0,1]),audit_all_true(B,P,Q)),
           audit_truth(G,P,Q,1)).
audit_all_true([],_,_).
audit_all_true([F|Fs],P,Q) :-
    audit_truth(F,P,Q,1),audit_all_true(Fs,P,Q).
audit_truth(F,P,Q,V) :- boolean_value(F,P,Q,V).
