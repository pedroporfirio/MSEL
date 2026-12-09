:- module(boolean_oracle,[boolean_value/4,boolean_formula/2]).
% Independent evaluation; calls neither MSEL normalization nor inference.
:- op(300,xfy,or).
:- op(300,xfy,and).
:- op(300,xfy,implies).
:- op(200,fy,not).

boolean_value(true,_,_,1).
boolean_value(false,_,_,0).
boolean_value(p,P,_,P).
boolean_value(q,_,Q,Q).
boolean_value(not A,P,Q,V) :- boolean_value(A,P,Q,X), V is 1-X.
boolean_value(A and B,P,Q,V) :-
    boolean_value(A,P,Q,X),boolean_value(B,P,Q,Y),V is X*Y.
boolean_value(A or B,P,Q,V) :-
    boolean_value(A,P,Q,X),boolean_value(B,P,Q,Y),V is max(X,Y).
boolean_value(A implies B,P,Q,V) :-
    boolean_value(A,P,Q,X),boolean_value(B,P,Q,Y),V is max(1-X,Y).


boolean_formula(1,F) :- member(F,[p,q,not p,not q]).
boolean_formula(N,F) :- N>1, N1 is N-1, between(1,N1,A), B is N-A,
    boolean_formula(A,X),boolean_formula(B,Y),member(Op,[and,or,implies]),F=..[Op,X,Y].

