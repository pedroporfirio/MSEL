
% *********************************************************************
% Quantifier instantiation
% Historical attribution: adapted from Melvin Fitting, "First Order Model Tableaux", 1988.
% *********************************************************************
:- op(300,xfy,or).
:- op(300,xfy,and).
:- op(300,xfy,implies).
:- op(200,fy,not).

% quantifier_instance(F, Term, Ins) :-
% F is a signed quantified formula.
% Ins results from removing the quantifier and replacing every free
% occurrence of its bound variable with Term.

 quantifier_instance(     all(X,Y) , Term,     Z)  :- substitute_variable(Term,X,Y,Z).
 quantifier_instance(not(some(X,Y)), Term, not(Z)) :- substitute_variable(Term,X,Y,Z).
 quantifier_instance(    some(X,Y) , Term,     Z)  :- substitute_variable(Term,X,Y,Z).
 quantifier_instance(not( all(X,Y)), Term, not(Z)) :- substitute_variable(Term,X,Y,Z).


% substitute_variable(Term,Variable,FormulaTerm,NewFormula) :-
% NewFormula results from replacing each free occurrence of Variable
% in Formula with Term.


substitute_variable(Term,Variable,FormulaTerm,NewFormula) :- 
	substitute_variable_term(Term,Variable,FormulaTerm,NewFormula),!.

substitute_variable_term(Term,Var,        A  ,       Term) :- Var == A.
substitute_variable_term(_Term,_Var,        A  ,       A   ) :- atomic(A).
substitute_variable_term(_Tern,_Var,        A  ,       A   ) :- var(A).
substitute_variable_term(Term,Var,     not(X),    not(Y) ) :- substitute_variable_term(Term,Var,X,Y).
substitute_variable_term(Term,Var,    X and Y,    U and V) :- substitute_variable_term(Term,Var,X,U),
                                          substitute_variable_term(Term,Var,Y,V).
substitute_variable_term(Term,Var,    X  or Y,    U  or V) :- substitute_variable_term(Term,Var,X,U),
                                          substitute_variable_term(Term,Var,Y,V).
substitute_variable_term(Term,Var,    X implies Y,    U implies V) :- substitute_variable_term(Term,Var,X,U),
                                          substitute_variable_term(Term,Var,Y,V).

% box and dia are needed only for traversal of modal syntax; no modal rules are added.
substitute_variable_term(Term,Var,     box(X),    box(Y) ) :- substitute_variable_term(Term,Var,X,Y).
substitute_variable_term(Term,Var,     dia(X),    dia(Y) ) :- substitute_variable_term(Term,Var,X,Y).

substitute_variable_term(_Term,Var, all(  X,Y), all(  X,Y)) :- Var == X.
% Original clause: substitute_variable_term(Term,Var,all(Var,Y),all(Var,Y)).

substitute_variable_term(Term,Var, all(  X,Y), all(  X,Z)) :- substitute_variable_term(Term,Var,Y,Z).

substitute_variable_term(_Term,Var,some(  X,Y),some(  X,Y)) :- Var == X.
% Original clause: substitute_variable_term(Term,Var,some(Var,Y),some(Var,Y)).

substitute_variable_term(Term,Var,some(  X,Y),some(  X,Z)) :- substitute_variable_term(Term,Var,Y,Z).

substitute_variable_term(Term,Var, Functor   , NewFunctor) :- 
	Functor    =.. [F| Arguments   ],
        substitute_argument_list(Term,Var,Arguments,NewArguments),
	NewFunctor =.. [F| NewArguments].

substitute_argument_list( _Term,_Var,[]         ,[]).
substitute_argument_list( Term,Var,[Head|Tail],[NewHead|NewTail]) :-
          substitute_variable_term(     Term,Var,Head,NewHead),
          substitute_argument_list( Term,Var,Tail,NewTail).

% *********************************************************************
% Skolem function generation
% *********************************************************************

skolem_counter(1).

next_skolem_id(N) :-
	skolem_counter(N),
	retract(skolem_counter(N)),
	M is N +1,
	assert(skolem_counter(M)).

skolem_term(Universals, SkolemTerm) :-
	next_skolem_id(N),
	SkolemTerm =.. [skolem_fn,N|Universals].


reset_skolem :- retract(skolem_counter(_)),fail.
reset_skolem :- assert(skolem_counter(1)),!.

/* Historical, inactive variant with a separate Skolem counter per base.
next_skolem_id(B,N) :-
    skolem_counter(B,N), retract(skolem_counter(B,N)),
    M is N+1, assert(skolem_counter(B,M)).

% N distinguishes function symbols; Universals supplies their dependencies.
skolem_term(B,Universals,SkolemTerm) :-
    next_skolem_id(B,N), SkolemTerm =.. [skolem_fn,N|Universals].

reset_skolem(B) :- retract(skolem_counter(B,_)),fail.
reset_skolem(B) :- assert(skolem_counter(B,1)),!.
The active implementation above uses a global counter within its module.
*/