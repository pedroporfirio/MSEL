% *****************************************************************
% INIBASE6: historical extension to first-order logic
% - eliminate_quantifiers
% - construct a variable environment during quantifier elimination,
%   originally intended to display substitutions obtained in a proof;
% - extend literal descriptors with identifiers.
% *****************************************************************
:- op(300,xfy,or).
:- op(300,xfy,and).
:- op(300,xfy,implies).
:- op(200,fy,not).
% *****************************************************************
% Initialization and base construction
% *****************************************************************


build_base(B) :- 
	input_formula(X,B,QuantifiedFormula),
    % QuantifiedFormula may contain quantifiers.
    % p = positive polarity.
    % F = quantifier-free formula.
	eliminate_quantifiers(p,QuantifiedFormula,F0,[],_),
        normalize_constants(F0,F),
	index_literals([],and, p,formula(X,B,F),0,0,_),
        assert(formula(X,B,F)),fail.
build_base(_).

% *****************************************************************
% next_literal_level(Level,Sign,PreviousType,Operator,NewLevel,NewType)
% *****************************************************************

next_literal_level(N,p,and, or  ,N1, or )    :- N1 is N+1,!.
next_literal_level(N,p,and, and ,N,  and)    :- !.

next_literal_level(N,p,or,  and  ,N,  and)    :- !.
next_literal_level(N,p,or,  or   ,N,  or )    :- !.

next_literal_level(N,n,and, and ,N1, or )    :- N1 is N+1,!.
next_literal_level(N,n,and, or  ,N,  and)    :- !.

next_literal_level(N,n,or, or   ,N,  and)    :- !.
next_literal_level(N,n,or, and  ,N,  or )    :- !.


	
% *****************************************************************
% literal(Atom,Sign,FormulaId,Base,ReversePath,Level)
% Sign = p (positive) | n (negative).
% ReversePath = sequence of directions, stored leaf-to-root.
% Direction = left(Operator) |
%             right(Operator) |
%             neg
% Operator = implies | and | or

% *****************************************************************



index_literals(ReversePath,PreviousType,Sign, formula(N,B, E implies D),Level,I0,I2) :- !,
	opposite_polarity(Sign,Os),
	next_literal_level(Level,Sign,PreviousType,or,NewLevel,NewType),
	index_literals([left(implies)|ReversePath], NewType,Os, 	formula(N,B,E), NewLevel,I0,I1),
	index_literals([right(implies)|ReversePath], NewType,Sign, 	formula(N,B,D), NewLevel,I1,I2).

index_literals(ReversePath, PreviousType, Sign, formula(N,B, E and D),Level,I0,I2) :- !,
	next_literal_level(Level,Sign,PreviousType,and,NewLevel,NewType),
	index_literals([left(and)|ReversePath], NewType,Sign, 	formula(N,B,E), NewLevel,I0,I1),
	index_literals([right(and)|ReversePath], NewType,Sign, 	formula(N,B,D), NewLevel,I1,I2).

index_literals(ReversePath, PreviousType,Sign, formula(N,B, E or D),Level,I0,I2) :- !,
	next_literal_level(Level,Sign, PreviousType,or,NewLevel,NewType),
	index_literals([left(or)|ReversePath], NewType,Sign, 	formula(N,B,E), NewLevel,I0,I1),
	index_literals([right(or)|ReversePath], NewType,Sign, 	formula(N,B,D), NewLevel,I1,I2).

index_literals(ReversePath, PreviousType,Sign, formula(N,B, not A),Level,I0,I1) :- !,
	opposite_polarity(Sign,Os),
	index_literals([neg|ReversePath], PreviousType,Os, 	formula(N,B,A), Level,I0,I1).
						    

% true and false are logical constants, not candidates for literal unification.
index_literals(_,_,_,formula(_,_,C),_,I,I) :- (C == true ; C == false), !.
index_literals(P,_PreviousType,Sign, formula(N,B, Lit),Level,I0,I1) :-
        I1 is I0 +1,
	assert(literal(Lit,Sign,N,B,P,Level,I1)).


% *****************************************************************
% *****************************************************************
% *****************************************************************


collect_literals(ReversePath,PreviousType, Sign, formula(N,B, E implies D),Level,LL) :- !,
	opposite_polarity(Sign,Os),
	next_literal_level(Level,Sign,PreviousType,or,NewLevel,NewType),
	collect_literals([left(implies)|ReversePath], NewType,Os, 	formula(N,B,E), NewLevel,L1),
	collect_literals([right(implies)|ReversePath], NewType,Sign, 	formula(N,B,D), NewLevel,L2),
        append(L1,L2,LL).

collect_literals(ReversePath,PreviousType, Sign, formula(N,B, E and D),Level,LL) :- !,
	next_literal_level(Level,Sign,PreviousType,and,NewLevel,NewType),
	collect_literals([left(and)|ReversePath], NewType,Sign, 	formula(N,B,E), NewLevel,L1),
	collect_literals([right(and)|ReversePath], NewType,Sign, 	formula(N,B,D), NewLevel, L2),
        append(L1,L2,LL).


collect_literals(ReversePath, PreviousType,Sign, formula(N,B, E or D),Level,LL) :- !,
	next_literal_level(Level,Sign,PreviousType,or,NewLevel,NewType),
	collect_literals([left(or)|ReversePath], NewType, Sign, 	formula(N,B,E), NewLevel,L1),
	collect_literals([right(or)|ReversePath], NewType,Sign, 	formula(N,B,D), NewLevel,L2),
	append(L1,L2,LL).

collect_literals(ReversePath, PreviousType, Sign, formula(N,B, not A),Level,LL) :- !,
	opposite_polarity(Sign,Os),
	collect_literals([neg|ReversePath], PreviousType, Os, 	formula(N,B,A), Level,LL).

collect_literals(_,_,_,formula(_,_,C),_,[]) :- (C == true ; C == false), !.
collect_literals(ReversePath, _PreviousType, Sign, formula(N,B, Lit),Level,[literal(Lit,Sign,N,B,ReversePath,Level)]).


% *****************************************************************
% *****************************************************************
% eliminate_quantifiers(Sign,QuantifiedFormula,QuantifierFree,Universals,Environment)
% *****************************************************************
% *****************************************************************

% The variable environment is an output.
% It starts as [] at the recursion base and grows on the return path
% by adding variable_binding(X,V), associating source variable X with V,
% where V is the fresh variable introduced at this step.

% Historical version without the final variable-environment argument:
 %eliminate_quantifiers(p,all(X,F),QuantifierFree,UniversalVariables) :-
 %    quantifier_instance(F,X,SubstitutedBody),
%     eliminate_quantifiers(p,SubstitutedBody,QuantifierFree,[X|Universals]),!.

eliminate_quantifiers(p,all(X,F),QuantifierFree,UniversalVariables,[variable_binding(X,V)|RemainingBindings]) :- 
    NewUniversals = [V|UniversalVariables],
    substitute_variable(V,X,F,SubstitutedBody),
    eliminate_quantifiers(p,SubstitutedBody,QuantifierFree,NewUniversals,RemainingBindings),!.

eliminate_quantifiers(n,some(X,F),QuantifierFree,UniversalVariables,[variable_binding(X,V)|RemainingBindings]) :- 
    NewUniversals = [V|UniversalVariables],
    substitute_variable(V,X,F,SubstitutedBody),
%   quantifier_instance(some(X,F),X,SubstitutedBody),
    eliminate_quantifiers(n,SubstitutedBody,QuantifierFree,NewUniversals,RemainingBindings),!.

% *****************************************************************

eliminate_quantifiers(p,some(X,F),QuantifierFree,UniversalVariables,Environment) :-
    skolem_term(UniversalVariables,Term), 
    substitute_variable(Term,X,F,SubstitutedBody),
%   quantifier_instance(F,Term,SubstitutedBody),
    eliminate_quantifiers(p,SubstitutedBody,QuantifierFree,UniversalVariables,Environment),!.

eliminate_quantifiers(n,all(X,F),QuantifierFree,UniversalVariables,Environment) :-
    skolem_term(UniversalVariables,Term), 
    substitute_variable(Term,X,F,SubstitutedBody),
%   quantifier_instance(F,Term,SubstitutedBody),
    eliminate_quantifiers(n,SubstitutedBody,QuantifierFree,UniversalVariables,Environment),!.

% *****************************************************************

eliminate_quantifiers(Sign,AX and BX,A and B,Universals,Environment) :- !,
    eliminate_quantifiers(Sign ,AX,A,Universals,Environment1),
    eliminate_quantifiers(Sign ,BX,B,Universals,Environment2),
    append(Environment1,Environment2,Environment).

eliminate_quantifiers(Sign,AX or BX,A or B,Universals,Environment) :- !,
    eliminate_quantifiers(Sign ,AX,A,Universals,Environment1),
    eliminate_quantifiers(Sign ,BX,B,Universals,Environment2),
    append(Environment1,Environment2,Environment).

eliminate_quantifiers(Sign,AX implies BX,A implies B,Universals,Environment) :- !,
    opposite_polarity(Sign,Os),
    eliminate_quantifiers(Os ,AX,A,Universals,Environment1),
    eliminate_quantifiers(Sign ,BX,B,Universals,Environment2),
    append(Environment1,Environment2,Environment).

eliminate_quantifiers(Sign,not AX ,not A,Universals,Environment) :- !,
    opposite_polarity(Sign,Os),
    eliminate_quantifiers(Os ,AX,A,Universals,Environment).

eliminate_quantifiers(_Sign, A , A,_UniversalVariables,[]).


bind_variable_environment([]) :- !.
bind_variable_environment([variable_binding(X,X)|RemainingBindings]) :- bind_variable_environment(RemainingBindings).
  
