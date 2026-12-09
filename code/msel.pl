% MSEL English edition: conversion of the legacy Arity Prolog implementation.
% Original author: Pedro Porfirio Muniz Farias.
% Based on the organized SWI-Prolog/SWISH port dated 13 September 2026.
% English names, variables, comments, and trace messages; inference is unchanged.
% See docs/NAME_MAP.csv and the technical appendix for correspondence.

% ***************************************************************
% LITERAL ELIMINATION PROVER
% Pedro Porfirio, 24/09/93
% 13/10/93 - version 0.7
% 24/10/93 - version 0.8
% 09/11/93 - version 0.10
% 21/11/93 - version 0.11, input-linear with restart
% 03/12/93 - version 0.12
% 15/12/93 - version 0.13, model elimination
% 05/07/95 - version 0.21, Skolem file included

% *****************************************************************

% Optional debugging in local SWI-Prolog: spy(reduction_loop/3).
% Optional debugging in local SWI-Prolog: spy(simplify/3).


:- op(300,xfy,or).
:- op(300,xfy,and).
:- op(300,xfy,implies).
:- op(200,fy,not).

:- use_module(library(lists), [append/3, member/2, reverse/2]).

:- dynamic formula/3.
:- dynamic literal/7.
:- dynamic formula_counter/2.
:- dynamic skolem_counter/1.
% Interface for bases supplied in external files; empty in the core.
:- dynamic input_formula/3.
:- multifile input_formula/3, formula_counter/2.

% Closures receive two extra arguments; retain the caller's module.
% qsort preserves tied elements (predsort/3 may discard them).
:- meta_predicate qsort(+, -, 2).
:- meta_predicate partition(+, +, -, -, 2).

% Projection of the literal index; literal/7 retains the occurrence ID.
literal(L,S,N,B,P,LiteralLevel) :- literal(L,S,N,B,P,LiteralLevel,_).
:- dynamic usage_count/3.

% A satisfiable base is the accepted precondition for set-of-support search.
% Loading this file does not load examples, input_formula/3 data, or tests.
:- include('src/formula_store.pl').
:- include('src/base_initialization.pl').
:- include('src/skolem.pl').

% *****************************************************************
% PROOF
% *****************************************************************


% prove/3 retains the historical text interface (including success when it
% prints "NOT proved"). Use prove/4 to inspect the outcome programmatically.
prove(QuantifiedFormula,B,UsageLimit) :-
    prove(QuantifiedFormula,B,UsageLimit,Outcome),
    ( Outcome == proved -> Message = 'proved' ; Message = 'NOT proved' ),
    format('~w ~w in base ~w~n',[Message,QuantifiedFormula,B]).

prove(QuantifiedFormula,B,UsageLimit,Outcome) :-
    ( msel_proof(QuantifiedFormula,B,UsageLimit) -> Outcome = proved
    ; Outcome = not_proved
    ).

% Restart search with limits 1,2,3,...; return the first limit at which
% a proof is found. May continue indefinitely if no proof exists.
% Retain the set-of-support strategy and its applicability assumptions.
prove_iterative(QuantifiedFormula,B,FoundLimit) :-
    iterative_search(QuantifiedFormula,B,1,FoundLimit).

iterative_search(QuantifiedFormula,B,N,FoundLimit) :-
    ( msel_proof(QuantifiedFormula,B,N) -> FoundLimit = N
    ; N1 is N+1, iterative_search(QuantifiedFormula,B,N1,FoundLimit)
    ).

% Finite variant: exhausting the limit does not establish falsity.
prove_iterative(QuantifiedFormula,B,Max,Outcome) :-
    must_be(positive_integer,Max),
    ( between(1,Max,N), msel_proof(QuantifiedFormula,B,N) -> Outcome = proved(N)
    ; Outcome = usage_limit_exhausted(Max)
    ).

msel_proof(QuantifiedFormula,B,UsageLimit) :-
    reset_proof_state(B),
    build_base(B),
    ( formula(_,B,false) -> true ; start_refutation(QuantifiedFormula,B,UsageLimit) ).

start_refutation(QuantifiedFormula,B,UsageLimit) :-
    % Refutation starts from the NEGATION of the goal: initial polarity n.
    eliminate_quantifiers(n,QuantifiedFormula,F,[],_),
    % assert/1 stores a copy: preserve UNIVERSAL support before simplifying or
    % instantiating the working formula. Each query to formula/3 supplies
    % another copy, available for a new instance of the premise.
    insert_formula(not F,support),
    simplify(p,formula(g,support,not F),NF),
    proof_loop(NF,B,UsageLimit).

proof_loop(formula(_,_,false),_B,_UsageLimit) :- !.
proof_loop(formula(_,_,true),_B,_UsageLimit) :- !,fail.
proof_loop(F,B,UsageLimit) :- 
	find_complements(F,B,HostLiteral,VisitorLiteral,UsageLimit,EffectiveHost),
        proof_step(EffectiveHost,HostLiteral,VisitorLiteral,VisitorFormula,NewFS) ,
	record_formula_use(VisitorFormula,NewFS),
	proof_loop(NewFS,B,UsageLimit).

proof_step(F,HostLiteral,VisitorLiteral,VisitorFormula,NewFS) :-
        retrieve_visitor(VisitorLiteral,VisitorFormula),
% Expose the actual literal occurrences for unification.
	expose_literal(VisitorLiteral,VisitorFormula,VisitorAtom),
	expose_literal(HostLiteral,F,HostAtom),
        unify_with_occurs_check(VisitorAtom,HostAtom),
%
        build_residue(VisitorFormula,VisitorLiteral,[],VisitorResidue),
        graft_into_host(F,HostLiteral,VisitorResidue,NewF),
        simplify(p,NewF,NewFS),
        format('~w',[VisitorFormula]),format('~w',['  ==> ']),format('~w',[NewFS]),format('~n',[]),format('~n',[]).
    
record_formula_use(VisitorFormula,formula(_,_,NewFS)) :-
        insert_formula(NewFS,support),
        formula_counter(support,DerivedId),
        increment_usage(VisitorFormula),
        ( true
        ; remove_formula(DerivedId,support),
        format('~w',['FAILED ==> ']),format('~w',[VisitorFormula]),format('~n',[]),
          decrement_usage(VisitorFormula), fail
        ).
  
		       	  
retrieve_visitor(literal(_L,_S,N,B,_P,_UsageLimit),formula(N,B,F)) :-
	formula(N,B,F).

expose_literal(literal(_L,_S,N,B,P,_UsageLimit),formula(N,B,F),Lit) :- 
	reverse(P,RP),!,
        follow_literal_path(F,RP,Lit).


follow_literal_path(Lit,[],Lit) :- !.
% Expose the atom beneath negation before unifying the two literals.
follow_literal_path(not Lit,[neg],Lit) :- !.
follow_literal_path(F,[Direction|Remaining],Lit) :- 
       
split_at_step(F,Direction,_Sibling,NewF),
       	follow_literal_path(NewF,Remaining,Lit).




% Historical note: truth simplification should not create a false host. The replacement must respect effective polarity; see truth_simplify_literal/3.
%                       i     i   o	  o	 i   o

find_complements(formula(_,_,true),_B,_HostOccurrence,_VisitorOccurrence,_UsageLimit,_EffectiveHost) :- !,fail.
find_complements(F,B,HostOccurrence,VisitorOccurrence,UsageLimit,EffectiveHost) :-
	collect_literals([],and,p,F,0,LiteralList),
        reverse(LiteralList,ReversedLiterals),
	find_nonisolated_literal(UsageLimit,ReversedLiterals,B,HostOccurrence,VisitorOccurrence,F,EffectiveHost).
     
find_nonisolated_literal(UsageLimit,[L1|_RemainingLiterals],B,L1,VisitorOccurrence,F,F) :-
	findall(VisitorLiteral,complementary_literal(B,L1,VisitorLiteral),VisitorCandidates),
        select_literal(UsageLimit,VisitorCandidates,VisitorOccurrence).

find_nonisolated_literal(UsageLimit,[L1|_RemainingLiterals],B,HostOccurrence,VisitorOccurrence,F,EffectiveHost) :-
        truth_simplify_literal(F,L1,NextHost),
        format('~w',['literal failed ']),format('~w',[L1]),format('~n',[]),
        format('~w',['Vsimplify => ']),format('~w',[NextHost]),format('~n',[]),format('~n',[]),
        find_complements(NextHost,B,HostOccurrence,VisitorOccurrence,UsageLimit,EffectiveHost).
      

truth_simplify_literal(formula(N,B,FormulaTerm),SelectedLiteral,formula(N,B,ReplacedFormula)) :-
		falsifying_constant(SelectedLiteral,C),
		complement(C,Op),
		literal_path(SelectedLiteral,RootPath),
	        replace_literal(FormulaTerm,RootPath,Op,ReplacedFormula),!.


complementary_literal(VisitorBase,literal(L,S,_N,_B,_P,_UsageLimit),literal(L,OS,VisitorId,VisitorBase,VisitorPosition,VisitorLevel)):- 
        opposite_polarity(S,OS), 
	literal(VisitorLiteral,OS,VisitorId,VisitorBase,VisitorPosition,VisitorLevel),
        unify_with_occurs_check(L,VisitorLiteral).
complementary_literal(_VisitorBase,literal(L,S,_N,_B,_P,_UsageLimit),literal(L,OS,VisitorId,support,VisitorPosition,VisitorLevel)):- 
        opposite_polarity(S,OS),
	VisitorId is 1,
	literal(VisitorLiteral,OS,VisitorId,support,VisitorPosition,VisitorLevel),
        unify_with_occurs_check(L,VisitorLiteral).


% *****************************************************************
% Historical suggestions for formula-selection heuristics:
% literals with lower levels;
% literals from shorter formulas (not an implemented comparison key);
% heads of implications (not an implemented comparison key);
% rotation to avoid repeated formulas: filter_usage_limit.
% *****************************************************************

select_literal(_N,[],_Selected) :- !,fail.
					  
select_literal(N,LiteralList,Selected) :- 
	 filter_usage_limit(N,LiteralList,EligibleLiterals),
         order_literals(EligibleLiterals,LitList),
	 format('~w',['CANDIDATES ==> ']),format('~w',[LitList]),format('~n',[]),
	 member(Selected,LitList).

filter_usage_limit(_N,[],[])  :- !.
filter_usage_limit(N,[L1|VisitorOccurrence],Eligible) :- 
         usage_limit_reached(N,L1) ,!,
         filter_usage_limit(N,VisitorOccurrence,Eligible).
filter_usage_limit(N,[L1|VisitorOccurrence],[L1|Eligible]) :-     
         filter_usage_limit(N,VisitorOccurrence,Eligible).

usage_limit_reached(Level,literal(_,_,N,B,_,_)) :- usage_count(N,B,U),U>=Level.
					 


order_literals(Input,Output) :- qsort(Input,Output,literal_precedes).


% *****************************************************************
% literal_precedes determines priority among complementary literals.
% The current strategy considers:
% 1) fewer uses of the formula containing the literal;
% 2) lower literal level;
% 3) order of presentation of formulas.
% *****************************************************************

% Added on 18/12/2022 following a SWI-Prolog sandbox error.
:- public literal_precedes/2, pair_precedes/2.
literal_precedes(literal(_,_,N1,B1,_,_Level1),literal(_,_,N2,B2,_,_Level2) ):- 
	less_used(N1,B1,N2,B2),!. 
literal_precedes(literal(_,_,N1,B1,_,Level1),literal(_,_,N2,B2,_,Level2) ):- 
        equally_used(N1,B1,N2,B2),!,
        Level1 < Level2.

less_used(N1,B1,N2,B2) :- usage_count(N1,B1,U1),usage_count(N2,B2,U2),U1<U2,!.
less_used(N1,B1,N2,B2) :- not(usage_count(N1,B1,_)),usage_count(N2,B2,_U2).

equally_used(N1,B1,N2,B2) :- usage_count(N1,B1,U1),usage_count(N2,B2,U1),!.
equally_used(N1,B1,N2,B2) :- not(usage_count(N1,B1,_)),not(usage_count(N2,B2,_)).
			  

% *****************************************************************
% *****************************************************************
% SIMPLIFY FORMULAS BY ELIMINATING COMPLEMENTARY LITERALS
% *****************************************************************
% *****************************************************************


simplify(p, formula(N,B,F), NewF) :-
        normalize_constants(F,F0),
        FB = formula(N,B,F0),
        find_internal_pairs(FB,LX),
	order_pairs(LX,LXP),
	reduction_loop(FB,LXP,NewF).

% Boolean normalization traverses only connectives, never predicate
% arguments. Identity tests (==) do not bind first-order variables.
normalize_constants(F,R) :-
    nonvar(F), F = not A, !,
    normalize_constants(A,SA),
    normalize_negation(SA,R).
normalize_constants(F,R) :-
    binary_connective(F,Op,A,B), !,
    normalize_constants(A,SA),
    normalize_constants(B,SB),
    normalize_binary(Op,SA,SB,R).
normalize_constants(F,F).

normalize_negation(A,R) :-
    ( A == true -> R = false
    ; A == false -> R = true
    ; nonvar(A), A = not B -> R = B
    ; R = not A
    ).

normalize_binary(and,A,B,R) :-
    ( A == false -> R = false
    ; B == false -> R = false
    ; A == true -> R = B
    ; B == true -> R = A
    ; R = (A and B)
    ).
normalize_binary(or,A,B,R) :-
    ( A == true -> R = true
    ; B == true -> R = true
    ; A == false -> R = B
    ; B == false -> R = A
    ; R = (A or B)
    ).
normalize_binary(implies,A,B,R) :-
    ( A == false -> R = true
    ; B == true -> R = true
    ; A == true -> R = B
    ; B == false -> normalize_negation(A,R)
    ; R = (A implies B)
    ).

binary_connective(F,and,A,B) :- nonvar(F), F = (A and B).
binary_connective(F,or,A,B) :- nonvar(F), F = (A or B).
binary_connective(F,implies,A,B) :- nonvar(F), F = (A implies B).

%        format('~w',[FB]),format('~w',[' = SIMP = ']),format('~w',[NewF]),format('~n',[]).

%********************************************************************
% COLLECT ALL INTERNAL COMPLEMENTARY LITERAL PAIRS IN THE FORMULA
%********************************************************************

find_internal_pairs(FormulaTerm,LF) :- 
	collect_literals([],and,p,FormulaTerm,0,LiteralList),!,
	collect_internal_pairs(LiteralList,LF).

collect_internal_pairs([],[]) :- !.
collect_internal_pairs([First|Remaining],LF) :-
        pair_with_remaining(First,Remaining,[],L1),
        collect_internal_pairs(Remaining,L2),
        append(L1,L2,LF).

pair_with_remaining(_,[],L,L) :-	!.
pair_with_remaining(E1,[L|RemainingAtoms],Input,LF) :-  
           probe_pair(E1,L,Input,Output),!,
           pair_with_remaining(E1,RemainingAtoms,Output,LF).

% Probing must not commit the formula to the first unification.
% Candidates retain their original occurrences and variables.
probe_pair(E1,L,Input,[literal_pair(E1,L)|Input]) :- \+ \+ connectable_pair(E1,L),!.
probe_pair(_E1,_L,Input,Input). 
     
connectable_pair(literal(L1,S1,_,_,P1,_),literal(L2,S2,_,_,P2,_)) :- 
           opposite_polarity(S1,S2),
           conjunctively_related(P1,P2),
           unify_with_occurs_check(L1,L2),!.
% Historical reminder: include the path criterion here.
				 
conjunctively_related(P1,P2) :- 
           reverse(P1,RP1),
           reverse(P2,RP2),!,
           conjunctive_path_loop(p,RP1,RP2).

conjunctive_path_loop(S,[left(implies)|RemainingPath1],[left(implies)|RemainingPath2]) :- !, opposite_polarity(S,OS),
           conjunctive_path_loop(OS,RemainingPath1,RemainingPath2). 
conjunctive_path_loop(S,[neg|RemainingPath1],[neg|RemainingPath2]) :- !, opposite_polarity(S,OS),
           conjunctive_path_loop(OS,RemainingPath1,RemainingPath2). 
conjunctive_path_loop(S,[Step|RemainingPath1],[Step|RemainingPath2]) :- !,
           conjunctive_path_loop(S,RemainingPath1,RemainingPath2). 
conjunctive_path_loop(n,[Step1|_RemainingPath1],[Step2|_RemainingPath2]) :- 
          Step1 =.. [_,implies],
	   Step2 =.. [_,implies],!.
conjunctive_path_loop(n,[Step1|_RemainingPath1],[Step2|_RemainingPath2]) :- 
          Step1 =.. [_,or],
	   Step2 =.. [_,or],!.
conjunctive_path_loop(p,[Step1|_RemainingPath1],[Step2|_RemainingPath2]) :- 
          Step1 =.. [_,and],
	   Step2 =.. [_,and],!.
% Simplification may operate on subformulas only.
	

%********************************************************************

order_pairs(Input,Output) :-  orient_pairs(Input,HostFirstPairs),
                         qsort(HostFirstPairs,Output,pair_precedes).

%********************************************************************
% The priority function sorts by increasing host level and then by
% increasing visitor level within each host-level group.
%********************************************************************
% Historical rejected suggestion: define a complementary pair by requiring
% at least one literal at level 0 in a subformula. Marked as an error.
%********************************************************************


pair_precedes(literal_pair(literal(_,_,_,_,_,N1),_),literal_pair(literal(_,_,_,_,_,N2),_)) :- N1 < N2, !.
pair_precedes(literal_pair(literal(_,_,_,_,_,N),literal(_,_,_,_,_,N1)),
            literal_pair(literal(_,_,_,_,_,N),literal(_,_,_,_,_,N2))) :-  N1 < N2.


orient_pairs([],[]). 
orient_pairs([literal_pair(L1,L2)|Ls],[literal_pair(H,S)|HostFirstPairs]) :-     
	choose_host(L1,L2,H,S),
	orient_pairs(Ls,HostFirstPairs). 


%********************************************************************


reduction_loop(FB,[],FB).
reduction_loop(FB,[literal_pair(L1,L2)|Remaining],NNewF) :-
    choose_host(L1,L2,H,S),
    connectable_pair(H,S),
    % Reduce the smallest subformula containing the pair, without duplicating its context.
    pair_context(FB,H,S,Local,HL,SL,Path,Polarity),
    build_residue(Local,SL,Remaining,FS),
    simplify(p,FS,SimplifiedFormula),
    graft_into_host(Local,HL,SimplifiedFormula,NewLocal),
    smaller_formula(NewLocal,Local),
    restore_context(FB,Path,Polarity,NewLocal,NewF),
    smaller_formula(NewF,FB),
    simplify(p,NewF,NNewF).
reduction_loop(FB,[_|Remaining],NNewF) :- reduction_loop(FB,Remaining,NNewF).

% No cut after reduction: on backtracking, try another pair/unifier or
% continue without simplification. Recursive reductions decrease formula size.
pair_context(formula(N,B,F),H,S,formula(N,B,Local),HL,SL,Path,Pol) :-
    H = literal(LH,SH,NH,HostBase,PH,HostLevel),
    S = literal(LS,SS,NS,SubstituteBase,PS,SubstituteLevel),
    reverse(PH,RH), reverse(PS,RS),
    common_prefix(RH,RS,Path,RelH,RelS),
    subformula_at_path(F,Path,p,Sub,Pol),
    ( Pol == p -> Local = Sub, RHL = RelH, RSL = RelS
    ; Local = not Sub, RHL = [neg|RelH], RSL = [neg|RelS]
    ),
    reverse(RHL,PHL), reverse(RSL,PSL),
    HL = literal(LH,SH,NH,HostBase,PHL,HostLevel),
    SL = literal(LS,SS,NS,SubstituteBase,PSL,SubstituteLevel).

common_prefix([D|A],[D|B],[D|P],RA,RB) :- !,
    common_prefix(A,B,P,RA,RB).
common_prefix(A,B,[],A,B).

subformula_at_path(F,[],Pol,F,Pol).
subformula_at_path(F,[D|Ds],Pol,Sub,FinalPol) :-
    split_at_step(F,D,_,Child),
    ( (D == neg ; D == left(implies)) -> opposite_polarity(Pol,P1) ; P1 = Pol ),
    subformula_at_path(Child,Ds,P1,Sub,FinalPol).

restore_context(formula(N,B,F),Path,Pol,formula(_,_,R),formula(N,B,Outcome)) :-
    ( Pol == p -> Sub = R ; complement(R,Sub) ),
    replace_subformula(F,Path,Sub,F0),
    normalize_constants(F0,Outcome).

% Subformula paths descend through the final 'neg'. In replace_literal/4,
% literal paths treat that final 'neg' as part of the written occurrence.
replace_subformula(_,[],Sub,Sub).
replace_subformula(F,[D|Ds],Sub,R) :-
    split_at_step(F,D,Other,Child),
    replace_subformula(Child,Ds,Sub,NewChild),
    rebuild_at_step(D,Other,NewChild,R).


graft_into_host(formula(N,B,FormulaTerm),H,formula(_,_,Fs),formula(N,B,NewF)) :-
 %       basic_replacement(H,Fs,Visit),
        marked_replacement(H,Fs,Visit),   
       	literal_path(H,RootPath),
        replace_literal(FormulaTerm,RootPath,Visit,F0),
        normalize_constants(F0,NewF),!.
		     

% *****************************************************************
% Choose the host literal and the substitute literal.
% *****************************************************************
	
     
% Heuristic orientation also leaves the atoms uninstantiated.
choose_host(L1,L2,H,S) :-
    L1 = literal(_,_,_,_,_,Level1),
    L2 = literal(_,_,_,_,_,Level2),
    ( Level1 > Level2 -> H = L1, S = L2
    ; H = L2, S = L1
    ).


% *****************************************************************
% Construct the residue formula.
% *****************************************************************

build_residue(formula(N,B,FormulaTerm),SelectedLiteral,_Remaining,formula(N,B,ReplacedFormula))	 :-
		falsifying_constant(SelectedLiteral,C),
		literal_path(SelectedLiteral,RootPath),
	        replace_literal(FormulaTerm,RootPath,C,F0),
                normalize_constants(F0,ReplacedFormula),!.
 
literal_path(literal(_,_,_,_,ReversePath,_),RootPath) :- reverse(ReversePath,RootPath).

replace_literal(_,[],C,C)    :- !.
replace_literal(_,[neg],C,C) :- !.
replace_literal(F,[Direction|Remaining],C,Result) :-
                split_at_step(F,Direction,Sibling,NewF),
                replace_literal(NewF,Remaining,C,SubstF),
		rebuild_at_step(Direction,Sibling,SubstF,Result).

split_at_step(F,right(Op),E,D) :- F =..[Op,E,D],!. 
split_at_step(F,left(Op),D,E) :- F =..[Op,E,D],!.
split_at_step(not F,neg,neg,F).

rebuild_at_step(neg,neg,true,false) :- !. 
rebuild_at_step(neg,neg,false,true) :- !.
rebuild_at_step(neg,neg,FormulaTerm,NegatedFormula) :- complement(FormulaTerm,NegatedFormula),!.

rebuild_at_step(left(and),OL,true,OL) :- !. 
rebuild_at_step(left(and),_OL,false,false) :- !. 
rebuild_at_step(left(and),OL,F,F and OL) :- !. 
rebuild_at_step(right(and),OL,true,OL) :- !. 
rebuild_at_step(right(and),_OL,false,false) :- !. 
rebuild_at_step(right(and),OL,F,OL and F) :- !. 

rebuild_at_step(left(or),_OL,true,true) :- !. 
rebuild_at_step(left(or),OL,false,OL) :- !. 
rebuild_at_step(left(or),OL,F,F or OL) :- !. 
rebuild_at_step(right(or),_OL,true,true) :- !. 
rebuild_at_step(right(or),OL,false,OL) :- !. 
rebuild_at_step(right(or),OL,F,OL or F) :- !. 

rebuild_at_step(left(implies),OL,true,OL) :- !. 
rebuild_at_step(left(implies),_OL,false,true) :- !. 
rebuild_at_step(left(implies),OL,F,F implies OL) :- !. 
rebuild_at_step(right(implies),_OL,true,true) :- !. 
rebuild_at_step(right(implies),OL,false,NegatedSibling) :- complement(OL,NegatedSibling),!. 
rebuild_at_step(right(implies),OL,F,OL implies F) :- !. 




falsifying_constant(literal(_,n,_,_,[neg|_],_),false) :- !.
falsifying_constant(literal(_,p,_,_,[neg|_],_),true).
falsifying_constant(literal(_,n,_,_,_,_),true).
falsifying_constant(literal(_,p,_,_,_,_),false).



basic_replacement(literal(_,n,_,_,[neg|_],_),Visit,Visit)  :- !.
basic_replacement(literal(_,p,_,_,[neg|_],_),Visit,CVisit) :- 
	complement(Visit,CVisit),! .
basic_replacement(literal(_,n,_,_,_,_),Visit,CVisit) :- 
	complement(Visit,CVisit),! .
basic_replacement(literal(_,p,_,_,_,_),Visit,Visit).

% *****************************************************************
% Graft the visitor without removing the literal from the host formula.
% *****************************************************************


marked_replacement(literal(_,n,_,_,[neg|_],_),false,false)  :- !.
marked_replacement(literal(_,p,_,_,[neg|_],_),false,true)  :- !.
marked_replacement(literal(_,n,_,_,_,_),false,true) :- !.
marked_replacement(literal(_,p,_,_,_,_),false,false) :- !.

marked_replacement(literal(Lit,n,_,_,[neg|_],_),Visit,not Lit and Visit)  :- !.
marked_replacement(literal(Lit,p,_,_,[neg|_],_),Visit,not Lit or CVisit) :- 
	complement(Visit,CVisit),! .
marked_replacement(literal(Lit,n,_,_,_,_),Visit,Lit or CVisit) :- 
	complement(Visit,CVisit),! .
marked_replacement(literal(Lit,p,_,_,_,_),Visit,Lit and Visit).




% *****************************************************************
% Utilities
% *****************************************************************


conjunctive_components(p,A and B, A,B).
conjunctive_components(n,A or B, not A,not B).
conjunctive_components(n,A implies B, A , not B).

disjunctive_components(p, A or B, A , B).
disjunctive_components(n, A and B, not A, not B).
disjunctive_components(p, A implies B, not A, B).


opposite_polarity(n,p) :- !.
opposite_polarity(p,n) .


complement(true,false)     :- !.
complement(false,true)     :- !.
complement(not F,F) :- !.
complement(F,not F).

smaller_formula(formula(_,_,F1),formula(_,_,F2)) :- formula_size(F1,T1),
                    formula_size(F2,T2),
                    T1 < T2.

% Count formula leaves: each atom counts as 1 regardless of its arity
% or argument structure. Logical constants also count as one leaf.
formula_size(F,T) :- nonvar(F), F = not A, !, formula_size(A,T).
formula_size(F,T) :- binary_connective(F,_,A,B), !,
    formula_size(A,TA), formula_size(B,TB), T is TA + TB.
formula_size(_F,1) .

% *****************************************************************
% Generic quicksort
% The comparison predicate is supplied as an additional parameter.
% It is the NAME of the predicate that compares two compound objects.
% The implementation uses the strict "precedes" relation.
% *****************************************************************

qsort([],[],_) :- !.
qsort([X|Xs],Ys,Precedes) :- 
	partition(Xs,X,Before,Others,Precedes),
	qsort(Before,Ls,Precedes),
	qsort(Others,Bs,Precedes),
   	append(Ls,[X|Bs],Ys).

partition([],_Y,[],[],_Precedes) :- !.
partition([X|Xs],Y,[X|Ls],Bs,Precedes) :-
     call(Precedes,X,Y),
    !, 
	partition(Xs,Y,Ls,Bs,Precedes).
partition([X|Xs],Y,Ls,[X|Bs],Precedes) :- 
        partition(Xs,Y,Ls,Bs,Precedes).



								 
% *****************************************************************
% End of historical modified-code section.
% *****************************************************************
