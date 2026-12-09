% Examples from the original basetest.pl; not loaded by the core.
:- if(\+ current_predicate(prove/4)).
:- ensure_loaded('msel.pl').
:- endif.
:- multifile formula_counter/2, input_formula/3.
:- discontiguous formula_counter/2, input_formula/3.
% Base 1 is inconsistent and is retained as a historical example,
% outside the satisfiable-base precondition accepted for normal use.

% *******************************************************************
% Base 1, 24/09/93
%
% *******************************************************************
:- op(300,xfy,or).
:- op(300,xfy,and).
:- op(300,xfy,implies).
:- op(200,fy,not).

test1 :- prove(z,1,2).

formula_counter(1,4).
input_formula(1,1,  ( x or y )  	implies     z 	).
input_formula(2,1,  ( p or y ) 	implies (x or z) 	).
input_formula(3,1,  ( not p or x ) 	implies (z or y)  	).
input_formula(4,1,  ( a or b) and ( not a or b) and ( not a or not b) and (a or not b) ).

% *******************************************************************

test2 :- prove(z,2,2).

formula_counter(2,6).
input_formula(1,2,   x 	implies     z 	).
input_formula(2,2,   y 	implies     z 	).
input_formula(3,2,  (( p implies x )   		implies  z)  implies z	).
input_formula(4,2,  (( y implies x ) 		implies  z)  implies z	).
input_formula(5,2,  (( x implies y ) 		implies  z)  implies z	).
input_formula(6,2,  ((( p implies y ) implies y) 	implies  z)  implies z	).
% *******************************************************************

test3 :- prove(not p,3,2).

formula_counter(3,2).
input_formula(1,3,    p implies q ).
input_formula(2,3,    q implies r).
% input_formula(3,3,    not q ).



% *******************************************************************

test_first_order_1_1 :- prove(some(X,q(X) or p(X)),11,2).
test_first_order_1_2 :- prove(some(X,q(X) and p(a)),11,2).
test_first_order_1_3 :- prove(all(X,p(X)),11,2). 

formula_counter(11,1).
input_formula(1,11,   all(X,p(X) 	and     q(X)) 	).

% *******************************************************************

test_first_order_2 :- prove(q(_X),12,2).

formula_counter(12,2).
input_formula(1,12,   p(a) 	).
input_formula(2,12,   all(X,p(X) 	implies     q(X)) 	).

% *******************************************************************

test_lins :- prove(some(X,p(a,X) implies p(X,b)),empty_base,3).

% *******************************************************************

test_first_order_3_1 :- prove(some(X,mortal(X)),13,2).

formula_counter(13,5).
input_formula(1,13,   man(robertaclose) or woman(robertaclose) 	).
input_formula(2,13,   all(X,mammal(X) 	implies     mortal(X)) 	).
input_formula(3,13,   all(X,(man(X)       or      woman(X))     implies     human(X)) ).
input_formula(4,13,   all(X,human(X) 	implies     primate(X)) 	).
input_formula(5,13,   all(X,(primate(X)     or      ungulate(X))    implies     mammal(X)) ).

% *******************************************************************
% Base 14
test_first_order_4_1 :- prove(some(X,mortal(X)),14,2).
test_first_order_4_2 :- prove(some(X,not mineral(X)),14,2).

formula_counter(14,12).
input_formula(1,14,    man(robertaclose) or woman(robertaclose) 	).
 input_formula(2,14,    all(X,thing(X) 	implies    (animal(X)  or 
                                        plant(X) or 
                                        mineral(X))) 	).

input_formula(3,14,    all(X,(animal(X) or 
                   plant(X)) 	implies     (alive(X) or dead(X))) 	).
input_formula(4,14,    all(X, alive(X)  	implies     mortal(X)) 	).
input_formula(5,14,    all(X, dead(X)  	implies     mortal(X)) 	).
input_formula(6,14,    all(X,not alive(X)  	implies     (dead(X) or immortal(X))) 	).
input_formula(7,14,    all(X,not mortal(X)	implies     mineral(X)) 	).
input_formula(8,14,    all(X,mineral(X)    implies     not mortal(X)) 	).

input_formula(9,14,    all(X,mammal(X) 	implies     animal(X)) 	).
input_formula(10,14,   all(X,(man(X)     or      woman(X))     implies     human(X)) ).
input_formula(11,14,   all(X,human(X) 	implies     primate(X)) 	).
input_formula(12,14,   all(X,(primate(X)   or      ungulate(X))    implies     mammal(X)) ).


% *******************************************************************

test_first_order_6_1 :- prove(some(_X,p(f(f(c)),g(2))),16,2).

formula_counter(16,6).
input_formula(1,16,    p(a,1) ).
input_formula(2,16,    p(b,2) ).
input_formula(3,16,    p(c,3) ).
input_formula(4,16,    p(X,_Y) implies p(X,f(X)) ).
input_formula(5,16,    p(_Y,X) implies p(g(X),X) ).
input_formula(6,16,    (p(_X,f(Y)) and p(g(Z),_W)) implies p(f(Y),g(Z)) ).

% *******************************************************************

test_first_order_7_1 :- prove(some(X,not p(X,_Y)),17,2).

formula_counter(17,2).
input_formula(1,17,    p(X,a) implies q(X) ).
input_formula(2,17,    q(3) implies r(_X)).
% input_formula(3,17,    not q(2) ).

% Catalogue of observed outcomes; source: basetest.pl.
example_case(test1, z,1,2,proved).
example_case(test2, z,2,2,proved).
example_case(test3, not p,3,2,not_proved).
example_case(test_first_order_1_1, some(X,q(X) or p(X)),11,2,proved).
example_case(test_first_order_1_2, some(X,q(X) and p(a)),11,2,proved).
example_case(test_first_order_1_3, all(X,p(X)),11,2,proved).
example_case(test_first_order_2, q(_X),12,2,proved).
example_case(test_lins, some(X,p(a,X) implies p(X,b)),empty_base,3,proved).
example_case(test_first_order_3_1, some(X,mortal(X)),13,2,proved).
example_case(test_first_order_4_1, some(X,mortal(X)),14,2,proved).
example_case(test_first_order_4_2, some(X,not mineral(X)),14,2,proved).
example_case(test_first_order_6_1, some(_X,p(f(f(c)),g(2))),16,2,proved).
example_case(test_first_order_7_1, some(X,not p(X,_Y)),17,2,not_proved).

run_examples :-
    forall(example_case(Name,QuantifiedFormula,B,UsageLimit,Expected),
           ( with_output_to(string(_),prove(QuantifiedFormula,B,UsageLimit,Outcome)),
             format('~w: ~w (expected: ~w)~n',[Name,Outcome,Expected]) )).

% Historical helper queries that depend on example base 1.
reindex_example_formula(X) :- 
	formula(X,1,F),
	index_literals([],and,p,formula(X,1,F),0,0,_).


example_simplification(X) :- formula(4,1,F),simplify(p,formula(4,1,F),X).
