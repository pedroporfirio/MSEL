% Small technical test bases. The author's examples remain in examples.pl.
:- if(\+ current_predicate(prove/4)).
:- ensure_loaded('../msel.pl').
:- endif.
:- multifile input_formula/3.
input_formula(1,t_instance,p(a)).
input_formula(2,t_instance,all(X,p(X) implies q(X))).
input_formula(1,t_implication,p implies q).
input_formula(2,t_implication,q implies r).
input_formula(1,t_false_premise_regression,p(a) and false).
input_formula(1,t_chaining,   x 	implies     z 	).
input_formula(2,t_chaining,   y 	implies     z 	).
input_formula(3,t_chaining,  (( p implies x )   		implies  z)  implies z	).
input_formula(4,t_chaining,  (( y implies x ) 		implies  z)  implies z	).
input_formula(5,t_chaining,  (( x implies y ) 		implies  z)  implies z	).
input_formula(6,t_chaining,  ((( p implies y ) implies y) 	implies  z)  implies z	).
