%***************************************************************
% Formula/literal storage operations
%***************************************************************

clear_literal_index(B) :- retract(literal(_,_,_,B,_,_,_)),fail.
clear_literal_index(_B).

clear_base(B) :- retract(literal(_,_,_,B,_,_,_)),fail.
clear_base(B) :- retract(formula(_,B,_)),fail.
clear_base(B) :- retract(formula_counter(B,_)),fail.
clear_base(B) :- retract(usage_count(_N,B,_)),fail.
clear_base(_B).

clear_usage(B) :- retract(usage_count(_N,B,_)),fail.
clear_usage(_B).

clear_formulas(B) :- retract(formula(_,B,_)),fail.
clear_formulas(_B) .

reset_proof_state(B) :-      
          clear_literal_index(B),   
          clear_base(support),
          clear_usage(B),
	  reset_skolem,
          clear_formulas(B).

%***************************************************************
% Remove formula number N.
remove_formula(N,B) :- retract(formula(N,B,_)),
                       remove_formula_literals(N,B).

% Remove a formula by content F.
remove_formula_by_content(F,B) :- retract(formula(N,B,F)),
                                remove_formula_literals(N,B).

remove_formula_literals(N,B) :- retract(literal(_,_,N,B,_,_,_)),fail.
remove_formula_literals(_,_).

%***************************************************************

insert_formula(F0,B) :-  normalize_constants(F0,F),
                     next_formula_id(B,NewN),
%	               assert(formula(NewN,B,F)),
                       index_literals([],and,p,formula(NewN,B,F),0,0,_), 
		       assert(formula(NewN,B,F)).

% formula_counter(B,N) stores the last allocated ID, not the current base size.
next_formula_id(B,NewN) :- 
	retract(formula_counter(B,N)),
	NewN is N +1,
	assert(formula_counter(B,NewN)),!.
next_formula_id(B,1) :- assert(formula_counter(B,1)).

% Formula N of base B has U active visitor uses.
increment_usage(formula(N,B,_)) :- 
	retract(usage_count(N,B,U)),
	NewU is U + 1,
	assert(usage_count(N,B,NewU)),!.
increment_usage(formula(N,B,_)) :- 
        assert(usage_count(N,B,1)),!.

decrement_usage(formula(N,B,_)) :- 
	retract(usage_count(N,B,U)),
	NewU is U - 1,
	assert(usage_count(N,B,NewU)),!.


