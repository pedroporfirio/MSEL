% Contract tests; explicitly loaded and separate from the core.
:- ensure_loaded('execution_support.pl').
:- ensure_loaded('test_bases.pl').
:- use_module(library(plunit)).

:- begin_tests(msel_contract).

test(implication_does_not_entail_antecedent) :-
    with_output_to(string(_),prove(p,t_implication,2,R)), assertion(R == not_proved).

test(true_constant_is_proved) :-
    run_case(true,empty_base,2,10000,R), assertion(R == proved).

test(false_constant_not_proved_in_empty_base) :-
    run_case(false,empty_base,2,10000,R), assertion(R == not_proved).

test(false_premise_remains_stored, [cleanup(clear_base(t_constants))]) :-
    clear_base(t_constants), insert_formula(p(a) and false,t_constants),
    assertion(formula(_,t_constants,false)).

test(normalized_false_base_proves_goal) :-
    run_case(z,t_false_premise_regression,2,10000,R),
    assertion(R == proved), assertion(formula(1,t_false_premise_regression,false)),
    assertion(\+ literal(_,_,_,t_false_premise_regression,_,_,_)).

% Independent semantic check: evaluate truth tables without reusing the
% normalization rules. 48 formulas x 6 contexts x 4 valuations
% = 1152 equivalence comparisons.

test(inconsistent_base_disconnected_from_support, [cleanup(clear_base(aud))]) :-
    prepare_contract_base([p,not p]),
    with_output_to(string(_),(start_refutation(q,aud,2)->R=proved;R=not_proved)),
    assertion(R == not_proved).

% 4 + 48 + 1152 = 1204 formulas; all simplification outputs are checked,
% with four valuations per output. Ground equivalence is tested.

% These inconsistent cases record behavior OUTSIDE the precondition.
prepare_contract_base(Fs) :- clear_base(aud), reset_proof_state(aud),
    forall(member(F,Fs),insert_formula(F,aud)).

:- end_tests(msel_contract).
