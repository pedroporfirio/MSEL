% Example tests; explicitly loaded and separate from the core.
:- ensure_loaded('execution_support.pl').
:- use_module(library(plunit)).
:- ensure_loaded('../examples.pl').

:- begin_tests(msel_examples).

test(original_cases, [forall(example_case(_Name,QuantifiedFormula,B,UsageLimit,Expected))]) :-
    run_case(QuantifiedFormula,B,UsageLimit,30000000,R),
    assertion(R == Expected).

% Regression from the 13/09/2026 audit: universal instances and constants.

:- end_tests(msel_examples).
