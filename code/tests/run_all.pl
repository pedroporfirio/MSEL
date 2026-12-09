% Suite loader. Neither msel.pl nor examples.pl loads this file.
:- ensure_loaded('test_portability.pl').
:- ensure_loaded('test_first_order.pl').
:- ensure_loaded('test_simplification.pl').
:- ensure_loaded('test_search.pl').
:- ensure_loaded('test_contract.pl').
:- ensure_loaded('test_semantics.pl').
:- ensure_loaded('test_examples.pl').
:- ensure_loaded('../thesis_tests.pl').

run_all_tests :- run_tests.
