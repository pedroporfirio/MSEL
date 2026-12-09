% Combined thesis entry: 8 checks of Figure 4.1 and Examples 4.18--4.19,
% plus 23 checks of Examples 4.1--4.17.
% Tests derived from identified passages of the MSEL thesis.
% Source: MSEL_English_Translation.pdf, 12/09/2026 revision against tese40.doc.
% See docs/THESIS_EXAMPLES.md for transcriptions, adaptations, and scope.
:- if(\+ current_predicate(prove/4)).
:- ensure_loaded('msel.pl').
:- endif.
:- if(\+ current_predicate(run_case/5)).
:- ensure_loaded('tests/execution_support.pl').
:- endif.
:- use_module(library(plunit)).
:- ensure_loaded('chapter4_examples_tests.pl').
:- multifile input_formula/3.

thesis_source(figure_4_1,'Section 4.1, Figure 4.1',propositional_operation).
thesis_source(example_4_18,'Section 4.5, Example 4.18',expansion_and_backtracking).
thesis_source(example_4_19,'Section 4.6, Example 4.19',extension_with_unification).

% F in the figure is a proposition: f_prop distinguishes it from logical false.
figure_4_1_formulas(
    (a implies ((b implies c) and (not d))),
    (e and ((not c) or f_prop))).

input_formula(1,thesis_4_18,not e).
input_formula(2,thesis_4_18,a implies (c and b)).
input_formula(3,thesis_4_18,a implies e).

% Free variables in the first-order example are universal.
input_formula(1,thesis_4_19,all(X,(q(a,X) or r(b,X)))).
input_formula(2,thesis_4_19,(s(b) and r(b,b)) implies p(a)).
input_formula(3,thesis_4_19,all(X,((s(X) and r(b,X)) implies p(X)))).
input_formula(4,thesis_4_19,s(a)).
input_formula(5,thesis_4_19,s(b)).
input_formula(6,thesis_4_19,not p(b)).

:- begin_tests(msel_thesis).

test(figure_4_1_visitor_residue) :-
    figure_4_1_formulas(_,V), FC=formula(1,t_figure,V),
    thesis_literal(FC,c,n,LC), build_residue(FC,LC,[],R),
    assertion(R == formula(1,t_figure,e and f_prop)).

test(figure_4_1_basic_unmarked_replacement) :-
    figure_4_1_formulas(H,V), FH=formula(g,support,H), FV=formula(1,t_figure,V),
    thesis_literal(FH,c,p,LH), thesis_literal(FV,c,n,LV),
    build_residue(FV,LV,[],formula(_,_,Remaining)),
    basic_replacement(LH,Remaining,Sub), literal_path(LH,Path),
    replace_literal(H,Path,Sub,R),
    assertion(R == (a implies ((b implies (e and f_prop)) and (not d)))).

test(figure_4_1_program_marked_operation,
     [cleanup(clear_base(t_figure))]) :-
    figure_4_1_formulas(H,V), clear_base(t_figure),insert_formula(V,t_figure),
    apply_thesis_visitor(formula(g,support,H),t_figure,1,c,R),
    assertion(R == formula(g,support,
        a implies ((b implies (c and (e and f_prop))) and (not d)))).

test(example_4_18_first_expansion,
     [cleanup(clear_base(thesis_4_18))]) :-
    prepare_thesis_base(thesis_4_18),
    apply_thesis_visitor(formula(g,support,d implies a),thesis_4_18,2,a,R),
    assertion(R == formula(g,support,d implies (a and (c and b)))).

test(example_4_18_alternative_visitor_reduces_to_not_d,
     [cleanup(clear_base(thesis_4_18))]) :-
    prepare_thesis_base(thesis_4_18),
    apply_thesis_visitor(formula(g,support,d implies a),thesis_4_18,3,a,R1),
    apply_thesis_visitor(R1,thesis_4_18,1,e,R2),
    assertion(R2 == formula(g,support,not d)).

% The thesis line "D -> A goal" is the initial host of the derivation.
% Passing its negation to start_refutation avoids negating that host again.
test(example_4_18_host_not_refuted,
     [cleanup(clear_base(thesis_4_18))]) :-
    prepare_thesis_base(thesis_4_18),
    with_output_to(string(_),call_with_inference_limit(
        (start_refutation(not (d implies a),thesis_4_18,2)
         -> R=proved ; R=not_proved),1000000,Status)),
    assertion(Status \== inference_limit_exceeded), assertion(R == not_proved).

test(example_4_19_first_extension,
     [cleanup(clear_base(thesis_4_19))]) :-
    prepare_thesis_base(thesis_4_19),
    apply_thesis_visitor(formula(g,support,not q(a,b)),thesis_4_19,1,q(a,b),R),
    assertion(R == formula(g,support,(not q(a,b)) and r(b,b))).

% Integration adaptation: the premises entail q(a,b).
% This uses the example's data without attributing an unavailable final
% conclusion to the recovered passage. Refutation starts from not q(a,b).
test(example_4_19_consequence_of_premises) :-
    run_case(q(a,b),thesis_4_19,2,3000000,R), assertion(R == proved).

thesis_literal(F,Atom,Sign,L) :-
    collect_literals([],and,p,F,0,Ls),
    once((member(L,Ls),L=literal(Atom,Sign,_,_,_,_))).
prepare_thesis_base(B) :- reset_proof_state(B), build_base(B).
apply_thesis_visitor(F,B,N,Atom,R) :-
    thesis_literal(F,Atom,S,LH), opposite_polarity(S,OS),
    once(formula(N,B,V)), thesis_literal(formula(N,B,V),Atom,OS,LV),
    once(with_output_to(string(_),proof_step(F,LH,LV,_,R))).

:- end_tests(msel_thesis).

run_thesis_tests :- run_tests([msel_thesis,msel_chapter4_review]).
