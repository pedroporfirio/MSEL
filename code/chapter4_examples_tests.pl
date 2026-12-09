% MSEL Chapter 4: checks derived from Examples 4.1--4.17.
% Source: tese40.doc, original PDF pp. 68--87, and the consolidated
% English chapter dated 13 September 2026 (including corrected Example 4.17).
% Integrated into the English package beside msel.pl and src/.
% Run: swipl -q -s chapter4_examples_tests.pl -g run_chapter4_tests -t halt
% These checks do not add or change inference rules.
:- if(\+ current_predicate(prove/4)).
:- ensure_loaded('msel.pl').
:- endif.
:- use_module(library(plunit)).

:- begin_tests(msel_chapter4_review).

% Each row identifies the selected atom and effective polarity, the
% simplified visitor residue, and the basic (unmarked) result in the thesis.
basic_example(1, a implies b, a, a, n, false, b).
basic_example(2, (a or b) and d, (a implies b) implies c,
              b, p, c, (a or c) and d).
basic_example(3, a implies b, not b, b, p, false, not a).
basic_example(4, a implies b, b implies c, b, p, c, a implies c).
basic_example(5, a or b, not a, a, p, false, b).
basic_example(8, a implies b, c implies (not b),
              b, p, not c, a implies (not c)).
basic_example(9, a implies b, (not a) implies c,
              a, n, c, (not c) implies b).
basic_example(10, a or b, c implies (d and (not b)),
              b, p, not c, a or (not c)).
basic_example(11, c implies (d and (not b)), a or b,
              b, n, a, c implies (d and a)).
basic_example(12, F, F, b, n, false, not (b implies a)) :-
    F = not (b implies ((c implies (d implies b)) and a)).

test(basic_inference, [forall(basic_example(_ExampleId,H,V,A,S,ExpectedResidue,Expected))]) :-
    basic_step(H,V,A,S,Residue,Actual),
    assertion(Residue == ExpectedResidue),
    assertion(Actual == Expected).

test(example_4_6_constructive_dilemma) :-
    basic_step(a or b,a implies c,a,p,c,R1),
    assertion(R1 == (c or b)),
    basic_step(R1,b implies d,b,p,d,R2),
    assertion(R2 == (c or d)).

test(example_4_7_destructive_dilemma) :-
    basic_step((not b) or (not d),a implies b,b,n,not a,R1),
    assertion(R1 == ((not a) or (not d))),
    basic_step(R1,c implies d,d,n,not c,R2),
    assertion(R2 == ((not a) or (not c))).

% The thesis contrasts this unmarked loop with model elimination.
test(example_4_13_unmarked_cycle) :-
    basic_step(a or a,(not a) or (not a),a,p,not a,R1),
    assertion(R1 == ((not a) or a)),
    basic_step(R1,(not a) or (not a),a,p,not a,R2),
    assertion(R2 == ((not a) or (not a))),
    basic_step(R1,a or a,a,n,a,R3),
    assertion(R3 == (a or a)).

% Only one clause remains outside support, so that base is satisfiable.
test(example_4_13_marked_refutation,
     [forall(member(Side,[positive,negative]))]) :-
    ( Side == positive -> Premise = (not a) or (not a), Host = a or a
    ; Premise = a or a, Host = (not a) or (not a) ),
    refute_host([Premise],Host).

% Variables of both prepared premises are universal and renamed apart.
% A ground instance alone would be an insufficient test of this example.
test(example_4_14_first_order_refutation,
     [forall(member(Side,[positive,negative]))]) :-
    ( Side == positive ->
        Premise = all(Y,(not p(a)) or (not p(Y))),
        Host = all(X,p(a) or p(X))
    ; Premise = all(Y,p(a) or p(Y)),
      Host = all(X,(not p(a)) or (not p(X))) ),
    assertion(var(X)), assertion(var(Y)), assertion(X \== Y),
    refute_host([Premise],Host).

test(example_4_15_expansion_and_reduction) :-
    marked_step(a implies b,b implies c,b,p,R1),
    assertion(R1 == (a implies (b and c))),
    marked_step(R1,c implies d,c,p,R2),
    assertion(R2 == (a implies (b and (c and d)))),
    marked_step(R2,not d,d,p,R3),
    assertion(R3 == (not a)),
    marked_step(R3,a,a,n,R4),
    assertion(R4 == false).

test(example_4_15_search_from_displayed_host) :-
    refute_host([b implies c,c implies d,a,not d],a implies b).

test(example_4_16_ancestor_contraction) :-
    marked_step(b,b implies c,b,p,R1),
    assertion(R1 == (b and c)),
    raw_marked_step(R1,c implies ((not b) and d),c,p,R2),
    assertion(R2 == (b and (c and ((not b) and d)))),
    once(simplify(p,formula(g,review_host,R2),formula(_,_,Reduced))),
    assertion(Reduced == false).

test(example_4_16_search_from_displayed_host) :-
    refute_host([b implies c,c implies ((not b) and d)],b).

test(example_4_17_corrected_negative_context) :-
    H = a implies (b and (c implies d)),
    V = (e and a) implies c,
    marked_step(H,V,c,n,R),
    assertion(R == (a implies (b and ((c or (e and a)) implies d)))).

% A retained host occurrence identifies the branching point structurally.
% This checks the corresponding occurrence, not all identical atoms.
test(example_4_17_host_and_continuation_paths) :-
    H = a implies (b and (c implies d)),
    marked_step(H,(e and a) implies c,c,n,R),
    occurrence(formula(g,review_host,R),c,n,L), literal_path(L,Path),
    assertion(Path == [right(implies),right(and),left(implies),left(or)]),
    subformula_at_path(R,[right(implies),right(and),left(implies),right(or)],
                      p,Continuation,Polarity),
    assertion(Continuation == (e and a)), assertion(Polarity == n).

occurrence(FB,Atom,Sign,L) :-
    collect_literals([],and,p,FB,0,Literals),
    once((member(L,Literals),L=literal(Atom,Sign,_,_,_,_))).

basic_step(H,V,Atom,Sign,Residue,R) :-
    FH=formula(g,review_host,H), FV=formula(1,review_visitor,V),
    occurrence(FH,Atom,Sign,LH), opposite_polarity(Sign,OtherSign),
    occurrence(FV,Atom,OtherSign,LV),
    build_residue(FV,LV,[],formula(_,_,Residue)),
    basic_replacement(LH,Residue,Replacement), literal_path(LH,Path),
    replace_literal(H,Path,Replacement,R0), normalize_constants(R0,R).

raw_marked_step(H,V,Atom,Sign,R) :-
    FH=formula(g,review_host,H), FV=formula(1,review_visitor,V),
    occurrence(FH,Atom,Sign,LH), opposite_polarity(Sign,OtherSign),
    occurrence(FV,Atom,OtherSign,LV),
    build_residue(FV,LV,[],Residue),
    graft_into_host(FH,LH,Residue,formula(_,_,R)).

marked_step(H,V,Atom,Sign,R) :-
    setup_call_cleanup(
        (clear_base(review_visitor),insert_formula(V,review_visitor)),
        (FH=formula(g,review_host,H),
         occurrence(FH,Atom,Sign,LH), opposite_polarity(Sign,OtherSign),
         formula(1,review_visitor,Stored),
         occurrence(formula(1,review_visitor,Stored),Atom,OtherSign,LV),
         once(with_output_to(string(_),proof_step(FH,LH,LV,_,formula(_,_,R))))),
        clear_base(review_visitor)).

refute_host(Premises,Host) :-
    predicate_property(prove(_,_,_,_),imported_from(Core)),
    setup_call_cleanup(
        (reset_proof_state(chapter4_review),assert_premises(Core,Premises,1),
         build_base(chapter4_review)),
        (with_output_to(string(_),call_with_inference_limit(
             (start_refutation(not Host,chapter4_review,3) -> R=proved ; R=not_proved),
             3000000,State)),
         assertion(State \== inference_limit_exceeded), assertion(R == proved)),
        (retractall(Core:input_formula(_,chapter4_review,_)),
         clear_base(chapter4_review),clear_base(support))).

assert_premises(_,[],_).
assert_premises(Core,[F|Fs],N) :-
    assertz(Core:input_formula(N,chapter4_review,F)),
    N1 is N+1,assert_premises(Core,Fs,N1).

:- end_tests(msel_chapter4_review).

run_chapter4_tests :- run_tests(msel_chapter4_review).
