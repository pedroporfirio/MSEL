% Test execution infrastructure; not part of the core.
:- if(\+ current_predicate(prove/4)).
:- ensure_loaded('../msel.pl').
:- endif.

run_case(QuantifiedFormula,B,UsageLimit,InferenceLimit,Outcome) :-
    catch(
        with_output_to(string(_Trace),
            call_with_inference_limit(prove(QuantifiedFormula,B,UsageLimit,R),InferenceLimit,Status)),
        Error,
        Status = execution_error(Error)),
    ( Status == inference_limit_exceeded -> Outcome = inference_limit_reached
    ; Status = execution_error(E) -> Outcome = execution_error(E)
    ; Outcome = R
    ).
