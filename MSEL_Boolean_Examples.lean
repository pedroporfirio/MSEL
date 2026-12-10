import MSEL_Simplification_Transport
import MSEL_Thesis_Target_Gap

namespace MSEL.Thesis.Full.Examples
open FirstOrder
abbrev A := Atom Unit Unit
def a : A := ⟨(), []⟩
def identity : Nat → Term Unit := Term.var

def onlyTrueConjunction (x : Source A) : Prop := x = .conj .verum .verum

/-- The exact V2 instance raised by the user is now a real source proof. -/
theorem V2_true_true : Full.Proof onlyTrueConjunction .verum := by
  apply Full.Proof.step (.simplify (.inside .hole (.V2 .verum)))
  intro x hx
  have h : x = Source.conj .verum .verum := by simpa [Path.fill] using hx
  subst x
  exact .given _ rfl

theorem V2_true_true_target : ScopedFOPlus.Derives
    (@TargetGap.Only Unit Unit) .verum := by
  exact .simplify (.basic (.andTrueRight .verum))
    (.given (.conj .verum .verum) rfl)

-- The old obstruction still holds for v9, while the extended target can
-- derive the result. Neither theorem is weakened or reinterpreted.
example : ¬ ScopedFO.Derives (@TargetGap.Only Unit Unit) .verum :=
  TargetGap.constant_simplification_not_derivable

theorem V2_sequence : Full.Deduction onlyTrueConjunction
    [Source.conj .verum .verum, Source.verum] := by
  refine Full.Deduction.step (Γ := onlyTrueConjunction)
    (ds := [Source.conj .verum .verum])
    (xs := [Source.conj .verum .verum]) (y := Source.verum) ?_ ?_ ?_
  · exact Full.Deduction.premise .nil _ rfl
  · exact .simplify (.inside .hole (.V2 .verum))
  · intro x hx
    right
    exact hx

-- Negative context: the source V2 is translated to a disjunctive NNF rewrite.
example (x : Source A) : Boolean.Rewrite
    ((Source.neg (.conj x .verum)).nnf true) ((Source.neg x).nnf true) :=
  simplification_simulation (.inside (.neg .hole) (.V2 x)) true

-- F4 inside an implication antecedent, with a mark in the preserved operand.
example : Simplifies
    (Source.impl (.impl (terminalMark 8 true a false) .falsum) (.lit true a))
    (Source.impl (.neg (terminalMark 8 true a false)) (.lit true a)) :=
  .inside (.implLeft .hole (.lit true a)) (.F4 _)

def host : Source A := .lit true a
def visitor : Source A := .disj (.conj (.lit false a) .verum) (.lit false a)
def inputs (x : Source A) := x = host ∨ x = visitor
def body0 : Source A := .disj (.conj (.lit false a) .verum) .falsum
def stage0 : Source A := .block 7 true a true body0
def stage1 : Source A := .block 7 true a true (.conj (.lit false a) .verum)
def stage2 : Source A := .block 7 true a true (.lit false a)
def stage3 : Source A := .block 7 true a true .falsum

theorem expansion : Full.Proof inputs stage0 := by
  apply Full.Proof.step (.inference (Rule.marked identity .hole
    (.disjRight (.conj (.lit false a) .verum) .hole) 7 true false a a
    rfl rfl (by trivial) (by trivial)
    (by simp [Source.ids, Path.fill])))
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · exact .given _ (Or.inl rfl)
  · exact .given _ (Or.inr rfl)

theorem simplify_once {Γ : Source A → Prop} {x y : Source A}
    (h : Full.Proof Γ x) (r : Simplifies x y) : Full.Proof Γ y := by
  apply Full.Proof.step (.simplify r)
  intro z hz
  have he : z = x := by simpa using hz
  subst z
  exact h

theorem first_simplification : Full.Proof inputs stage1 :=
  simplify_once expansion (.inside (.body 7 true a true .hole) (.F1 _))

theorem second_simplification : Full.Proof inputs stage2 :=
  simplify_once first_simplification (.inside (.body 7 true a true .hole) (.V2 _))

theorem contraction : Full.Proof inputs stage3 := by
  apply Full.Proof.step (.inference
    (Rule.contract identity .hole .hole 7 true false a a rfl rfl))
  intro x hx
  have he : x = stage2 := by simpa [stage2, Path.markedInsert, Path.fill, Path.polarity] using hx
  subst x
  exact second_simplification

/-- Expansion; F1; V2; contraction; reduction, all in one checked proof. -/
theorem mixed_refutation : Full.Proof inputs .falsum := by
  apply Full.Proof.step (.inference (Rule.reduce .hole 7 true a))
  intro x hx
  have he : x = stage3 := by simpa [stage3, Path.markedInsert, Path.fill, Path.polarity] using hx
  subst x
  exact contraction

theorem mixed_refutation_simulates :
    ScopedFOPlus.Derives (Premises inputs) .falsum := proof_simulation mixed_refutation

theorem scopes_after_V2 :
    (Boolean.traces (stage2.nnf true)).Sublist (Boolean.traces (stage1.nnf true)) :=
  simplification_preserves_scopes (.inside (.body 7 true a true .hole) (.V2 _)) true

-- A discarded marked branch contributes no surviving ancestry. The other
-- branch keeps ancestor 2, never ancestor 1 from its eliminated sibling.
def siblingSource : Source A := .disj
    (.conj (terminalMark 1 true a true) .falsum)
    (.block 2 false a true (.lit true a))
def siblingTarget : Source A := .disj .falsum (.block 2 false a true (.lit true a))

theorem discarded_sibling : Simplifies siblingSource siblingTarget :=
  .inside (.disjLeft .hole (.block 2 false a true (.lit true a))) (.F2 _)

theorem surviving_sibling_traces : Boolean.traces (siblingTarget.nnf true) =
    [([], .ancestor 2 false a), ([(2,false,a)], .atom true a)] := rfl

def variableSource : Source A := .lit true ⟨(), [.var 0]⟩

-- A genuine, non-vacuous fresh-copy witness: variable 0 is moved to 1,
-- apart from the active variable set [0]. The copied formula is obtained by
-- the same uniform substitution used in the semantic soundness theorem.
theorem shifted_copy : Full.Step [variableSource]
    (substitute (fun n => .var (n+1)) variableSource) := by
  apply Full.Step.freshCopy variableSource (fun n => n+1)
    (fun _ _ h => Nat.add_right_cancel h) [0]
  intro n hn
  simp [variableSource, Variables.source, Variables.atom, Variables.term] at hn
  subst n
  simp

end MSEL.Thesis.Full.Examples
