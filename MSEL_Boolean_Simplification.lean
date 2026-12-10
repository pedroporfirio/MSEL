import MSEL_Thesis_Correspondence

/-!
The ten Boolean constant rules printed in Chapter 4, PDF page 43, together
with their four symmetric conjunction/disjunction forms (v13 correction).
Source rules are stated in the original syntax, independently of their NNF
images. Target rewrites are explicit finite syntactic rewrites, not arbitrary
semantic equivalences. No old source module or v9 calculus is changed.
-/
namespace MSEL.Boolean
universe u

inductive NNFRule {A : Type u} : ScopedFormula A → ScopedFormula A → Prop where
  | andTrueRight (x) : NNFRule (.conj x .verum) x
  | andTrueLeft (x) : NNFRule (.conj .verum x) x
  | andFalseRight (x) : NNFRule (.conj x .falsum) .falsum
  | andFalseLeft (x) : NNFRule (.conj .falsum x) .falsum
  | orFalseRight (x) : NNFRule (.disj x .falsum) x
  | orFalseLeft (x) : NNFRule (.disj .falsum x) x
  | orTrueRight (x) : NNFRule (.disj x .verum) .verum
  | orTrueLeft (x) : NNFRule (.disj .verum x) .verum

inductive Rewrite {A : Type u} : ScopedFormula A → ScopedFormula A → Prop where
  | basic {x y} : NNFRule x y → Rewrite x y
  | refl (x) : Rewrite x x
  | context (c : ScopedContext A) {x y} : Rewrite x y → Rewrite (c.fill x) (c.fill y)
  | trans {x y z} : Rewrite x y → Rewrite y z → Rewrite x z

theorem nnf_rule_equiv {A : Type u} (ρ : A → Prop) {x y : ScopedFormula A}
    (r : NNFRule x y) : ScopedFormula.eval ρ x ↔ ScopedFormula.eval ρ y := by
  cases r <;> simp [ScopedFormula.eval, ScopedFormula.erase, Formula.eval]

theorem context_equiv {A : Type u} (ρ : A → Prop) (c : ScopedContext A)
    {x y : ScopedFormula A} (h : ScopedFormula.eval ρ x ↔ ScopedFormula.eval ρ y) :
    ScopedFormula.eval ρ (c.fill x) ↔ ScopedFormula.eval ρ (c.fill y) := by
  constructor
  · have hm := Context.monotone ρ c.erase x.erase y.erase h.mp
    simpa only [ScopedFormula.eval, ScopedContext.erase_fill] using hm
  · have hm := Context.monotone ρ c.erase y.erase x.erase h.mpr
    simpa only [ScopedFormula.eval, ScopedContext.erase_fill] using hm

theorem rewrite_equiv {A : Type u} (ρ : A → Prop) {x y : ScopedFormula A}
    (r : Rewrite x y) : ScopedFormula.eval ρ x ↔ ScopedFormula.eval ρ y := by
  induction r with
  | basic r => exact nnf_rule_equiv ρ r
  | refl x => exact Iff.rfl
  | context c r ih => exact context_equiv ρ c ih
  | trans r s ihr ihs => exact ihr.trans ihs

/-- A complete observation identifies an atom or ancestor and its exact chain
of enclosing ancestors, including their IDs, signs and atoms. -/
inductive Node (A : Type u) where
  | atom : Bool → A → Node A
  | ancestor : Nat → Bool → A → Node A

abbrev Trace (A : Type u) := List (Nat × Bool × A) × Node A

def push {A : Type u} (m : Nat × Bool × A) (t : Trace A) : Trace A :=
  (m :: t.1, t.2)

def traces {A : Type u} : ScopedFormula A → List (Trace A)
  | .lit s a => [([], .atom s a)]
  | .falsum | .verum => []
  | .conj x y | .disj x y => traces x ++ traces y
  | .mark id s a body => ([], .ancestor id s a) :: (traces body).map (push (id,s,a))

theorem nnf_rule_traces {A : Type u} {x y : ScopedFormula A} (r : NNFRule x y) :
    (traces y).Sublist (traces x) := by
  cases r <;> simp [traces]

theorem context_traces {A : Type u} (c : ScopedContext A)
    {x y : ScopedFormula A} (h : (traces y).Sublist (traces x)) :
    (traces (c.fill y)).Sublist (traces (c.fill x)) := by
  induction c with
  | hole => exact h
  | conjLeft c z ih => exact ih.append (List.Sublist.refl _)
  | conjRight z c ih => exact (List.Sublist.refl _).append ih
  | disjLeft c z ih => exact ih.append (List.Sublist.refl _)
  | disjRight z c ih => exact (List.Sublist.refl _).append ih
  | markBody id s a c ih => exact (ih.map (push (id,s,a))).cons_cons _

/-- Boolean simplification may discard dead branches. Every surviving atom
and mark keeps its full ancestor chain. In particular it cannot acquire an
ancestor from a sibling branch or escape the continuation of a surviving mark.
No global uniqueness assumption on IDs is needed for this statement. -/
theorem rewrite_preserves_scopes {A : Type u} {x y : ScopedFormula A}
    (r : Rewrite x y) : (traces y).Sublist (traces x) := by
  induction r with
  | basic r => exact nnf_rule_traces r
  | refl x => exact List.Sublist.refl _
  | context c r ih => exact context_traces c ih
  | trans r s ihr ihs => exact ihs.trans ihr

end MSEL.Boolean

namespace MSEL.Thesis
universe u v

namespace Variables
def term {Func : Type u} : FirstOrder.Term Func → List Nat
  | .var n => [n]
  | .app _ args => args.flatMap term

def atom {Func : Type u} {Pred : Type v} (a : FirstOrder.Atom Func Pred) : List Nat :=
  a.args.flatMap term

/-- Variables in the entire annotated state, including ancestral metadata. -/
def source {Func : Type u} {Pred : Type v} : Source (FirstOrder.Atom Func Pred) → List Nat
  | .lit _ a => atom a
  | .falsum | .verum => []
  | .conj x y | .disj x y | .impl x y => source x ++ source y
  | .neg x => source x
  | .block _ _ a _ x => atom a ++ source x
end Variables

/-- F1–F5 and V1–V5, with explicit symmetric forms for the commutative
connectives. The four left forms make the classical convention operational;
they do not add a new mathematical inference principle.
No condition of semantic equivalence or target derivability occurs here. -/
inductive ConstantRule {A : Type u} : Source A → Source A → Prop where
  | F1 (x) : ConstantRule (.disj x .falsum) x
  | F2 (x) : ConstantRule (.conj x .falsum) .falsum
  | F3 (x) : ConstantRule (.impl .falsum x) .verum
  | F4 (x) : ConstantRule (.impl x .falsum) (.neg x)
  | F5 : ConstantRule (.neg .falsum) .verum
  | V1 (x) : ConstantRule (.disj x .verum) .verum
  | V2 (x) : ConstantRule (.conj x .verum) x
  | V3 (x) : ConstantRule (.impl .verum x) x
  | V4 (x) : ConstantRule (.impl x .verum) .verum
  | V5 : ConstantRule (.neg .verum) .falsum
  | F1_left (x) : ConstantRule (.disj .falsum x) x
  | F2_left (x) : ConstantRule (.conj .falsum x) .falsum
  | V1_left (x) : ConstantRule (.disj .verum x) .verum
  | V2_left (x) : ConstantRule (.conj .verum x) x

theorem source_conj_comm {A : Type u} (ρ : A → Prop) (x y : Source A) :
    RawFormula.eval ρ (Source.conj x y).erase ↔
      RawFormula.eval ρ (Source.conj y x).erase := and_comm

theorem source_disj_comm {A : Type u} (ρ : A → Prop) (x y : Source A) :
    RawFormula.eval ρ (Source.disj x y).erase ↔
      RawFormula.eval ρ (Source.disj y x).erase := or_comm

inductive Simplifies {A : Type u} : Source A → Source A → Prop where
  | inside (c : Path A) {x y} : ConstantRule x y → Simplifies (c.fill x) (c.fill y)

/-- NNF images are computed for BOTH polarities; F5 and V5 can become
reflexive equalities rather than proper rewrites. -/
theorem constant_rule_simulation {A : Type u} {x y : Source A}
    (r : ConstantRule x y) (p : Bool) : Boolean.Rewrite (x.nnf p) (y.nnf p) := by
  cases r <;> cases p <;> simp only [Source.nnf, Bool.not_false, Bool.not_true] <;>
    first
    | exact .refl _
    | exact .basic (.andTrueRight _)
    | exact .basic (.andTrueLeft _)
    | exact .basic (.andFalseRight _)
    | exact .basic (.andFalseLeft _)
    | exact .basic (.orFalseRight _)
    | exact .basic (.orFalseLeft _)
    | exact .basic (.orTrueRight _)
    | exact .basic (.orTrueLeft _)

theorem simplification_simulation {A : Type u} {x y : Source A}
    (r : Simplifies x y) (p : Bool) : Boolean.Rewrite (x.nnf p) (y.nnf p) := by
  cases r with
  | inside c r =>
      rw [Path.nnf_fill, Path.nnf_fill]
      exact .context (c.nnf p) (constant_rule_simulation r (c.polarity p))

theorem simplification_equiv {A : Type u} (ρ : A → Prop) {x y : Source A}
    (r : Simplifies x y) : RawFormula.eval ρ x.erase ↔ RawFormula.eval ρ y.erase := by
  have ht := Boolean.rewrite_equiv ρ (simplification_simulation r true)
  change Formula.eval ρ (ScopedFormula.erase (x.nnf true)) ↔
    Formula.eval ρ (ScopedFormula.erase (y.nnf true)) at ht
  rw [Source.erase_nnf, Source.erase_nnf] at ht
  exact (RawFormula.nnf_correct ρ x.erase).1.symm.trans
    (ht.trans (RawFormula.nnf_correct ρ y.erase).1)

theorem constant_rule_oriented {A : Type u} {x y : Source A}
    (r : ConstantRule x y) (p : Bool) (h : x.Oriented p) : y.Oriented p := by
  cases r <;> simp_all [Source.Oriented]

theorem simplification_oriented {A : Type u} {x y : Source A}
    (r : Simplifies x y) (p : Bool) (h : x.Oriented p) : y.Oriented p := by
  cases r with
  | inside c r =>
      have hh := (Path.oriented_fill c _ p).mp h
      exact (Path.oriented_fill c _ p).mpr
        ⟨hh.1, constant_rule_oriented r (c.polarity p) hh.2⟩

theorem simplification_preserves_scopes {A : Type u} {x y : Source A}
    (r : Simplifies x y) (p : Bool) :
    (Boolean.traces (y.nnf p)).Sublist (Boolean.traces (x.nnf p)) :=
  Boolean.rewrite_preserves_scopes (simplification_simulation r p)

end MSEL.Thesis
