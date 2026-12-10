import MSEL_MGU_Local_Lifting
namespace MSEL.Thesis.MGU
universe u v
open FirstOrder Lifting

/-- The thesis's MGU requirement is checked at EVERY unifying inference.
This is a restriction of the existing source proof relation, not an additional
rule that makes completeness automatic. Forgetting the checks yields Full.Proof. -/
inductive Proof {Func : Type u} {Pred : Type v}
    (Γ : Source (Atom Func Pred) → Prop) : Source (Atom Func Pred) → Prop where
  | given (x) : Γ x → Proof Γ x
  | unmarked (mu : Nat → Term Func) (h v : Path (Atom Func Pred))
      (s t : Bool) (a b : Atom Func Pred)
      (comp : v.effectiveSign t = !(h.effectiveSign s)) (mgu : MostGeneral mu a b) :
      Proof Γ (h.fill (.lit s a)) → Proof Γ (v.fill (.lit t b)) →
      Proof Γ (substitute mu (h.insert (v.insert .falsum)))
  | marked (mu : Nat → Term Func) (h v : Path (Atom Func Pred))
      (id : Nat) (s t : Bool) (a b : Atom Func Pred)
      (comp : v.effectiveSign t = !(h.effectiveSign s)) (mgu : MostGeneral mu a b)
      (ho : (h.fill (.lit s a)).Oriented true) (vo : (v.fill (.lit t b)).Oriented true)
      (fresh : id ∉ ((h.fill (.lit s a)).ids ++ (v.fill (.lit t b)).ids)) :
      Proof Γ (h.fill (.lit s a)) → Proof Γ (v.fill (.lit t b)) →
      Proof Γ (substitute mu (h.markedInsert id s a (v.insert .falsum)))
  | contract (mu : Nat → Term Func) (outer within : Path (Atom Func Pred))
      (id : Nat) (s t : Bool) (a b : Atom Func Pred)
      (comp : within.effectiveSign t = !(outer.effectiveSign s)) (mgu : MostGeneral mu a b) :
      Proof Γ (outer.markedInsert id s a (within.fill (.lit t b))) →
      Proof Γ (substitute mu (outer.markedInsert id s a (within.insert .falsum)))
  | reduce (outer : Path (Atom Func Pred)) (id : Nat) (s : Bool) (a : Atom Func Pred) :
      Proof Γ (outer.markedInsert id s a .falsum) → Proof Γ (outer.insert .falsum)
  | simplify {x y} : Simplifies x y → Proof Γ x → Proof Γ y
  | freshCopy (x : Source (Atom Func Pred)) (renameVar : Nat → Nat)
      (injective : Function.Injective renameVar) (avoid : List Nat)
      (fresh : ∀ n, n ∈ Variables.source x → renameVar n ∉ avoid) :
      Proof Γ x → Proof Γ (substitute (fun n => .var (renameVar n)) x)

theorem unary_rule {Func : Type u} {Pred : Type v} {Γ : Source (Atom Func Pred) → Prop}
    {x y} (r : Rule [x] y) (h : Full.Proof Γ x) : Full.Proof Γ y := by
  apply Full.Proof.step (Full.Step.inference r)
  intro f hf
  simp only [List.mem_singleton] at hf
  subst f
  exact h

theorem Proof.forget {Func : Type u} {Pred : Type v} {Γ : Source (Atom Func Pred) → Prop}
    {x} (h : Proof Γ x) : Full.Proof Γ x := by
  induction h with
  | given x hx => exact .given x hx
  | unmarked mu h v s t a b comp mgu hh hv ihh ihv =>
      exact binary_rule_derivable (.unmarked mu h v s t a b comp mgu.1) ihh ihv
  | marked mu h v id s t a b comp mgu ho vo fresh hh hv ihh ihv =>
      exact binary_rule_derivable (.marked mu h v id s t a b comp mgu.1 ho vo fresh) ihh ihv
  | contract mu outer within id s t a b comp mgu h ih =>
      exact unary_rule (.contract mu outer within id s t a b comp mgu.1) ih
  | reduce outer id s a h ih => exact unary_rule (.reduce outer id s a) ih
  | simplify r h ih =>
      exact .step (.simplify r) (by intro f hf; simp only [List.mem_singleton] at hf; subst f; exact ih)
  | freshCopy x renameVar injective avoid fresh h ih =>
      exact .step (.freshCopy x renameVar injective avoid fresh)
        (by intro f hf; simp only [List.mem_singleton] at hf; subst f; exact ih)

/-- General unification theorem still to be supplied by a verified library
or algorithm. This condition speaks only about atoms and substitutions. -/
def Existence (Func : Type u) (Pred : Type v) : Prop :=
  ∀ a b : Atom Func Pred,
    (∃ sigma : Nat → Term Func, Atom.subst sigma a = Atom.subst sigma b) →
    ∃ mu, MostGeneral mu a b

end MSEL.Thesis.MGU
