import MSEL_Instance_Proof_Invariant
import MSEL_MGU_Checked_Proofs
namespace MSEL.Thesis.MGUReflection
universe u v
open FirstOrder Reflection Lifting InstanceReflection

theorem fresh_copy_derivable {Func : Type u} {Pred : Type v}
    {Γ : Source (Atom Func Pred) → Prop} {x : Source (Atom Func Pred)}
    (h : MGU.Proof Γ x) (avoid : List Nat) :
    MGU.Proof Γ (substitute (shift (bound avoid + 1)) x) :=
  .freshCopy x (fun n => n + (bound avoid + 1))
    (by intro a b he; exact Nat.add_right_cancel he) avoid (fun n _ => shift_fresh avoid n) h

abbrev P {Func : Type u} {Pred : Type v} (Γ : Source (Atom Func Pred) → Prop)
    (f : ScopedFormula (Atom Func Pred)) := MGU.Proof Γ (embed f)

def Schematic {Func : Type u} {Pred : Type v} (Γ : Source (Atom Func Pred) → Prop)
    (f : ScopedFormula (Atom Func Pred)) : Prop :=
  ∃ schema sigma, P Γ schema ∧ ScopedFO.subst sigma schema = f

theorem schematic_of_proof {Func : Type u} {Pred : Type v}
    {Γ : Source (Atom Func Pred) → Prop} {f} (h : P Γ f) : Schematic Γ f :=
  ⟨f,Term.var,h,Clausal.scoped_subst_identity f⟩

theorem fresh_schema {Func : Type u} {Pred : Type v}
    {Γ : Source (Atom Func Pred) → Prop} (host visitor : ScopedFormula (Atom Func Pred))
    (tau : Nat → Term Func) (h : P Γ visitor) :
    ∃ fresh rho, P Γ fresh ∧ Apart (embed host) (embed fresh) ∧
      ScopedFO.subst rho fresh = ScopedFO.subst tau visitor := by
  let offset := bound (Variables.source (embed host)) + 1
  let fresh := ScopedFO.subst (shift offset) visitor
  have hp : P Γ fresh := by
    have out := fresh_copy_derivable h (Variables.source (embed host))
    simpa only [P,fresh,ScopedFO.subst,embed_map,substitute] using out
  have apart : Apart (embed host) (embed fresh) := by
    have ha := shift_apart (embed visitor) (embed host)
    have ha' : Apart (embed fresh) (embed host) := by
      simpa only [fresh,ScopedFO.subst,embed_map,substitute,offset] using ha
    intro n hn hother
    exact ha' n hother hn
  refine ⟨fresh,recoverShift offset tau,hp,apart,?_⟩
  rw [show fresh = ScopedFO.subst (shift offset) visitor from rfl,
    scoped_compose,recover_shift_composition]

-- Boolean rewrites are reconstructed as actual source simplifications.
theorem boolean_context_derivable {Func : Type u} {Pred : Type v}
    {Γ : Source (Atom Func Pred) → Prop} {x y}
    (r : Boolean.Rewrite x y) (c : ScopedContext (Atom Func Pred))
    (h : P Γ (c.fill x)) : P Γ (c.fill y) := by
  induction r generalizing c with
  | basic r =>
      have sr := Simplifies.inside (path c) (Reflection.SourceDerives.constant_rule_reflect r)
      have out := MGU.Proof.simplify sr (by
        simpa only [P,embed_fill] using h)
      simpa only [P,embed_fill] using out
  | refl x => exact h
  | context d r ih =>
      have out := ih (Clausal.composeContext c d)
        (by simpa only [Clausal.fill_compose] using h)
      simpa only [Clausal.fill_compose] using out
  | trans r t ihr iht => exact iht c (ihr c h)

theorem boolean_schematic {Func : Type u} {Pred : Type v}
    {Γ : Source (Atom Func Pred) → Prop} {x y}
    (r : Boolean.Rewrite x y) (h : Schematic Γ x) : Schematic Γ y := by
  obtain ⟨f,sigma,hp,he⟩ := h
  obtain ⟨g,rg,hg⟩ := boolean_rewrite_pullback (Atom.subst sigma) r f he
  exact ⟨g,sigma,boolean_context_derivable rg .hole hp,hg⟩


end MSEL.Thesis.MGUReflection
