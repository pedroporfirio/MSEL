import MSEL_Instance_Boolean_Pullback
import MSEL_Global_Unification
namespace MSEL.Thesis.InstanceReflection
universe u v w
open FirstOrder Reflection Lifting

theorem formula_map_compose {A : Type u} {B : Type v} {C : Type w}
    (m : A → B) (n : B → C) (f : ScopedFormula A) :
    ScopedFormula.mapAtoms n (ScopedFormula.mapAtoms m f) =
      ScopedFormula.mapAtoms (fun a => n (m a)) f := by
  induction f <;> simp_all [ScopedFormula.mapAtoms]

theorem context_map_compose {A : Type u} {B : Type v} {C : Type w}
    (m : A → B) (n : B → C) (c : ScopedContext A) :
    ScopedContext.mapAtoms n (ScopedContext.mapAtoms m c) =
      ScopedContext.mapAtoms (fun a => n (m a)) c := by
  induction c <;> simp_all [ScopedContext.mapAtoms,formula_map_compose]

theorem context_compose {Func : Type u} {Pred : Type v}
    (tau sigma : Nat → Term Func) (c : ScopedContext (Atom Func Pred)) :
    (c.mapAtoms (Atom.subst sigma)).mapAtoms (Atom.subst tau) =
      c.mapAtoms (Atom.subst (compose tau sigma)) := by
  rw [context_map_compose]
  have he : (fun a : Atom Func Pred => Atom.subst tau (Atom.subst sigma a)) =
      Atom.subst (compose tau sigma) := funext (atom_compose tau sigma)
  rw [he]

theorem mapped_path_compose {Func : Type u} {Pred : Type v}
    (theta sigma : Nat → Term Func) (original current : ScopedContext (Atom Func Pred))
    (h : original.mapAtoms (Atom.subst sigma) = current) :
    pathSubst (compose theta sigma) (path original) = path (current.mapAtoms (Atom.subst theta)) := by
  unfold pathSubst
  rw [← path_map, ← context_compose, h]

abbrev P {Func : Type u} {Pred : Type v} (Γ : Source (Atom Func Pred) → Prop)
    (f : ScopedFormula (Atom Func Pred)) := Full.Proof Γ (embed f)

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
      have out := Full.Proof.step (Full.Step.simplify sr) (by
        intro f hf
        simp only [List.mem_singleton] at hf
        subst f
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

end MSEL.Thesis.InstanceReflection
