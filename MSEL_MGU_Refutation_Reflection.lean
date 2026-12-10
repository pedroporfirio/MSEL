import MSEL_Instance_Refutation_Reflection
import MSEL_MGU_Expansion_Reflection
namespace MSEL.Thesis.MGUReflection
universe u v
open FirstOrder Reflection Lifting InstanceReflection

theorem contraction_schematic {Func : Type u} {Pred : Type v}
    (existence : MGU.Existence Func Pred) {Γ : Source (Atom Func Pred) → Prop}
    (c d : ScopedContext (Atom Func Pred)) (id : Nat) (s : Bool) (a b : Atom Func Pred)
    (same : a = b)
    (h : Schematic Γ (c.fill (.mark id s a (d.fill (.lit (!s) b))))) :
    Schematic Γ (c.fill (.mark id s a (d.fill .falsum))) := by
  obtain ⟨f,sigma,hp,he⟩ := h
  obtain ⟨c0,block,rfl,hc,hblock⟩ := fill_pullback (Atom.subst sigma) c f _ he
  obtain ⟨a0,body,rfl,ha,hbody⟩ := mark_pullback (Atom.subst sigma) block id s a _ hblock
  obtain ⟨d0,b0,rfl,hd,hb⟩ := selected_pullback (Atom.subst sigma) d body (!s) b hbody
  have unified : Atom.subst sigma a0 = Atom.subst sigma b0 := ha.trans (same.trans hb.symm)
  have src : MGU.Proof Γ ((path c0).markedInsert id s a0 ((path d0).fill (.lit (!s) b0))) := by
    simpa only [P,embed_fill,embed,Path.markedInsert,path_polarity] using hp
  obtain ⟨mu,mgu⟩ := existence a0 b0 ⟨sigma,unified⟩
  obtain ⟨delta,rule,output⟩ := contraction_mgu_lifting (path c0) (path d0) id s (!s) a0 b0
    sigma mu (by simp) unified mgu
  let schema := ScopedFO.subst mu (c0.fill (.mark id s a0 (d0.fill .falsum)))
  have hs : substitute mu ((path c0).markedInsert id s a0 ((path d0).insert .falsum)) = embed schema := by
    rw [← embed.eq_2,path_insert,path_markedInsert]
    exact source_subst_embed _ _
  have proof := MGU.Proof.contract mu (path c0) (path d0) id s (!s) a0 b0 (by simp) mgu src
  refine ⟨schema,delta,?_,?_⟩
  · simpa only [P,hs] using proof
  · rw [hs] at output
    unfold pathSubst at output
    rw [← path_map,← path_map,hc,hd,ha] at output
    have target : (path c).markedInsert id s a ((path d).insert .falsum) =
        embed (c.fill (.mark id s a (d.fill .falsum))) := by
      simp only [← embed.eq_2,path_insert,path_markedInsert]
    rw [target] at output
    simpa only [nnf_substitute,embed_nnf] using congrArg (fun x => x.nnf true) output

theorem reduction_schematic {Func : Type u} {Pred : Type v}
    {Γ : Source (Atom Func Pred) → Prop}
    (c : ScopedContext (Atom Func Pred)) (id : Nat) (s : Bool) (a : Atom Func Pred)
    (h : Schematic Γ (c.fill (.mark id s a .falsum))) : Schematic Γ (c.fill .falsum) := by
  obtain ⟨f,sigma,hp,he⟩ := h
  obtain ⟨c0,block,rfl,hc,hblock⟩ := fill_pullback (Atom.subst sigma) c f _ he
  obtain ⟨a0,body,rfl,ha,hbody⟩ := mark_pullback (Atom.subst sigma) block id s a _ hblock
  have hfalse := false_pullback (Atom.subst sigma) body hbody
  subst body
  have src : MGU.Proof Γ ((path c0).markedInsert id s a0 .falsum) := by
    simpa only [P,← embed.eq_2,path_markedInsert] using hp
  have out := MGU.Proof.reduce (path c0) id s a0 src
  refine ⟨c0.fill .falsum,sigma,?_,?_⟩
  · simpa only [P,← embed.eq_2,path_insert] using out
  · simp only [ScopedFO.subst,ScopedContext.map_fill,ScopedFormula.mapAtoms,hc]

/-- Global proof lifting with MGU evidence at every unifying inference.
The ONLY external hypothesis concerns ordinary first-order unification. -/
theorem derives_schematic {Func : Type u} {Pred : Type v}
    (existence : MGU.Existence Func Pred)
    {Γ : Source (Atom Func Pred) → Prop} {B : ScopedFormula (Atom Func Pred) → Prop}
    (premises : ∀ f, B f → Schematic Γ f) {f} (h : ScopedFOPlus.Derives B f) :
    Schematic Γ f := by
  induction h with
  | given f hf => exact premises f hf
  | instantiate theta f h ih =>
      obtain ⟨schema,sigma,hp,he⟩ := ih
      exact ⟨schema,compose theta sigma,hp,by rw [← scoped_compose,he]⟩
  | unmarked theta c d s a b unifies hh hv ihh ihv =>
      exact unmarked_schematic existence theta c d s a b unifies ihh ihv
  | marked theta id c d s a b unifies fresh hh hv ihh ihv =>
      exact marked_schematic existence theta id c d s a b unifies fresh ihh ihv
  | contract theta c d id s a b unifies h ih =>
      have hi : Schematic Γ ((c.mapAtoms (Atom.subst theta)).fill
          (.mark id s (Atom.subst theta a) ((d.mapAtoms (Atom.subst theta)).fill
            (.lit (!s) (Atom.subst theta b))))) := by
        simpa only [ScopedFO.subst,ScopedContext.map_fill,ScopedFormula.mapAtoms] using ih
      have out := contraction_schematic existence (c.mapAtoms (Atom.subst theta))
        (d.mapAtoms (Atom.subst theta)) id s (Atom.subst theta a) (Atom.subst theta b) unifies hi
      simpa only [ScopedFO.subst,ScopedContext.map_fill,ScopedFormula.mapAtoms] using out
  | reduce c id s a h ih => exact reduction_schematic c id s a ih
  | simplify r h ih => exact boolean_schematic r ih

/-- Refutations from syntactic instances are reconstructed in the stricter
source relation, which requires certified MGUs. Correspondence is PROVED. -/
theorem instance_refutation_reflects {Func : Type u} {Pred : Type v}
    (existence : MGU.Existence Func Pred) (Γ : Source (Atom Func Pred) → Prop)
    (h : ScopedFOPlus.Derives (Instances Γ) .falsum) : MGU.Proof Γ .falsum := by
  have invariant := derives_schematic existence (Γ := Γ) (B := Instances Γ) (by
    rintro f ⟨schema,sigma,hp,he⟩
    exact ⟨schema,sigma,MGU.Proof.given _ hp,he⟩) h
  obtain ⟨schema,sigma,hp,he⟩ := invariant
  have hf := false_pullback (Atom.subst sigma) schema he
  subst schema
  exact hp

end MSEL.Thesis.MGUReflection

