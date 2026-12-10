import MSEL_Instance_Proof_Invariant
namespace MSEL.Thesis.InstanceReflection
universe u v
open FirstOrder Reflection Lifting

theorem unmarked_schematic {Func : Type u} {Pred : Type v}
    {Γ : Source (Atom Func Pred) → Prop}
    (theta : Nat → Term Func) (c d : ScopedContext (Atom Func Pred))
    (s : Bool) (a b : Atom Func Pred) (unifies : Atom.subst theta a = Atom.subst theta b)
    (hh : Schematic Γ (c.fill (.lit s a))) (hv : Schematic Γ (d.fill (.lit (!s) b))) :
    Schematic Γ (ScopedFO.subst theta (c.fill (d.fill .falsum))) := by
  obtain ⟨f,sigma,hf,he⟩ := hh
  obtain ⟨visitor,tau,hvisitor,hve⟩ := hv
  obtain ⟨g,rho,hg,apart,hge⟩ := fresh_schema f visitor tau hvisitor
  have hgi := hge.trans hve
  obtain ⟨c0,a0,rfl,hc,ha⟩ := selected_pullback (Atom.subst sigma) c f s a he
  obtain ⟨d0,b0,rfl,hd,hb⟩ := selected_pullback (Atom.subst rho) d g (!s) b hgi
  have connected : Atom.subst (compose theta sigma) a0 = Atom.subst (compose theta rho) b0 := by
    simpa only [← atom_compose,ha,hb] using unifies
  have ap : Apart ((path c0).fill (.lit s a0)) ((path d0).fill (.lit (!s) b0)) := by
    simpa only [embed_fill,embed] using apart
  have hp : Full.Proof Γ ((path c0).fill (.lit s a0)) := by
    simpa only [P,embed_fill,embed] using hf
  have vp : Full.Proof Γ ((path d0).fill (.lit (!s) b0)) := by
    simpa only [P,embed_fill,embed] using hg
  have out := unmarked_instance_derivable (path c0) (path d0) s (!s) a0 b0
    (compose theta sigma) (compose theta rho) ap (by simp) connected hp vp
  rw [mapped_path_compose theta sigma c0 c hc,mapped_path_compose theta rho d0 d hd] at out
  apply schematic_of_proof
  simpa only [P,ScopedFO.subst,ScopedContext.map_fill,ScopedFormula.mapAtoms,
    ← embed.eq_2,path_insert] using out

theorem marked_schematic {Func : Type u} {Pred : Type v}
    {Γ : Source (Atom Func Pred) → Prop}
    (theta : Nat → Term Func) (id : Nat) (c d : ScopedContext (Atom Func Pred))
    (s : Bool) (a b : Atom Func Pred) (unifies : Atom.subst theta a = Atom.subst theta b)
    (fresh : id ∉ (ScopedFormula.ids (c.fill (.lit s a)) ++ ScopedFormula.ids (d.fill (.lit (!s) b))))
    (hh : Schematic Γ (c.fill (.lit s a))) (hv : Schematic Γ (d.fill (.lit (!s) b))) :
    Schematic Γ (ScopedFO.subst theta (c.fill (.mark id s a (d.fill .falsum)))) := by
  obtain ⟨f,sigma,hf,he⟩ := hh
  obtain ⟨visitor,tau,hvisitor,hve⟩ := hv
  obtain ⟨g,rho,hg,apart,hge⟩ := fresh_schema f visitor tau hvisitor
  have hgi := hge.trans hve
  obtain ⟨c0,a0,rfl,hc,ha⟩ := selected_pullback (Atom.subst sigma) c f s a he
  obtain ⟨d0,b0,rfl,hd,hb⟩ := selected_pullback (Atom.subst rho) d g (!s) b hgi
  have connected : Atom.subst (compose theta sigma) a0 = Atom.subst (compose theta rho) b0 := by
    simpa only [← atom_compose,ha,hb] using unifies
  have ap : Apart ((path c0).fill (.lit s a0)) ((path d0).fill (.lit (!s) b0)) := by
    simpa only [embed_fill,embed] using apart
  have hp : Full.Proof Γ ((path c0).fill (.lit s a0)) := by
    simpa only [P,embed_fill,embed] using hf
  have vp : Full.Proof Γ ((path d0).fill (.lit (!s) b0)) := by
    simpa only [P,embed_fill,embed] using hg
  have idsH : (c0.fill (.lit s a0)).ids = (c.fill (.lit s a)).ids := by
    simpa only [ScopedFO.subst,ScopedFormula.ids_mapAtoms] using congrArg ScopedFormula.ids he
  have idsV : (d0.fill (.lit (!s) b0)).ids = (d.fill (.lit (!s) b)).ids := by
    simpa only [ScopedFO.subst,ScopedFormula.ids_mapAtoms] using congrArg ScopedFormula.ids hgi
  have srcIdsH : ((path c0).fill (.lit s a0)).ids = (c.fill (.lit s a)).ids := by
    simpa only [embed_fill,embed] using (embed_ids (c0.fill (.lit s a0))).trans idsH
  have srcIdsV : ((path d0).fill (.lit (!s) b0)).ids = (d.fill (.lit (!s) b)).ids := by
    simpa only [embed_fill,embed] using (embed_ids (d0.fill (.lit (!s) b0))).trans idsV
  have out := marked_instance_derivable (path c0) (path d0) id s (!s) a0 b0
    (compose theta sigma) (compose theta rho) ap (by simp) connected
    (by simpa only [embed_fill,embed] using embed_oriented (c0.fill (.lit s a0)))
    (by simpa only [embed_fill,embed] using embed_oriented (d0.fill (.lit (!s) b0)))
    (by rw [srcIdsH,srcIdsV]; exact fresh) hp vp
  rw [mapped_path_compose theta sigma c0 c hc,mapped_path_compose theta rho d0 d hd] at out
  have retained : Atom.subst (compose theta sigma) a0 = Atom.subst theta a := by
    rw [← atom_compose,ha]
  rw [retained] at out
  apply schematic_of_proof
  simpa only [P,ScopedFO.subst,ScopedContext.map_fill,ScopedFormula.mapAtoms,
    ← embed.eq_2,path_insert,path_markedInsert] using out

end MSEL.Thesis.InstanceReflection
