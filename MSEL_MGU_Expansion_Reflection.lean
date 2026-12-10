import MSEL_MGU_Instance_Invariant
namespace MSEL.Thesis.MGUReflection
universe u v
open FirstOrder Reflection Lifting InstanceReflection

theorem pair_mgu {Func : Type u} {Pred : Type v} (existence : MGU.Existence Func Pred)
    (h v : Path (Atom Func Pred)) (s t : Bool) (a b : Atom Func Pred)
    (sigma tau : Nat → Term Func) (apart : Apart (h.fill (.lit s a)) (v.fill (.lit t b)))
    (connected : Atom.subst sigma a = Atom.subst tau b) : ∃ mu, MostGeneral mu a b := by
  let common := merge (Variables.source (h.fill (.lit s a))) sigma tau
  have left := agreement_selected common sigma h s a (fun n hn => merge_left _ _ _ n hn)
  have right := agreement_selected common tau v t b
    (fun n hn => merge_right _ _ _ n (fun hx => apart n hx hn))
  exact existence a b ⟨common,left.2.trans (connected.trans right.2.symm)⟩

theorem source_subst_embed {Func : Type u} {Pred : Type v}
    (mu : Nat → Term Func) (f : ScopedFormula (Atom Func Pred)) :
    substitute mu (embed f) = embed (ScopedFO.subst mu f) := (embed_map (Atom.subst mu) f).symm

theorem unmarked_schematic {Func : Type u} {Pred : Type v}
    (existence : MGU.Existence Func Pred) {Γ : Source (Atom Func Pred) → Prop}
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
  have hp : MGU.Proof Γ ((path c0).fill (.lit s a0)) := by
    simpa only [P,embed_fill,embed] using hf
  have vp : MGU.Proof Γ ((path d0).fill (.lit (!s) b0)) := by
    simpa only [P,embed_fill,embed] using hg
  obtain ⟨mu,mgu⟩ := pair_mgu existence (path c0) (path d0) s (!s) a0 b0
    (compose theta sigma) (compose theta rho) ap connected
  obtain ⟨delta,rule,output⟩ := unmarked_mgu_lifting (path c0) (path d0) s (!s) a0 b0
    (compose theta sigma) (compose theta rho) mu ap (by simp) connected mgu
  let schema := ScopedFO.subst mu (c0.fill (d0.fill .falsum))
  have hs : substitute mu ((path c0).insert ((path d0).insert .falsum)) = embed schema := by
    rw [← embed.eq_2,path_insert,path_insert]
    exact source_subst_embed _ _
  have proof := MGU.Proof.unmarked mu (path c0) (path d0) s (!s) a0 b0 (by simp) mgu hp vp
  refine ⟨schema,delta,?_,?_⟩
  · simpa only [P,hs] using proof
  · rw [hs,mapped_path_compose theta sigma c0 c hc,mapped_path_compose theta rho d0 d hd] at output
    have target : (path (c.mapAtoms (Atom.subst theta))).insert
        ((path (d.mapAtoms (Atom.subst theta))).insert .falsum) =
        embed (ScopedFO.subst theta (c.fill (d.fill .falsum))) := by
      simp only [← embed.eq_2,path_insert,ScopedFO.subst,ScopedContext.map_fill,ScopedFormula.mapAtoms]
    rw [target] at output
    simpa only [nnf_substitute,embed_nnf] using congrArg (fun x => x.nnf true) output

theorem marked_schematic {Func : Type u} {Pred : Type v}
    (existence : MGU.Existence Func Pred) {Γ : Source (Atom Func Pred) → Prop}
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
  have hp : MGU.Proof Γ ((path c0).fill (.lit s a0)) := by
    simpa only [P,embed_fill,embed] using hf
  have vp : MGU.Proof Γ ((path d0).fill (.lit (!s) b0)) := by
    simpa only [P,embed_fill,embed] using hg
  have idsH : (c0.fill (.lit s a0)).ids = (c.fill (.lit s a)).ids := by
    simpa only [ScopedFO.subst,ScopedFormula.ids_mapAtoms] using congrArg ScopedFormula.ids he
  have idsV : (d0.fill (.lit (!s) b0)).ids = (d.fill (.lit (!s) b)).ids := by
    simpa only [ScopedFO.subst,ScopedFormula.ids_mapAtoms] using congrArg ScopedFormula.ids hgi
  have srcIdsH : ((path c0).fill (.lit s a0)).ids = (c.fill (.lit s a)).ids := by
    simpa only [embed_fill,embed] using (embed_ids (c0.fill (.lit s a0))).trans idsH
  have srcIdsV : ((path d0).fill (.lit (!s) b0)).ids = (d.fill (.lit (!s) b)).ids := by
    simpa only [embed_fill,embed] using (embed_ids (d0.fill (.lit (!s) b0))).trans idsV
  have ho : ((path c0).fill (.lit s a0)).Oriented true := by
    simpa only [embed_fill,embed] using embed_oriented (c0.fill (.lit s a0))
  have vo : ((path d0).fill (.lit (!s) b0)).Oriented true := by
    simpa only [embed_fill,embed] using embed_oriented (d0.fill (.lit (!s) b0))
  have fr : id ∉ (((path c0).fill (.lit s a0)).ids ++ ((path d0).fill (.lit (!s) b0)).ids) := by
    rw [srcIdsH,srcIdsV]; exact fresh
  obtain ⟨mu,mgu⟩ := pair_mgu existence (path c0) (path d0) s (!s) a0 b0
    (compose theta sigma) (compose theta rho) ap connected
  obtain ⟨delta,rule,output⟩ := marked_mgu_lifting (path c0) (path d0) id s (!s) a0 b0
    (compose theta sigma) (compose theta rho) mu ap (by simp) connected mgu ho vo fr
  let schema := ScopedFO.subst mu (c0.fill (.mark id s a0 (d0.fill .falsum)))
  have hs : substitute mu ((path c0).markedInsert id s a0 ((path d0).insert .falsum)) = embed schema := by
    rw [← embed.eq_2,path_insert,path_markedInsert]
    exact source_subst_embed _ _
  have proof := MGU.Proof.marked mu (path c0) (path d0) id s (!s) a0 b0 (by simp) mgu ho vo fr hp vp
  refine ⟨schema,delta,?_,?_⟩
  · simpa only [P,hs] using proof
  · rw [hs,mapped_path_compose theta sigma c0 c hc,mapped_path_compose theta rho d0 d hd] at output
    have retained : Atom.subst (compose theta sigma) a0 = Atom.subst theta a := by rw [← atom_compose,ha]
    rw [retained] at output
    have target : (path (c.mapAtoms (Atom.subst theta))).markedInsert id s (Atom.subst theta a)
        ((path (d.mapAtoms (Atom.subst theta))).insert .falsum) =
        embed (ScopedFO.subst theta (c.fill (.mark id s a (d.fill .falsum)))) := by
      simp only [← embed.eq_2,path_insert,path_markedInsert,ScopedFO.subst,ScopedContext.map_fill,ScopedFormula.mapAtoms]
    rw [target] at output
    simpa only [nnf_substitute,embed_nnf] using congrArg (fun x => x.nnf true) output

end MSEL.Thesis.MGUReflection
