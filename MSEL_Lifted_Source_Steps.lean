import MSEL_Standardize_Apart
namespace MSEL.Thesis.Lifting
universe u v
open FirstOrder

theorem binary_rule_derivable {Func : Type u} {Pred : Type v}
    {Γ : Source (Atom Func Pred) → Prop} {x y z : Source (Atom Func Pred)}
    (r : Rule [x,y] z) (hx : Full.Proof Γ x) (hy : Full.Proof Γ y) : Full.Proof Γ z := by
  apply Full.Proof.step (Full.Step.inference r)
  intro f hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl
  · exact hx
  · exact hy

theorem unmarked_instance_derivable {Func : Type u} {Pred : Type v}
    {Γ : Source (Atom Func Pred) → Prop}
    (h v : Path (Atom Func Pred)) (s t : Bool) (a b : Atom Func Pred)
    (sigma tau : Nat → Term Func)
    (apart : Apart (h.fill (.lit s a)) (v.fill (.lit t b)))
    (comp : v.effectiveSign t = !(h.effectiveSign s))
    (connected : Atom.subst sigma a = Atom.subst tau b)
    (hh : Full.Proof Γ (h.fill (.lit s a))) (hv : Full.Proof Γ (v.fill (.lit t b))) :
    Full.Proof Γ ((pathSubst sigma h).insert ((pathSubst tau v).insert .falsum)) := by
  obtain ⟨theta,rule,output⟩ := unmarked_instance_lifting h v s t a b sigma tau apart comp connected
  rw [← output]
  exact binary_rule_derivable rule hh hv

theorem marked_instance_derivable {Func : Type u} {Pred : Type v}
    {Γ : Source (Atom Func Pred) → Prop}
    (h v : Path (Atom Func Pred)) (id : Nat) (s t : Bool) (a b : Atom Func Pred)
    (sigma tau : Nat → Term Func)
    (apart : Apart (h.fill (.lit s a)) (v.fill (.lit t b)))
    (comp : v.effectiveSign t = !(h.effectiveSign s))
    (connected : Atom.subst sigma a = Atom.subst tau b)
    (ho : (h.fill (.lit s a)).Oriented true) (vo : (v.fill (.lit t b)).Oriented true)
    (fresh : id ∉ ((h.fill (.lit s a)).ids ++ (v.fill (.lit t b)).ids))
    (hh : Full.Proof Γ (h.fill (.lit s a))) (hv : Full.Proof Γ (v.fill (.lit t b))) :
    Full.Proof Γ ((pathSubst sigma h).markedInsert id s (Atom.subst sigma a)
      ((pathSubst tau v).insert .falsum)) := by
  obtain ⟨theta,rule,output⟩ := marked_instance_lifting h v id s t a b sigma tau apart comp connected ho vo fresh
  rw [← output]
  exact binary_rule_derivable rule hh hv

/-- A complementary ancestor need only become equal to the selected atom
AFTER substitution. The existing source contraction performs that substitution
on the whole state. This is a local lifting lemma, not global completeness. -/
theorem contraction_instance_derivable {Func : Type u} {Pred : Type v}
    {Γ : Source (Atom Func Pred) → Prop}
    (outer within : Path (Atom Func Pred)) (id : Nat) (s t : Bool) (a b : Atom Func Pred)
    (sigma : Nat → Term Func)
    (comp : within.effectiveSign t = !(outer.effectiveSign s))
    (connected : Atom.subst sigma a = Atom.subst sigma b)
    (h : Full.Proof Γ (outer.markedInsert id s a (within.fill (.lit t b)))) :
    Full.Proof Γ ((pathSubst sigma outer).markedInsert id s (Atom.subst sigma a)
      ((pathSubst sigma within).insert .falsum)) := by
  have r := Rule.contract sigma outer within id s t a b comp connected
  have out := Full.Proof.step (Full.Step.inference r) (by
    intro f hf
    simp only [List.mem_singleton] at hf
    subst f
    exact h)
  simpa only [substitute, map_markedInsert, map_insert, Source.mapAtoms, pathSubst] using out

end MSEL.Thesis.Lifting
