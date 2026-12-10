import MSEL_Lifted_Source_Steps
namespace MSEL.Thesis.Lifting
universe u v
open FirstOrder

/-- Standard universal property of an MGU. Factorization is required on
all variables, so its use on the whole marked state is justified. -/
def MostGeneral {Func : Type u} {Pred : Type v} (mu : Nat → Term Func)
    (a b : Atom Func Pred) : Prop :=
  Atom.subst mu a = Atom.subst mu b ∧
  ∀ sigma, Atom.subst sigma a = Atom.subst sigma b → ∃ delta, compose delta mu = sigma

theorem identity_most_general {Func : Type u} {Pred : Type v} (a : Atom Func Pred) :
    MostGeneral Term.var a a := by
  refine ⟨rfl, ?_⟩
  intro sigma _
  exact ⟨sigma, by funext n; simp only [compose, Term.subst]⟩

/-- Local MGU lifting: the actual source conclusion uses mu; its ground
instance is recovered by delta. No standalone instantiation step is inferred. -/
theorem unmarked_mgu_lifting {Func : Type u} {Pred : Type v}
    (h v : Path (Atom Func Pred)) (s t : Bool) (a b : Atom Func Pred)
    (sigma tau mu : Nat → Term Func)
    (apart : Apart (h.fill (.lit s a)) (v.fill (.lit t b)))
    (comp : v.effectiveSign t = !(h.effectiveSign s))
    (connected : Atom.subst sigma a = Atom.subst tau b) (mgu : MostGeneral mu a b) :
    ∃ delta, Rule [h.fill (.lit s a),v.fill (.lit t b)]
        (substitute mu (h.insert (v.insert .falsum))) ∧
      substitute delta (substitute mu (h.insert (v.insert .falsum))) =
        (pathSubst sigma h).insert ((pathSubst tau v).insert .falsum) := by
  let theta := merge (Variables.source (h.fill (.lit s a))) sigma tau
  have left := agreement_selected theta sigma h s a (fun n hn => merge_left _ _ _ n hn)
  have right := agreement_selected theta tau v t b
    (fun n hn => merge_right _ _ _ n (fun hx => apart n hx hn))
  have unified : Atom.subst theta a = Atom.subst theta b := left.2.trans (connected.trans right.2.symm)
  obtain ⟨delta,factor⟩ := mgu.2 theta unified
  refine ⟨delta,.unmarked mu h v s t a b comp mgu.1, ?_⟩
  rw [factor_entire_state mu delta theta factor]
  simp only [substitute, map_insert, Source.mapAtoms]
  change (pathSubst theta h).insert ((pathSubst theta v).insert .falsum) = _
  rw [left.1,right.1]

theorem marked_mgu_lifting {Func : Type u} {Pred : Type v}
    (h v : Path (Atom Func Pred)) (id : Nat) (s t : Bool) (a b : Atom Func Pred)
    (sigma tau mu : Nat → Term Func)
    (apart : Apart (h.fill (.lit s a)) (v.fill (.lit t b)))
    (comp : v.effectiveSign t = !(h.effectiveSign s))
    (connected : Atom.subst sigma a = Atom.subst tau b) (mgu : MostGeneral mu a b)
    (ho : (h.fill (.lit s a)).Oriented true) (vo : (v.fill (.lit t b)).Oriented true)
    (fresh : id ∉ ((h.fill (.lit s a)).ids ++ (v.fill (.lit t b)).ids)) :
    ∃ delta, Rule [h.fill (.lit s a),v.fill (.lit t b)]
        (substitute mu (h.markedInsert id s a (v.insert .falsum))) ∧
      substitute delta (substitute mu (h.markedInsert id s a (v.insert .falsum))) =
        (pathSubst sigma h).markedInsert id s (Atom.subst sigma a)
          ((pathSubst tau v).insert .falsum) := by
  let theta := merge (Variables.source (h.fill (.lit s a))) sigma tau
  have left := agreement_selected theta sigma h s a (fun n hn => merge_left _ _ _ n hn)
  have right := agreement_selected theta tau v t b
    (fun n hn => merge_right _ _ _ n (fun hx => apart n hx hn))
  have unified : Atom.subst theta a = Atom.subst theta b := left.2.trans (connected.trans right.2.symm)
  obtain ⟨delta,factor⟩ := mgu.2 theta unified
  refine ⟨delta,.marked mu h v id s t a b comp mgu.1 ho vo fresh, ?_⟩
  rw [factor_entire_state mu delta theta factor]
  simp only [substitute, map_markedInsert, map_insert, Source.mapAtoms]
  change (pathSubst theta h).markedInsert id s (Atom.subst theta a)
    ((pathSubst theta v).insert .falsum) = _
  rw [left.1,left.2,right.1]

/-- The same residual substitution is applied to the complete contraction
conclusion. It cannot be chosen independently for different marked scopes. -/
theorem contraction_mgu_lifting {Func : Type u} {Pred : Type v}
    (outer within : Path (Atom Func Pred)) (id : Nat) (s t : Bool) (a b : Atom Func Pred)
    (sigma mu : Nat → Term Func)
    (comp : within.effectiveSign t = !(outer.effectiveSign s))
    (connected : Atom.subst sigma a = Atom.subst sigma b) (mgu : MostGeneral mu a b) :
    ∃ delta, Rule [outer.markedInsert id s a (within.fill (.lit t b))]
        (substitute mu (outer.markedInsert id s a (within.insert .falsum))) ∧
      substitute delta (substitute mu (outer.markedInsert id s a (within.insert .falsum))) =
        (pathSubst sigma outer).markedInsert id s (Atom.subst sigma a)
          ((pathSubst sigma within).insert .falsum) := by
  obtain ⟨delta,factor⟩ := mgu.2 sigma connected
  refine ⟨delta,.contract mu outer within id s t a b comp mgu.1, ?_⟩
  rw [factor_entire_state mu delta sigma factor]
  simp only [substitute, map_markedInsert, map_insert, Source.mapAtoms, pathSubst]

end MSEL.Thesis.Lifting
