import MSEL_Substitution_Algebra
namespace MSEL.Thesis.Lifting
universe u v
open FirstOrder

@[simp] theorem map_polarity {A : Type u} {B : Type v} (f : A → B) (c : Path A) (p : Bool) :
    (c.mapAtoms f).polarity p = c.polarity p := by
  induction c generalizing p <;> simp_all only [Path.mapAtoms, Path.polarity]

@[simp] theorem map_sign {A : Type u} {B : Type v} (f : A → B) (c : Path A) (s : Bool) :
    (c.mapAtoms f).effectiveSign s = c.effectiveSign s := by simp [Path.effectiveSign]

theorem map_insert {A : Type u} {B : Type v} (f : A → B) (c : Path A) (x : Source A) :
    (c.insert x).mapAtoms f = (c.mapAtoms f).insert (x.mapAtoms f) := by
  simp only [Path.insert, Path.map_fill, map_polarity]
  cases c.polarity true <;> rfl

theorem map_markedInsert {A : Type u} {B : Type v} (f : A → B) (c : Path A)
    (id : Nat) (s : Bool) (a : A) (x : Source A) :
    (c.markedInsert id s a x).mapAtoms f =
      (c.mapAtoms f).markedInsert id s (f a) (x.mapAtoms f) := by
  simp [Path.markedInsert, Path.map_fill, Source.mapAtoms]

/-- A substitution of terms cannot create or remove a mark identifier. -/
@[simp] theorem source_map_ids {A : Type u} {B : Type v} (f : A → B) (x : Source A) :
    (x.mapAtoms f).ids = x.ids := by
  induction x <;> simp_all [Source.ids, Source.mapAtoms]

def Apart {Func : Type u} {Pred : Type v} (x y : Source (Atom Func Pred)) : Prop :=
  ∀ n, n ∈ Variables.source x → n ∉ Variables.source y

def merge {Func : Type u} (left : List Nat) (sigma tau : Nat → Term Func) : Nat → Term Func :=
  fun n => if n ∈ left then sigma n else tau n

theorem merge_left {Func : Type u} (left : List Nat) (sigma tau : Nat → Term Func)
    (n : Nat) (h : n ∈ left) : merge left sigma tau n = sigma n := by simp [merge,h]

theorem merge_right {Func : Type u} (left : List Nat) (sigma tau : Nat → Term Func)
    (n : Nat) (h : n ∉ left) : merge left sigma tau n = tau n := by simp [merge,h]

theorem agreement_selected {Func : Type u} {Pred : Type v}
    (theta sigma : Nat → Term Func) (c : Path (Atom Func Pred)) (s : Bool) (a : Atom Func Pred)
    (h : ∀ n, n ∈ Variables.source (c.fill (.lit s a)) → theta n = sigma n) :
    pathSubst theta c = pathSubst sigma c ∧ Atom.subst theta a = Atom.subst sigma a := by
  constructor
  · apply path_congr
    intro n hn
    exact h n ((vars_fill c _ n).mpr (Or.inl hn))
  · apply atom_congr
    intro n hn
    exact h n ((vars_fill c _ n).mpr (Or.inr hn))

/-- Independent instances of standardized-apart premises have a common
substitution on the WHOLE annotated premises, not just their selected atoms. -/
theorem merge_premises {Func : Type u} {Pred : Type v}
    (x y : Source (Atom Func Pred)) (apart : Apart x y) (sigma tau : Nat → Term Func) :
    let theta := merge (Variables.source x) sigma tau
    substitute theta x = substitute sigma x ∧ substitute theta y = substitute tau y := by
  constructor
  · exact source_congr _ _ x (fun n hn => merge_left _ _ _ n hn)
  · apply source_congr
    intro n hn
    exact merge_right _ _ _ n (fun hx => apart n hx hn)

/-- One-step lifting for unmarked expansion. The selected instances may use
DIFFERENT substitutions. Variable disjointness constructs a common unifier
and proves the exact instantiated conclusion of the original rule. -/
theorem unmarked_instance_lifting {Func : Type u} {Pred : Type v}
    (h v : Path (Atom Func Pred)) (s t : Bool) (a b : Atom Func Pred)
    (sigma tau : Nat → Term Func)
    (apart : Apart (h.fill (.lit s a)) (v.fill (.lit t b)))
    (comp : v.effectiveSign t = !(h.effectiveSign s))
    (connected : Atom.subst sigma a = Atom.subst tau b) :
    ∃ theta, Rule [h.fill (.lit s a),v.fill (.lit t b)]
        (substitute theta (h.insert (v.insert .falsum))) ∧
      substitute theta (h.insert (v.insert .falsum)) =
        (pathSubst sigma h).insert ((pathSubst tau v).insert .falsum) := by
  let theta := merge (Variables.source (h.fill (.lit s a))) sigma tau
  have left := agreement_selected theta sigma h s a (fun n hn => merge_left _ _ _ n hn)
  have right := agreement_selected theta tau v t b
    (fun n hn => merge_right _ _ _ n (fun hx => apart n hx hn))
  have unified : Atom.subst theta a = Atom.subst theta b := left.2.trans (connected.trans right.2.symm)
  refine ⟨theta, .unmarked theta h v s t a b comp unified, ?_⟩
  simp only [substitute, map_insert, Source.mapAtoms]
  change (pathSubst theta h).insert ((pathSubst theta v).insert .falsum) = _
  rw [left.1,right.1]

theorem marked_instance_lifting {Func : Type u} {Pred : Type v}
    (h v : Path (Atom Func Pred)) (id : Nat) (s t : Bool) (a b : Atom Func Pred)
    (sigma tau : Nat → Term Func)
    (apart : Apart (h.fill (.lit s a)) (v.fill (.lit t b)))
    (comp : v.effectiveSign t = !(h.effectiveSign s))
    (connected : Atom.subst sigma a = Atom.subst tau b)
    (ho : (h.fill (.lit s a)).Oriented true) (vo : (v.fill (.lit t b)).Oriented true)
    (fresh : id ∉ ((h.fill (.lit s a)).ids ++ (v.fill (.lit t b)).ids)) :
    ∃ theta, Rule [h.fill (.lit s a),v.fill (.lit t b)]
        (substitute theta (h.markedInsert id s a (v.insert .falsum))) ∧
      substitute theta (h.markedInsert id s a (v.insert .falsum)) =
        (pathSubst sigma h).markedInsert id s (Atom.subst sigma a)
          ((pathSubst tau v).insert .falsum) := by
  let theta := merge (Variables.source (h.fill (.lit s a))) sigma tau
  have left := agreement_selected theta sigma h s a (fun n hn => merge_left _ _ _ n hn)
  have right := agreement_selected theta tau v t b
    (fun n hn => merge_right _ _ _ n (fun hx => apart n hx hn))
  have unified : Atom.subst theta a = Atom.subst theta b := left.2.trans (connected.trans right.2.symm)
  refine ⟨theta, .marked theta h v id s t a b comp unified ho vo fresh, ?_⟩
  simp only [substitute, map_markedInsert, map_insert, Source.mapAtoms]
  change (pathSubst theta h).markedInsert id s (Atom.subst theta a)
    ((pathSubst theta v).insert .falsum) = _
  rw [left.1,left.2,right.1]

/-- A factorization of the selected unifier transfers to the ENTIRE result,
including side formulas and ancestral metadata. MGU existence is not asserted. -/
theorem factor_entire_state {Func : Type u} {Pred : Type v}
    (mu delta sigma : Nat → Term Func) (factor : compose delta mu = sigma)
    (x : Source (Atom Func Pred)) : substitute delta (substitute mu x) = substitute sigma x := by
  rw [source_compose, factor]

end MSEL.Thesis.Lifting

