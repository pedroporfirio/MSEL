import MSEL_Clausal_Falsification

namespace MSEL.Clausal
universe u v
open FirstOrder

mutual
  theorem term_subst_identity {Func : Type u} (t : Term Func) : Term.subst Term.var t = t := by
    match t with
    | .var n => simp only [Term.subst]
    | .app f ts => simpa only [Term.subst] using congrArg (Term.app f) (terms_subst_identity ts)
  theorem terms_subst_identity {Func : Type u} (ts : List (Term Func)) :
      ts.map (Term.subst Term.var) = ts := by
    match ts with
    | [] => rfl
    | t :: ts => simp only [List.map_cons, term_subst_identity t, terms_subst_identity ts]
end

theorem atom_subst_identity {Func : Type u} {Pred : Type v} (a : Atom Func Pred) :
    Atom.subst Term.var a = a := by
  cases a
  simp [Atom.subst, terms_subst_identity]

theorem scoped_subst_identity {Func : Type u} {Pred : Type v}
    (f : ScopedFormula (Atom Func Pred)) : ScopedFO.subst Term.var f = f := by
  induction f with
  | lit s a => simp [ScopedFO.subst, ScopedFormula.mapAtoms, atom_subst_identity]
  | falsum => rfl
  | verum => rfl
  | conj x y hx hy =>
      simp only [ScopedFO.subst] at hx hy ⊢
      simp only [ScopedFormula.mapAtoms]
      rw [hx, hy]
  | disj x y hx hy =>
      simp only [ScopedFO.subst] at hx hy ⊢
      simp only [ScopedFormula.mapAtoms]
      rw [hx, hy]
  | mark id s a x hx => simpa [ScopedFO.subst, ScopedFormula.mapAtoms, atom_subst_identity] using congrArg (ScopedFormula.mark id s a) hx

/-- Every ordinary complementary occurrence can be contracted legally under
the SAME chosen ancestor. The surrounding context is kept throughout, so the
proof does not assume independent substitutions or ancestors for siblings. -/
theorem contract_all_complements
    {Func : Type u} {Pred : Type v} [DecidableEq (Atom Func Pred)]
    {Γ : ScopedFormula (Atom Func Pred) → Prop}
    (outer within : ScopedContext (Atom Func Pred)) (id : Nat) (s : Bool)
    (a : Atom Func Pred) (f : ScopedFormula (Atom Func Pred))
    (h : ScopedFOPlus.Derives Γ (outer.fill (.mark id s a (within.fill f)))) :
    ScopedFOPlus.Derives Γ
      (outer.fill (.mark id s a (within.fill (falsify (!s,a) f)))) := by
  induction f generalizing within with
  | lit t b =>
      by_cases he : (t,b) = (!s,a)
      · have ht : t = !s := congrArg Prod.fst he
        have hb : b = a := congrArg Prod.snd he
        subst t
        subst b
        have hr := ScopedFOPlus.Derives.contract Term.var outer within id s a a rfl
          (by simpa only [scoped_subst_identity] using h)
        simpa [scoped_subst_identity, falsify] using hr
      · simpa [falsify, he] using h
  | falsum => exact h
  | verum => exact h
  | conj x y ihx ihy =>
      have hx := ihx (composeContext within (.conjLeft .hole y))
        (by simpa only [fill_compose, ScopedContext.fill] using h)
      have hy := ihy (composeContext within (.conjRight (falsify (!s,a) x) .hole))
        (by simpa only [fill_compose, ScopedContext.fill] using hx)
      simpa only [fill_compose, ScopedContext.fill, falsify] using hy
  | disj x y ihx ihy =>
      have hx := ihx (composeContext within (.disjLeft .hole y))
        (by simpa only [fill_compose, ScopedContext.fill] using h)
      have hy := ihy (composeContext within (.disjRight (falsify (!s,a) x) .hole))
        (by simpa only [fill_compose, ScopedContext.fill] using hx)
      simpa only [fill_compose, ScopedContext.fill, falsify] using hy
  | mark other t b body ih =>
      have hb := ih (composeContext within (.markBody other t b .hole))
        (by simpa only [fill_compose, ScopedContext.fill] using h)
      simpa only [fill_compose, ScopedContext.fill, falsify] using hb

end MSEL.Clausal
