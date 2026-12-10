import MSEL_Clausal_Transfer

/-!
Ground resolution on SET-valued clauses, then a proved transfer to the
independent connection calculus. Set union removes duplicates only in this
auxiliary comparison, never in the MSEL formula or its occurrence witnesses.
-/
namespace MSEL.Clausal
universe u v

def resolvent {A : Type u} (C D : Clause A) (L : Literal A) : Clause A :=
  fun K => (C K ∧ K ≠ L) ∨ (D K ∧ K ≠ complement L)

theorem complement_complement {A : Type u} (L : Literal A) : complement (complement L) = L := by
  rcases L with ⟨s,a⟩
  simp [complement]

inductive Resolution {A : Type u} (S : Clause A → Prop) : Clause A → Prop where
  | given (C) : S C → Resolution S C
  | resolve {C D} (L : Literal A) (positive : C L) (negative : D (complement L)) :
      Resolution S C → Resolution S D → Resolution S (resolvent C D L)

/-- A derived clause may be inlined as a visitor at ANY path, provided its
remaining literals have clausal closures. This is a clausal admissibility
property, stated without MSEL or semantic hypotheses. -/
def ExtendsClause {A : Type u} (B : ScopedFormula A → Prop) (C : Clause A) : Prop :=
  ∀ height P G, C (complement G) →
    (∀ K, C K → K ≠ complement G → Connection B height (G::P) K) →
    ∃ bound, Connection B bound P G

def ClosedBaseClause {A : Type u} (B : ScopedFormula A → Prop) (P : List (Literal A)) : Prop :=
  ∃ F, B F ∧ ∃ w : Witness F, w.Unmarked ∧ ∃ height,
    ∀ L, L ∈ w.literals → Connection B height P L

def ClosesClause {A : Type u} (B : ScopedFormula A → Prop) (C : Clause A) : Prop :=
  ∀ height P, (∀ L, C L → Connection B height P L) → ClosedBaseClause B P

theorem projected_clause_extends {A : Type u} {B : ScopedFormula A → Prop}
    {F : ScopedFormula A} (hF : B F) (w : Witness F) (hu : w.Unmarked) :
    ExtendsClause B (asSet w.literals) := by
  intro height P G pivot children
  exact ⟨height+1, .extension height hF w hu pivot children⟩

theorem projected_clause_closes {A : Type u} {B : ScopedFormula A → Prop}
    {F : ScopedFormula A} (hF : B F) (w : Witness F) (hu : w.Unmarked) :
    ClosesClause B (asSet w.literals) := by
  intro height P closures
  exact ⟨F, hF, w, hu, height, closures⟩

theorem resolvent_extends_left {A : Type u} {B : ScopedFormula A → Prop}
    {C D : Clause A} {L : Literal A}
    (hc : ExtendsClause B C) (hd : ExtendsClause B D) (pivotD : D (complement L))
    (height : Nat) (P : List (Literal A)) (G : Literal A)
    (chosen : C (complement G)) (notPivot : complement G ≠ L)
    (children : ∀ K, resolvent C D L K → K ≠ complement G → Connection B height (G::P) K) :
    ∃ bound, Connection B bound P G := by
  classical
  have dChildren : ∀ K, D K → K ≠ complement L → Connection B height (L::G::P) K := by
    intro K hk hne
    by_cases he : K = complement G
    · apply Connection.ancestor height
      simp [he, complement_complement]
    · exact (children K (Or.inr ⟨hk,hne⟩) he).weaken (L::G::P)
        (fun l hm => List.mem_cons.mpr (Or.inr hm))
  obtain ⟨n, pivotClosed⟩ := hd height (G::P) L pivotD dChildren
  have cChildren : ∀ K, C K → K ≠ complement G → Connection B (height+n) (G::P) K := by
    intro K hk hne
    by_cases he : K = L
    · subst K
      exact pivotClosed.raise _ (by omega)
    · exact (children K (Or.inl ⟨hk,he⟩) hne).raise _ (by omega)
  exact hc (height+n) P G chosen cChildren

theorem resolvent_extends {A : Type u} {B : ScopedFormula A → Prop}
    {C D : Clause A} {L : Literal A}
    (hc : ExtendsClause B C) (hd : ExtendsClause B D)
    (pivotC : C L) (pivotD : D (complement L)) : ExtendsClause B (resolvent C D L) := by
  intro height P G chosen children
  rcases chosen with left | right
  · exact resolvent_extends_left hc hd pivotD height P G left.1 left.2 children
  · apply resolvent_extends_left hd hc (L := complement L)
      (by simpa only [complement_complement] using pivotC) height P G right.1 right.2
    intro K hk hne
    apply children K ?_ hne
    simpa only [resolvent, complement_complement, or_comm] using hk

theorem resolvent_closes {A : Type u} {B : ScopedFormula A → Prop}
    {C D : Clause A} {L : Literal A}
    (hc : ClosesClause B C) (hd : ExtendsClause B D)
    (pivotD : D (complement L)) : ClosesClause B (resolvent C D L) := by
  classical
  intro height P children
  have dChildren : ∀ K, D K → K ≠ complement L → Connection B height (L::P) K := by
    intro K hk hne
    exact (children K (Or.inr ⟨hk,hne⟩)).weaken (L::P)
      (fun l hm => List.mem_cons.mpr (Or.inr hm))
  obtain ⟨n, pivotClosed⟩ := hd height P L pivotD dChildren
  apply hc (height+n) P
  intro K hk
  by_cases he : K = L
  · subst K
    exact pivotClosed.raise _ (by omega)
  · exact (children K (Or.inl ⟨hk,he⟩)).raise _ (by omega)

def BaseClauses {A : Type u} (B : ScopedFormula A → Prop) (C : Clause A) : Prop :=
  ∃ F, B F ∧ UnmarkedProjected F C

theorem resolution_clause_admissible {A : Type u} {B : ScopedFormula A → Prop}
    {C : Clause A} (h : Resolution (BaseClauses B) C) :
    ExtendsClause B C ∧ ClosesClause B C := by
  induction h with
  | given C hc =>
      obtain ⟨F, hf, w, hu, rfl⟩ := hc
      exact ⟨projected_clause_extends hf w hu, projected_clause_closes hf w hu⟩
  | resolve L positive negative hC hD ihC ihD =>
      exact ⟨resolvent_extends ihC.1 ihD.1 positive negative,
        resolvent_closes ihC.2 ihD.1 negative⟩

theorem resolution_refutation_connects {A : Type u} {B : ScopedFormula A → Prop}
    (h : Resolution (BaseClauses B) empty) : ConnectionRefutation B := by
  have hc := (resolution_clause_admissible h).2
  exact hc 0 [] (fun L hl => hl.elim)

/-- The ground comparison promised in Theorem 6.3, in the existing marked
NNF calculus. No MSEL simulation premise appears in its statement. -/
theorem ground_resolution_refutation_simulates
    {Func : Type u} {Pred : Type v} [DecidableEq (FirstOrder.Atom Func Pred)]
    (B : ScopedFormula (FirstOrder.Atom Func Pred) → Prop)
    (h : Resolution (BaseClauses B) empty) : ScopedFOPlus.Derives B .falsum :=
  connection_refutation_simulates B (resolution_refutation_connects h)

end MSEL.Clausal
