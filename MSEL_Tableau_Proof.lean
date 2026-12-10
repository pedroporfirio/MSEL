import MSEL_FirstOrder_Semantics

/-!
# MSEL — first soundness proof via partial tableaux (Chapter 6, §6.2)

This independent ROUTE to soundness decomposes the inference into:
1. partial grafting of the visitor tableau into the selected host leaf;
2. closing the complementary selected visitor leaf (in the branch where
   the selected host literal is true);
3. deleting the already-justified host literal from the grafted branch.

Tableaux are represented as alpha (conjunctive) and beta (alternative)
nodes, with unexpanded side formulas at leaves. `plug` constructs the
selected-occurrence tableau described in Definition 6.1, without expanding
siblings outside the selected path. Its invariants are demonstrated below.

The proof does not invoke `MSEL.soundness_nnf`, `soundness_marked_nnf`,
`FirstOrder.soundness_unmarked_universally_closed`, or any soundness theorem
from the second (inductive) proof. It imports existing syntax and semantic
lemmas about uniform substitutions to avoid duplicating basic definitions.

Scope: unmarked step in NNF, including arbitrary positive contexts;
first-order corollary under a unifier of selected atoms and universal closure.
Not yet an independent verification of marked contraction, reduction,
standardization apart, or full tableaux proof search.
-/

namespace MSEL.TableauProof

universe u v w

/-- A partially expanded alpha/beta tableau, with unexpanded formulas at leaves. -/
inductive Tree (A : Type u) where
  | leaf : Formula A → Tree A
  | alpha : Tree A → Tree A → Tree A
  | beta : Tree A → Tree A → Tree A

namespace Tree

/-- A tableau is satisfied when at least one open branch is satisfied.
Alpha contributes formulas to a branch; beta introduces alternatives. -/
def holds {A : Type u} (ρ : A → Prop) : Tree A → Prop
  | .leaf f => Formula.eval ρ f
  | .alpha t s => holds ρ t ∧ holds ρ s
  | .beta t s => holds ρ t ∨ holds ρ s

end Tree

/-- Partial tableau expansion toward the occurrence selected by a context.
Conjunctive siblings remain unexpanded and are placed before the continuation;
disjunctive siblings become alternative branches left unexpanded. -/
def plug {A : Type u} : Context A → Tree A → Tree A
  | .hole, t => t
  | .conjLeft c side, t => .alpha (.leaf side) (plug c t)
  | .conjRight side c, t => .alpha (.leaf side) (plug c t)
  | .disjLeft c side, t => .beta (plug c t) (.leaf side)
  | .disjRight side c, t => .beta (.leaf side) (plug c t)

def selected {A : Type u} (c : Context A) (f : Formula A) : Tree A :=
  plug c (.leaf f)

/-- A selected-occurrence tableau has precisely the semantics of its
underlying formula, despite the order chosen for alpha expansions. -/
theorem plug_leaf_interp {A : Type u} (ρ : A → Prop)
    (c : Context A) (f : Formula A) :
    Tree.holds ρ (plug c (.leaf f)) ↔ Formula.eval ρ (c.fill f) := by
  induction c with
  | hole =>
      rfl
  | conjLeft c side ih =>
      change (Formula.eval ρ side ∧ Tree.holds ρ (plug c (.leaf f))) ↔
        (Formula.eval ρ (c.fill f) ∧ Formula.eval ρ side)
      constructor
      · intro h
        exact ⟨ih.mp h.2, h.1⟩
      · intro h
        exact ⟨h.2, ih.mpr h.1⟩
  | conjRight side c ih =>
      change (Formula.eval ρ side ∧ Tree.holds ρ (plug c (.leaf f))) ↔
        (Formula.eval ρ side ∧ Formula.eval ρ (c.fill f))
      constructor
      · intro h
        exact ⟨h.1, ih.mp h.2⟩
      · intro h
        exact ⟨h.1, ih.mpr h.2⟩
  | disjLeft c side ih =>
      change (Tree.holds ρ (plug c (.leaf f)) ∨ Formula.eval ρ side) ↔
        (Formula.eval ρ (c.fill f) ∨ Formula.eval ρ side)
      constructor
      · intro h
        rcases h with h | h
        · exact Or.inl (ih.mp h)
        · exact Or.inr h
      · intro h
        rcases h with h | h
        · exact Or.inl (ih.mpr h)
        · exact Or.inr h
  | disjRight side c ih =>
      change (Formula.eval ρ side ∨ Tree.holds ρ (plug c (.leaf f))) ↔
        (Formula.eval ρ side ∨ Formula.eval ρ (c.fill f))
      constructor
      · intro h
        rcases h with h | h
        · exact Or.inl h
        · exact Or.inr (ih.mp h)
      · intro h
        rcases h with h | h
        · exact Or.inl h
        · exact Or.inr (ih.mpr h)

/-- All alpha/beta contexts are monotone under replacement of the
selected partial tableau. This is a tableau-structural lemma, rather than
the prior MSEL inference soundness theorem. -/
theorem plug_mono {A : Type u} (ρ : A → Prop)
    (c : Context A) (t s : Tree A)
    (h : Tree.holds ρ t → Tree.holds ρ s) :
    Tree.holds ρ (plug c t) → Tree.holds ρ (plug c s) := by
  induction c with
  | hole =>
      exact h
  | conjLeft c side ih =>
      intro ht
      exact ⟨ht.1, ih ht.2⟩
  | conjRight side c ih =>
      intro ht
      exact ⟨ht.1, ih ht.2⟩
  | disjLeft c side ih =>
      intro ht
      rcases ht with ht | hs
      · exact Or.inl (ih ht)
      · exact Or.inr hs
  | disjRight side c ih =>
      intro ht
      rcases ht with hs | ht
      · exact Or.inl hs
      · exact Or.inr (ih ht)

/-- The graft places the entire selected visitor tableau into the host
branch while retaining the host literal at the branch node. -/
def graft {A : Type u} (host visitor : Context A)
    (sign : Bool) (a : A) : Tree A :=
  plug host (.alpha (.leaf (.lit sign a))
    (selected visitor (.lit (!sign) a)))

/-- Close the selected visitor leaf that contradicts the host literal. -/
def closeBranch {A : Type u} (host visitor : Context A)
    (sign : Bool) (a : A) : Tree A :=
  plug host (.alpha (.leaf (.lit sign a))
    (selected visitor .falsum))

/-- Remove the now-unneeded host literal (tableau weakening / Lemma 6.1). -/
def result {A : Type u} (host visitor : Context A) : Tree A :=
  plug host (selected visitor .falsum)

/-- Step 1: partial grafting is a semantic consequence of both premises. -/
theorem graft_sound {A : Type u} (ρ : A → Prop)
    (host visitor : Context A) (sign : Bool) (a : A)
    (hHost : Tree.holds ρ (selected host (.lit sign a)))
    (hVisitor : Tree.holds ρ (selected visitor (.lit (!sign) a))) :
    Tree.holds ρ (graft host visitor sign a) := by
  exact plug_mono ρ host _ _ (fun hl => ⟨hl, hVisitor⟩) hHost

/-- Step 2: the complementary leaf is contradictory under the ancestral
host literal. Closing that leaf does not alter tableau satisfiability. -/
theorem closing_equiv {A : Type u} (ρ : A → Prop)
    (host visitor : Context A) (sign : Bool) (a : A) :
    Tree.holds ρ (graft host visitor sign a) ↔
    Tree.holds ρ (closeBranch host visitor sign a) := by
  have forward :
      Tree.holds ρ
        (.alpha (.leaf (.lit sign a)) (selected visitor (.lit (!sign) a))) →
      Tree.holds ρ
        (.alpha (.leaf (.lit sign a)) (selected visitor .falsum)) := by
    intro ht
    have hc :
        Tree.holds ρ (.leaf (.lit (!sign) a)) →
        Tree.holds ρ (.leaf .falsum) := by
      intro hNeg
      exact complementary_literals ρ sign a ht.1 hNeg
    exact ⟨ht.1, plug_mono ρ visitor _ _ hc ht.2⟩
  have backward :
      Tree.holds ρ
        (.alpha (.leaf (.lit sign a)) (selected visitor .falsum)) →
      Tree.holds ρ
        (.alpha (.leaf (.lit sign a)) (selected visitor (.lit (!sign) a))) := by
    intro ht
    have hc :
        Tree.holds ρ (.leaf .falsum) →
        Tree.holds ρ (.leaf (.lit (!sign) a)) := by
      intro hFalse
      exact False.elim hFalse
    exact ⟨ht.1, plug_mono ρ visitor _ _ hc ht.2⟩
  exact ⟨plug_mono ρ host _ _ forward,
         plug_mono ρ host _ _ backward⟩

/-- Step 3: eliminating the retained host literal is weakening. -/
theorem elimination_sound {A : Type u} (ρ : A → Prop)
    (host visitor : Context A) (sign : Bool) (a : A) :
    Tree.holds ρ (closeBranch host visitor sign a) →
    Tree.holds ρ (result host visitor) := by
  exact plug_mono ρ host _ _ (fun h => h.2)

/-- Tableau version of the first soundness argument, via the three steps.
It does NOT invoke soundness_nnf or any previously proved MSEL soundness
statement. -/
theorem three_steps_sound {A : Type u} (ρ : A → Prop)
    (host visitor : Context A) (sign : Bool) (a : A)
    (hHost : Tree.holds ρ (selected host (.lit sign a)))
    (hVisitor : Tree.holds ρ (selected visitor (.lit (!sign) a))) :
    Tree.holds ρ (result host visitor) := by
  have hg : Tree.holds ρ (graft host visitor sign a) :=
    graft_sound ρ host visitor sign a hHost hVisitor
  have hc : Tree.holds ρ (closeBranch host visitor sign a) :=
    (closing_equiv ρ host visitor sign a).mp hg
  exact elimination_sound ρ host visitor sign a hc

/-- Contextual replacement preserves tableau semantic equivalence. -/
theorem plug_congr {A : Type u} (ρ : A → Prop) (c : Context A)
    (t s : Tree A) (h : Tree.holds ρ t ↔ Tree.holds ρ s) :
    Tree.holds ρ (plug c t) ↔ Tree.holds ρ (plug c s) :=
  ⟨plug_mono ρ c t s h.mp, plug_mono ρ c s t h.mpr⟩

/-- The final tableau represents EXACTLY the unmarked MSEL conclusion,
semantically (reordering conjunctive siblings is immaterial). -/
theorem result_corresponds {A : Type u} (ρ : A → Prop)
    (host visitor : Context A) :
    Tree.holds ρ (result host visitor) ↔
      Formula.eval ρ (eliminate host visitor) := by
  have hv : Tree.holds ρ (selected visitor .falsum) ↔
      Tree.holds ρ (.leaf (visitor.fill .falsum)) :=
    plug_leaf_interp ρ visitor .falsum
  have hh := plug_congr ρ host _ _ hv
  have hf := plug_leaf_interp ρ host (visitor.fill .falsum)
  exact hh.trans hf

/-- The tableau after branch closing corresponds to the MSEL marked
expansion stage: the selected host literal is still present as ancestor.
Mark IDs are erased from this view, as in the original TableauE proof. -/
theorem close_corresponds_marked {A : Type u} (ρ : A → Prop)
    (host visitor : Context A) (sign : Bool) (a : A) :
    Tree.holds ρ (closeBranch host visitor sign a) ↔
    Formula.eval ρ (expandMarked host visitor sign a) := by
  have hv := plug_leaf_interp ρ visitor (.falsum : Formula A)
  have hLocal :
      Tree.holds ρ
        (.alpha (.leaf (.lit sign a)) (selected visitor .falsum)) ↔
      Tree.holds ρ
        (.leaf (.conj (.lit sign a) (visitor.fill .falsum))) := by
    constructor
    · intro h
      exact ⟨h.1, hv.mp h.2⟩
    · intro h
      exact ⟨h.1, hv.mpr h.2⟩
  have hHost := plug_congr ρ host _ _ hLocal
  have hf := plug_leaf_interp ρ host
    (.conj (.lit sign a) (visitor.fill .falsum))
  exact hHost.trans hf

/-- The three tableau steps also establish soundness of the marked expansion
before contraction and reduction. -/
theorem soundness_marked_via_tableaux {A : Type u} (ρ : A → Prop)
    (host visitor : Context A) (sign : Bool) (a : A)
    (hh : Formula.eval ρ (host.fill (.lit sign a)))
    (hv : Formula.eval ρ (visitor.fill (.lit (!sign) a))) :
    Formula.eval ρ (expandMarked host visitor sign a) := by
  have hHost : Tree.holds ρ (selected host (.lit sign a)) :=
    (plug_leaf_interp ρ host (.lit sign a)).mpr hh
  have hVisitor : Tree.holds ρ (selected visitor (.lit (!sign) a)) :=
    (plug_leaf_interp ρ visitor (.lit (!sign) a)).mpr hv
  have hG := graft_sound ρ host visitor sign a hHost hVisitor
  have hC := (closing_equiv ρ host visitor sign a).mp hG
  exact (close_corresponds_marked ρ host visitor sign a).mp hC

/-- Result of the FIRST proof, from tableau transformation rather than the
induction over formula levels used in Theorem 6.2. -/
theorem soundness_via_tableaux {A : Type u} (ρ : A → Prop)
    (host visitor : Context A) (sign : Bool) (a : A)
    (hh : Formula.eval ρ (host.fill (.lit sign a)))
    (hv : Formula.eval ρ (visitor.fill (.lit (!sign) a))) :
    Formula.eval ρ (eliminate host visitor) := by
  have hHost : Tree.holds ρ (selected host (.lit sign a)) :=
    (plug_leaf_interp ρ host (.lit sign a)).mpr hh
  have hVisitor : Tree.holds ρ (selected visitor (.lit (!sign) a)) :=
    (plug_leaf_interp ρ visitor (.lit (!sign) a)).mpr hv
  exact (result_corresponds ρ host visitor).mp
    (three_steps_sound ρ host visitor sign a hHost hVisitor)

/-! ## First-order lifting: applied uniformly to both chosen premises. -/

/-- The tableau proof remains valid after a uniform syntactic term
substitution that makes the selected atoms identical. -/
theorem soundness_via_tableaux_after_unification
    {Func : Type u} {Pred : Type v}
    (θ : Nat → FirstOrder.Term Func)
    (ρ : FirstOrder.Atom Func Pred → Prop)
    (host visitor : Context (FirstOrder.Atom Func Pred))
    (sign : Bool) (a b : FirstOrder.Atom Func Pred)
    (hUnifier : FirstOrder.Atom.subst θ a = FirstOrder.Atom.subst θ b)
    (hh : Formula.eval ρ
      (Formula.mapAtoms (FirstOrder.Atom.subst θ)
        (host.fill (.lit sign a))))
    (hv : Formula.eval ρ
      (Formula.mapAtoms (FirstOrder.Atom.subst θ)
        (visitor.fill (.lit (!sign) b)))) :
    Formula.eval ρ
      (Formula.mapAtoms (FirstOrder.Atom.subst θ)
        (eliminate host visitor)) := by
  have hh' : Formula.eval ρ
      ((Context.mapAtoms (FirstOrder.Atom.subst θ) host).fill
        (.lit sign (FirstOrder.Atom.subst θ a))) := by
    simpa only [Context.map_fill, Formula.mapAtoms] using hh
  have hv0 : Formula.eval ρ
      ((Context.mapAtoms (FirstOrder.Atom.subst θ) visitor).fill
        (.lit (!sign) (FirstOrder.Atom.subst θ b))) := by
    simpa only [Context.map_fill, Formula.mapAtoms] using hv
  have hv' : Formula.eval ρ
      ((Context.mapAtoms (FirstOrder.Atom.subst θ) visitor).fill
        (.lit (!sign) (FirstOrder.Atom.subst θ a))) := by
    simpa only [hUnifier] using hv0
  have hr := soundness_via_tableaux ρ
    (Context.mapAtoms (FirstOrder.Atom.subst θ) host)
    (Context.mapAtoms (FirstOrder.Atom.subst θ) visitor)
    sign (FirstOrder.Atom.subst θ a) hh' hv'
  unfold eliminate at hr ⊢
  simpa only [Context.map_fill, Formula.mapAtoms] using hr

/-- Universal-closure corollary for first-order Skolemized premises.
No reliance on correctness of a Prolog implementation or on the previous
MSEL unmarked soundness lemma. -/
theorem soundness_via_tableaux_universally_closed
    {Func : Type u} {Pred : Type v} {D : Type w}
    (I : FirstOrder.Interpretation Func Pred D)
    (θ : Nat → FirstOrder.Term Func)
    (host visitor : Context (FirstOrder.Atom Func Pred))
    (sign : Bool) (a b : FirstOrder.Atom Func Pred)
    (hUnifier : FirstOrder.Atom.subst θ a = FirstOrder.Atom.subst θ b)
    (hh : FirstOrder.UniversallyTrue I (host.fill (.lit sign a)))
    (hv : FirstOrder.UniversallyTrue I (visitor.fill (.lit (!sign) b))) :
    FirstOrder.UniversallyTrue I
      (Formula.mapAtoms (FirstOrder.Atom.subst θ)
        (eliminate host visitor)) := by
  intro σ
  apply soundness_via_tableaux_after_unification θ
    (FirstOrder.Atom.eval I σ) host visitor sign a b hUnifier
  · exact FirstOrder.universal_instantiation I θ
      (host.fill (.lit sign a)) hh σ
  · exact FirstOrder.universal_instantiation I θ
      (visitor.fill (.lit (!sign) b)) hv σ

end MSEL.TableauProof
