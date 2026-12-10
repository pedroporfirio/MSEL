import MSEL_Ground_Completeness
import MSEL_Simplification_Transport

/-! Reflection of the ground completeness construction into the unchanged
original annotated source rules. Positive NNF is embedded structurally;
marks become genuine source blocks with adjustment true. -/
namespace MSEL.Thesis.Reflection
universe u v
open FirstOrder

def embed {A : Type u} : ScopedFormula A → Source A
  | .lit s a => .lit s a
  | .falsum => .falsum
  | .verum => .verum
  | .conj x y => .conj (embed x) (embed y)
  | .disj x y => .disj (embed x) (embed y)
  | .mark id s a x => .block id s a true (embed x)

def path {A : Type u} : ScopedContext A → Path A
  | .hole => .hole
  | .conjLeft c y => .conjLeft (path c) (embed y)
  | .conjRight x c => .conjRight (embed x) (path c)
  | .disjLeft c y => .disjLeft (path c) (embed y)
  | .disjRight x c => .disjRight (embed x) (path c)
  | .markBody id s a c => .body id s a true (path c)

@[simp] theorem embed_fill {A : Type u} (c : ScopedContext A) (f : ScopedFormula A) :
    embed (c.fill f) = (path c).fill (embed f) := by
  induction c <;> simp_all [ScopedContext.fill, path, Path.fill, embed]

@[simp] theorem path_polarity {A : Type u} (c : ScopedContext A) :
    (path c).polarity true = true := by
  induction c <;> simp_all [path, Path.polarity]

@[simp] theorem embed_nnf {A : Type u} (f : ScopedFormula A) :
    (embed f).nnf true = f := by
  induction f <;> simp_all [embed, Source.nnf]

@[simp] theorem embed_oriented {A : Type u} (f : ScopedFormula A) :
    (embed f).Oriented true := by
  induction f <;> simp_all [embed, Source.Oriented]

@[simp] theorem embed_ids {A : Type u} (f : ScopedFormula A) :
    (embed f).ids = ScopedFormula.ids f := by
  induction f <;> simp_all [embed, Source.ids, ScopedFormula.ids]

@[simp] theorem path_insert {A : Type u} (c : ScopedContext A) (f : ScopedFormula A) :
    (path c).insert (embed f) = embed (c.fill f) := by
  simp [Path.insert]

@[simp] theorem path_markedInsert {A : Type u} (c : ScopedContext A)
    (id : Nat) (s : Bool) (a : A) (f : ScopedFormula A) :
    (path c).markedInsert id s a (embed f) = embed (c.fill (.mark id s a f)) := by
  simp [Path.markedInsert, embed]

@[simp] theorem path_sign {A : Type u} (c : ScopedContext A) (s : Bool) :
    (path c).effectiveSign s = s := by simp [Path.effectiveSign]

@[simp] theorem source_subst_identity {Func : Type u} {Pred : Type v}
    (f : Source (Atom Func Pred)) : substitute Term.var f = f := by
  induction f <;> simp_all [substitute, Source.mapAtoms, Clausal.atom_subst_identity]

def Inputs {Func : Type u} {Pred : Type v}
    (Γ : ScopedFormula (Atom Func Pred) → Prop) (x : Source (Atom Func Pred)) : Prop :=
  ∃ f, Γ f ∧ embed f = x

abbrev SourceDerives {Func : Type u} {Pred : Type v}
    (Γ : ScopedFormula (Atom Func Pred) → Prop) (f : ScopedFormula (Atom Func Pred)) :=
  Full.Proof (Inputs Γ) (embed f)

namespace SourceDerives
variable {Func : Type u} {Pred : Type v}
variable {Γ : ScopedFormula (Atom Func Pred) → Prop}

theorem given (f) (hf : Γ f) : SourceDerives Γ f := Full.Proof.given _ ⟨f,hf,rfl⟩

theorem marked (id : Nat) (h v : ScopedContext (Atom Func Pred))
    (s : Bool) (a b : Atom Func Pred) (unifies : a = b)
    (fresh : id ∉ (ScopedFormula.ids (h.fill (.lit s a)) ++
      ScopedFormula.ids (v.fill (.lit (!s) b))))
    (hh : SourceDerives Γ (h.fill (.lit s a)))
    (hv : SourceDerives Γ (v.fill (.lit (!s) b))) :
    SourceDerives Γ (h.fill (.mark id s a (v.fill .falsum))) := by
  have r := Rule.marked Term.var (path h) (path v) id s (!s) a b
    (by simp) (by simpa only [Clausal.atom_subst_identity] using unifies)
    (by simpa only [embed_fill, embed] using embed_oriented (h.fill (.lit s a)))
    (by simpa only [embed_fill, embed] using embed_oriented (v.fill (.lit (!s) b)))
    (by simpa only [embed_fill, embed, ← embed_ids] using fresh)
  have hp : ∀ x, x ∈ [ (path h).fill (.lit s a), (path v).fill (.lit (!s) b)] →
      Full.Proof (Inputs Γ) x := by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · simpa only [SourceDerives, embed_fill, embed] using hh
    · simpa only [SourceDerives, embed_fill, embed] using hv
  have out := Full.Proof.step (Full.Step.inference r) hp
  simpa only [← embed.eq_2, path_insert, path_markedInsert, source_subst_identity] using out

theorem contract (outer within : ScopedContext (Atom Func Pred))
    (id : Nat) (s : Bool) (a b : Atom Func Pred) (unifies : a = b)
    (h : SourceDerives Γ (outer.fill (.mark id s a (within.fill (.lit (!s) b))))) :
    SourceDerives Γ (outer.fill (.mark id s a (within.fill .falsum))) := by
  have r := Rule.contract Term.var (path outer) (path within) id s (!s) a b
    (by simp) (by simpa only [Clausal.atom_subst_identity] using unifies)
  have hp : ∀ x, x ∈ [(path outer).markedInsert id s a ((path within).fill (.lit (!s) b))] →
      Full.Proof (Inputs Γ) x := by
    intro x hx
    simp only [List.mem_singleton] at hx
    subst x
    simpa only [← embed_fill, ← embed.eq_1, path_markedInsert] using h
  have out := Full.Proof.step (Full.Step.inference r) hp
  simpa only [← embed.eq_2, path_insert, path_markedInsert, source_subst_identity] using out

theorem reduce (outer : ScopedContext (Atom Func Pred)) (id : Nat) (s : Bool)
    (a : Atom Func Pred) (h : SourceDerives Γ (outer.fill (.mark id s a .falsum))) :
    SourceDerives Γ (outer.fill .falsum) := by
  have r := Rule.reduce (path outer) id s a
  have hp : ∀ x, x ∈ [(path outer).markedInsert id s a .falsum] → Full.Proof (Inputs Γ) x := by
    intro x hx
    simp only [List.mem_singleton] at hx
    subst x
    simpa only [← embed.eq_2, path_markedInsert] using h
  have out := Full.Proof.step (Full.Step.inference r) hp
  simpa only [← embed.eq_2, path_insert] using out
 theorem constant_rule_reflect {x y : ScopedFormula (Atom Func Pred)}
    (r : Boolean.NNFRule x y) : ConstantRule (embed x) (embed y) := by
  cases r with
  | andTrueRight x => exact .V2 _
  | andTrueLeft x => exact .V2_left _
  | andFalseRight x => exact .F2 _
  | andFalseLeft x => exact .F2_left _
  | orFalseRight x => exact .F1 _
  | orFalseLeft x => exact .F1_left _
  | orTrueRight x => exact .V1 _
  | orTrueLeft x => exact .V1_left _

theorem rewrite_context {x y : ScopedFormula (Atom Func Pred)}
    (r : Boolean.Rewrite x y) (c : ScopedContext (Atom Func Pred))
    (h : SourceDerives Γ (c.fill x)) : SourceDerives Γ (c.fill y) := by
  induction r generalizing c with
  | basic r =>
      have sr := Simplifies.inside (path c) (constant_rule_reflect r)
      have out := Full.Proof.step (Full.Step.simplify sr) (by
        intro f hf
        simp only [List.mem_singleton] at hf
        subst f
        simpa only [SourceDerives, embed_fill] using h)
      simpa only [SourceDerives, embed_fill] using out
  | refl x => exact h
  | context d r ih =>
      have out := ih (Clausal.composeContext c d)
        (by simpa only [Clausal.fill_compose] using h)
      simpa only [Clausal.fill_compose] using out
  | trans r t ihr iht => exact iht c (ihr c h)

theorem simplify {x y : ScopedFormula (Atom Func Pred)}
    (r : Boolean.Rewrite x y) (h : SourceDerives Γ x) : SourceDerives Γ y :=
  rewrite_context r .hole h
end SourceDerives
end MSEL.Thesis.Reflection




