import MSEL_Scoped_Boolean_Calculus

/-!
Transport of the displayed simplification phases, without replacing them by
an assumption of commutation. A visitor may be simplified before insertion
or in its recorded continuation afterwards. Whole-state substitution transports
the very same syntactic rule and occurrence path.
-/
namespace MSEL.Thesis
universe u v

namespace Path
def compose {A : Type u} : Path A → Path A → Path A
  | .hole, d => d
  | .conjLeft c y, d => .conjLeft (compose c d) y
  | .conjRight y c, d => .conjRight y (compose c d)
  | .disjLeft c y, d => .disjLeft (compose c d) y
  | .disjRight y c, d => .disjRight y (compose c d)
  | .neg c, d => .neg (compose c d)
  | .implLeft c y, d => .implLeft (compose c d) y
  | .implRight y c, d => .implRight y (compose c d)
  | .body id s a q c, d => .body id s a q (compose c d)

theorem fill_compose {A : Type u} (c d : Path A) (x : Source A) :
    (compose c d).fill x = c.fill (d.fill x) := by
  induction c with
  | hole => rfl
  | conjLeft c y ih => simp [compose, fill, ih]
  | conjRight y c ih => simp [compose, fill, ih]
  | disjLeft c y ih => simp [compose, fill, ih]
  | disjRight y c ih => simp [compose, fill, ih]
  | neg c ih => simp [compose, fill, ih]
  | implLeft c y ih => simp [compose, fill, ih]
  | implRight y c ih => simp [compose, fill, ih]
  | body id s a q c ih => simp [compose, fill, ih]

def mapAtoms {A : Type u} {B : Type v} (f : A → B) : Path A → Path B
  | .hole => .hole
  | .conjLeft c y => .conjLeft (mapAtoms f c) (y.mapAtoms f)
  | .conjRight y c => .conjRight (y.mapAtoms f) (mapAtoms f c)
  | .disjLeft c y => .disjLeft (mapAtoms f c) (y.mapAtoms f)
  | .disjRight y c => .disjRight (y.mapAtoms f) (mapAtoms f c)
  | .neg c => .neg (mapAtoms f c)
  | .implLeft c y => .implLeft (mapAtoms f c) (y.mapAtoms f)
  | .implRight y c => .implRight (y.mapAtoms f) (mapAtoms f c)
  | .body id s a q c => .body id s (f a) q (mapAtoms f c)

theorem map_fill {A : Type u} {B : Type v} (f : A → B) (c : Path A) (x : Source A) :
    (c.fill x).mapAtoms f = (c.mapAtoms f).fill (x.mapAtoms f) := by
  induction c with
  | hole => rfl
  | conjLeft c y ih => simp [mapAtoms, fill, Source.mapAtoms, ih]
  | conjRight y c ih => simp [mapAtoms, fill, Source.mapAtoms, ih]
  | disjLeft c y ih => simp [mapAtoms, fill, Source.mapAtoms, ih]
  | disjRight y c ih => simp [mapAtoms, fill, Source.mapAtoms, ih]
  | neg c ih => simp [mapAtoms, fill, Source.mapAtoms, ih]
  | implLeft c y ih => simp [mapAtoms, fill, Source.mapAtoms, ih]
  | implRight y c ih => simp [mapAtoms, fill, Source.mapAtoms, ih]
  | body id s a q c ih => simp [mapAtoms, fill, Source.mapAtoms, ih]
end Path

theorem simplification_in_context {A : Type u} {x y : Source A}
    (r : Simplifies x y) (c : Path A) : Simplifies (c.fill x) (c.fill y) := by
  cases r with
  | inside d r =>
      rw [← Path.fill_compose, ← Path.fill_compose]
      exact .inside (c.compose d) r

theorem constant_rule_map {A : Type u} {B : Type v} (f : A → B)
    {x y : Source A} (r : ConstantRule x y) :
    ConstantRule (x.mapAtoms f) (y.mapAtoms f) := by
  cases r <;> constructor

theorem simplification_map {A : Type u} {B : Type v} (f : A → B)
    {x y : Source A} (r : Simplifies x y) :
    Simplifies (x.mapAtoms f) (y.mapAtoms f) := by
  cases r with
  | inside c r =>
      rw [Path.map_fill, Path.map_fill]
      exact .inside (c.mapAtoms f) (constant_rule_map f r)

theorem simplification_in_marked_continuation {A : Type u} {x y : Source A}
    (r : Simplifies x y) (host : Path A) (id : Nat) (s : Bool) (a : A) :
    Simplifies (host.markedInsert id s a x) (host.markedInsert id s a y) := by
  have h := simplification_in_context r
    (host.compose (.body id s a (host.polarity true) .hole))
  simpa only [Path.fill_compose, Path.fill, Path.markedInsert] using h

theorem simplification_after_substitution
    {Func : Type u} {Pred : Type v} (θ : Nat → FirstOrder.Term Func)
    {x y : Source (FirstOrder.Atom Func Pred)} (r : Simplifies x y) :
    Simplifies (substitute θ x) (substitute θ y) :=
  simplification_map (FirstOrder.Atom.subst θ) r

/-- A discharged/empty true continuation represents a retained bracketed
literal. It is NOT replaced by an eligible unmarked literal in the proof
syntax: the ID remains and the empty body offers no contraction occurrence.
The Boolean meaning agrees with the displayed standalone literal for BOTH
choices of adjustment. -/
def terminalMark {A : Type u} (id : Nat) (s : Bool) (a : A) (q : Bool) : Source A :=
  .block id s a q .verum

theorem terminal_mark_equiv {A : Type u} (ρ : A → Prop)
    (id : Nat) (s : Bool) (a : A) (q : Bool) :
    RawFormula.eval ρ (terminalMark id s a q).erase ↔ Formula.litTruth ρ s a := by
  cases q <;> simp [terminalMark, Source.erase, RawFormula.eval]

theorem terminal_mark_ids {A : Type u} (id : Nat) (s : Bool) (a : A) (q : Bool) :
    (terminalMark id s a q).ids = [id] := rfl

end MSEL.Thesis
