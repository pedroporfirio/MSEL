import MSEL_Source_Reflection
import MSEL_Fresh_Instance_Recovery
namespace MSEL.Thesis.InstanceReflection
universe u v
open FirstOrder Reflection Lifting

/-- Structural inverses use only the preservation of formula constructors;
the map on atoms need not be injective. -/
theorem fill_pullback {A : Type u} {B : Type v} (m : A → B)
    (c : ScopedContext B) (f : ScopedFormula A) (g : ScopedFormula B)
    (h : ScopedFormula.mapAtoms m f = c.fill g) :
    ∃ (d : ScopedContext A) (body : ScopedFormula A), f = d.fill body ∧ d.mapAtoms m = c ∧ ScopedFormula.mapAtoms m body = g := by
  induction c generalizing f with
  | hole => exact ⟨.hole,f,rfl,rfl,h⟩
  | conjLeft c y ih =>
      cases f <;> simp [ScopedFormula.mapAtoms,ScopedContext.fill] at h
      case conj x z =>
        obtain ⟨hx,hz⟩ := h
        obtain ⟨d,body,rfl,hd,hb⟩ := ih x hx
        exact ⟨.conjLeft d z,body,rfl,by simp only [ScopedContext.mapAtoms,hd,hz],hb⟩
  | conjRight y c ih =>
      cases f <;> simp [ScopedFormula.mapAtoms,ScopedContext.fill] at h
      case conj z x =>
        obtain ⟨hz,hx⟩ := h
        obtain ⟨d,body,rfl,hd,hb⟩ := ih x hx
        exact ⟨.conjRight z d,body,rfl,by simp only [ScopedContext.mapAtoms,hd,hz],hb⟩
  | disjLeft c y ih =>
      cases f <;> simp [ScopedFormula.mapAtoms,ScopedContext.fill] at h
      case disj x z =>
        obtain ⟨hx,hz⟩ := h
        obtain ⟨d,body,rfl,hd,hb⟩ := ih x hx
        exact ⟨.disjLeft d z,body,rfl,by simp only [ScopedContext.mapAtoms,hd,hz],hb⟩
  | disjRight y c ih =>
      cases f <;> simp [ScopedFormula.mapAtoms,ScopedContext.fill] at h
      case disj z x =>
        obtain ⟨hz,hx⟩ := h
        obtain ⟨d,body,rfl,hd,hb⟩ := ih x hx
        exact ⟨.disjRight z d,body,rfl,by simp only [ScopedContext.mapAtoms,hd,hz],hb⟩
  | markBody id s a c ih =>
      cases f <;> simp [ScopedFormula.mapAtoms,ScopedContext.fill] at h
      case mark originalId originalSign originalAtom originalBody =>
        obtain ⟨rfl,rfl,ha,hbody⟩ := h
        obtain ⟨d,body,rfl,hd,hb⟩ := ih originalBody hbody
        exact ⟨.markBody originalId originalSign originalAtom d,body,rfl,
          by simp only [ScopedContext.mapAtoms,ha,hd],hb⟩

theorem literal_pullback {A : Type u} {B : Type v} (m : A → B)
    (f : ScopedFormula A) (s : Bool) (a : B) (h : ScopedFormula.mapAtoms m f = .lit s a) :
    ∃ b, f = .lit s b ∧ m b = a := by
  cases f <;> simp [ScopedFormula.mapAtoms] at h
  case lit t b =>
    obtain ⟨rfl,hb⟩ := h
    exact ⟨b,rfl,hb⟩

theorem selected_pullback {A : Type u} {B : Type v} (m : A → B)
    (c : ScopedContext B) (f : ScopedFormula A) (s : Bool) (a : B)
    (h : ScopedFormula.mapAtoms m f = c.fill (.lit s a)) :
    ∃ (d : ScopedContext A) (b : A), f = d.fill (.lit s b) ∧ d.mapAtoms m = c ∧ m b = a := by
  obtain ⟨d,body,hf,hd,hb⟩ := fill_pullback m c f (.lit s a) h
  obtain ⟨b,rfl,ha⟩ := literal_pullback m body s a hb
  exact ⟨d,b,hf,hd,ha⟩

theorem false_pullback {A : Type u} {B : Type v} (m : A → B)
    (f : ScopedFormula A) (h : ScopedFormula.mapAtoms m f = .falsum) : f = .falsum := by
  cases f <;> simp_all [ScopedFormula.mapAtoms]

@[simp] theorem embed_map {A : Type u} {B : Type v} (m : A → B) (f : ScopedFormula A) :
    embed (ScopedFormula.mapAtoms m f) = (embed f).mapAtoms m := by
  induction f <;> simp_all [embed,ScopedFormula.mapAtoms,Source.mapAtoms]

@[simp] theorem path_map {A : Type u} {B : Type v} (m : A → B) (c : ScopedContext A) :
    path (c.mapAtoms m) = (path c).mapAtoms m := by
  induction c <;> simp_all [path,ScopedContext.mapAtoms,Path.mapAtoms]

theorem scoped_compose {Func : Type u} {Pred : Type v} (tau sigma : Nat → Term Func)
    (f : ScopedFormula (Atom Func Pred)) :
    ScopedFO.subst tau (ScopedFO.subst sigma f) = ScopedFO.subst (compose tau sigma) f := by
  induction f <;> simp_all [ScopedFO.subst,ScopedFormula.mapAtoms,atom_compose]

end MSEL.Thesis.InstanceReflection


