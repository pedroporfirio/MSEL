import MSEL_Instance_Pullback
namespace MSEL.Thesis.InstanceReflection
universe u v

theorem true_pullback {A : Type u} {B : Type v} (m : A → B)
    (f : ScopedFormula A) (h : ScopedFormula.mapAtoms m f = .verum) : f = .verum := by
  cases f <;> simp_all [ScopedFormula.mapAtoms]

theorem conj_pullback {A : Type u} {B : Type v} (m : A → B)
    (f : ScopedFormula A) (x y : ScopedFormula B)
    (h : ScopedFormula.mapAtoms m f = .conj x y) :
    ∃ l r, f = .conj l r ∧ ScopedFormula.mapAtoms m l = x ∧ ScopedFormula.mapAtoms m r = y := by
  cases f <;> simp [ScopedFormula.mapAtoms] at h
  case conj l r => exact ⟨l,r,rfl,h⟩

theorem disj_pullback {A : Type u} {B : Type v} (m : A → B)
    (f : ScopedFormula A) (x y : ScopedFormula B)
    (h : ScopedFormula.mapAtoms m f = .disj x y) :
    ∃ l r, f = .disj l r ∧ ScopedFormula.mapAtoms m l = x ∧ ScopedFormula.mapAtoms m r = y := by
  cases f <;> simp [ScopedFormula.mapAtoms] at h
  case disj l r => exact ⟨l,r,rfl,h⟩

theorem mark_pullback {A : Type u} {B : Type v} (m : A → B)
    (f : ScopedFormula A) (id : Nat) (s : Bool) (a : B) (x : ScopedFormula B)
    (h : ScopedFormula.mapAtoms m f = .mark id s a x) :
    ∃ b body, f = .mark id s b body ∧ m b = a ∧ ScopedFormula.mapAtoms m body = x := by
  cases f <;> simp [ScopedFormula.mapAtoms] at h
  case mark originalId originalSign b body =>
    obtain ⟨rfl,rfl,hb,hbody⟩ := h
    exact ⟨b,body,rfl,hb,hbody⟩

theorem boolean_rule_pullback {A : Type u} {B : Type v} (m : A → B)
    {x y : ScopedFormula B} (r : Boolean.NNFRule x y)
    (f : ScopedFormula A) (h : ScopedFormula.mapAtoms m f = x) :
    ∃ g, Boolean.NNFRule f g ∧ ScopedFormula.mapAtoms m g = y := by
  cases r with
  | andTrueRight x =>
      obtain ⟨l,z,rfl,hl,hz⟩ := conj_pullback m f _ .verum h
      have he := true_pullback m z hz
      subst z
      exact ⟨l,.andTrueRight l,hl⟩
  | andTrueLeft x =>
      obtain ⟨z,l,rfl,hz,hl⟩ := conj_pullback m f .verum _ h
      have he := true_pullback m z hz
      subst z
      exact ⟨l,.andTrueLeft l,hl⟩
  | andFalseRight x =>
      obtain ⟨l,z,rfl,hl,hz⟩ := conj_pullback m f _ .falsum h
      have he := false_pullback m z hz
      subst z
      exact ⟨.falsum,.andFalseRight l,rfl⟩
  | andFalseLeft x =>
      obtain ⟨z,l,rfl,hz,hl⟩ := conj_pullback m f .falsum _ h
      have he := false_pullback m z hz
      subst z
      exact ⟨.falsum,.andFalseLeft l,rfl⟩
  | orFalseRight x =>
      obtain ⟨l,z,rfl,hl,hz⟩ := disj_pullback m f _ .falsum h
      have he := false_pullback m z hz
      subst z
      exact ⟨l,.orFalseRight l,hl⟩
  | orFalseLeft x =>
      obtain ⟨z,l,rfl,hz,hl⟩ := disj_pullback m f .falsum _ h
      have he := false_pullback m z hz
      subst z
      exact ⟨l,.orFalseLeft l,hl⟩
  | orTrueRight x =>
      obtain ⟨l,z,rfl,hl,hz⟩ := disj_pullback m f _ .verum h
      have he := true_pullback m z hz
      subst z
      exact ⟨.verum,.orTrueRight l,rfl⟩
  | orTrueLeft x =>
      obtain ⟨z,l,rfl,hz,hl⟩ := disj_pullback m f .verum _ h
      have he := true_pullback m z hz
      subst z
      exact ⟨.verum,.orTrueLeft l,rfl⟩

theorem boolean_rewrite_pullback {A : Type u} {B : Type v} (m : A → B)
    {x y : ScopedFormula B} (r : Boolean.Rewrite x y)
    (f : ScopedFormula A) (h : ScopedFormula.mapAtoms m f = x) :
    ∃ g, Boolean.Rewrite f g ∧ ScopedFormula.mapAtoms m g = y := by
  induction r generalizing f with
  | basic r =>
      obtain ⟨g,hg,he⟩ := boolean_rule_pullback m r f h
      exact ⟨g,.basic hg,he⟩
  | refl x => exact ⟨f,.refl f,h⟩
  | @context c x y r ih =>
      obtain ⟨d,body,rfl,hd,hbody⟩ := fill_pullback m c f x h
      obtain ⟨g,hg,he⟩ := ih body hbody
      exact ⟨d.fill g,.context d hg,by rw [ScopedContext.map_fill,hd,he]⟩
  | trans r t ihr iht =>
      obtain ⟨g,hg,he⟩ := ihr f h
      obtain ⟨z,hz,he'⟩ := iht g he
      exact ⟨z,.trans hg hz,he'⟩

end MSEL.Thesis.InstanceReflection

