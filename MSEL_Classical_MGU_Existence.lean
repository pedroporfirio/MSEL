import MSEL_Classical_Unification_Support
import MSEL_MGU_Checked_Proofs

/-! Classical Robinson-style unification existence on finite term lists.
Eliminating a forced variable decreases finite variable support. The result
has the universal factorization property on ALL variables. -/
namespace MSEL.ClassicalUnification
universe u v
open FirstOrder Thesis Thesis.Lifting

noncomputable def support {Func : Type u} (xs ys : List (Term Func)) : Finset Nat :=
  (both xs ys).toFinset

theorem binding_factor {Func : Type u} (sigma : Nat → Term Func) (n : Nat) (t : Term Func)
    (forced : sigma n = Term.subst sigma t) : compose sigma (Thesis.Lifting.bind n t) = sigma := by
  funext k
  by_cases hk : k = n
  · subst k
    simpa only [compose,Thesis.Lifting.bind,ite_true] using forced.symm
  · simp [compose,Thesis.Lifting.bind,hk,Term.subst]

theorem binding_support_subset {Func : Type u} (xs ys : List (Term Func)) (n : Nat) (t : Term Func)
    (included : ∀ k, k ∈ Thesis.Variables.term t → k ∈ both xs ys)
    (free : n ∉ Thesis.Variables.term t) :
    support (xs.map (Term.subst (Thesis.Lifting.bind n t)))
      (ys.map (Term.subst (Thesis.Lifting.bind n t))) ⊆ (support xs ys).erase n := by
  classical
  intro k hk
  have hm : k ∈ both (xs.map (Term.subst (Thesis.Lifting.bind n t)))
      (ys.map (Term.subst (Thesis.Lifting.bind n t))) := by simpa only [support,List.mem_toFinset] using hk
  have handle : ∀ j, j ∈ both xs ys → k ∈ Thesis.Variables.term (Thesis.Lifting.bind n t j) →
      k ∈ (support xs ys).erase n := by
    intro j hj hvalue
    by_cases he : j = n
    · subst j
      have hkt : k ∈ Thesis.Variables.term t := by simpa [Thesis.Lifting.bind] using hvalue
      have hkn : k ≠ n := by intro he; subst k; exact free hkt
      exact Finset.mem_erase.mpr ⟨hkn,by simpa only [support,List.mem_toFinset] using included k hkt⟩
    · have hkj : k = j := by simpa [Thesis.Lifting.bind,he,Thesis.Variables.term] using hvalue
      subst k
      exact Finset.mem_erase.mpr ⟨he,by simpa only [support,List.mem_toFinset] using hj⟩
  rcases List.mem_append.mp hm with hx | hy
  · obtain ⟨j,hj,hk⟩ := vars_subst_list (Thesis.Lifting.bind n t) xs k hx
    exact handle j (List.mem_append_left _ hj) hk
  · obtain ⟨j,hj,hk⟩ := vars_subst_list (Thesis.Lifting.bind n t) ys k hy
    exact handle j (List.mem_append_right _ hj) hk

theorem binding_support_decreases {Func : Type u} (xs ys : List (Term Func)) (n : Nat) (t : Term Func)
    (present : n ∈ both xs ys) (included : ∀ k, k ∈ Thesis.Variables.term t → k ∈ both xs ys)
    (free : n ∉ Thesis.Variables.term t) :
    (support (xs.map (Term.subst (Thesis.Lifting.bind n t)))
      (ys.map (Term.subst (Thesis.Lifting.bind n t)))).card < (support xs ys).card := by
  have hs := Finset.card_le_card (binding_support_subset xs ys n t included free)
  have hp : n ∈ support xs ys := by simpa only [support,List.mem_toFinset] using present
  have ht := Finset.card_erase_lt_of_mem hp
  omega

def ListMostGeneral {Func : Type u} (mu : Nat → Term Func) (xs ys : List (Term Func)) : Prop :=
  xs.map (Term.subst mu) = ys.map (Term.subst mu) ∧
  ∀ sigma, xs.map (Term.subst sigma) = ys.map (Term.subst sigma) →
    ∃ delta, compose delta mu = sigma

theorem maps_after_binding {Func : Type u} (xs ys : List (Term Func))
    (sigma : Nat → Term Func) (n : Nat) (t : Term Func)
    (unifies : xs.map (Term.subst sigma) = ys.map (Term.subst sigma))
    (forced : sigma n = Term.subst sigma t) :
    (xs.map (Term.subst (Thesis.Lifting.bind n t))).map (Term.subst sigma) =
      (ys.map (Term.subst (Thesis.Lifting.bind n t))).map (Term.subst sigma) := by
  rw [terms_compose,terms_compose,binding_factor sigma n t forced]
  exact unifies

/-- General classical existence theorem. The recursion eliminates one
variable of the finite problem at each strict step; finding disagreements
only decomposes terms and never assumes a unification oracle. -/
theorem list_mgu_exists {Func : Type u} (xs ys : List (Term Func))
    (sigma : Nat → Term Func) (unifies : xs.map (Term.subst sigma) = ys.map (Term.subst sigma)) :
    ∃ mu, ListMostGeneral mu xs ys := by
  classical
  have main : ∀ N : Nat, ∀ xs ys : List (Term Func), (support xs ys).card = N →
      ∀ sigma, xs.map (Term.subst sigma) = ys.map (Term.subst sigma) →
        ∃ mu, ListMostGeneral mu xs ys := by
    intro N
    induction N using Nat.strongRecOn with
    | ind N lower =>
        intro xs ys count sigma unifies
        by_cases identical : xs = ys
        · subst ys
          exact ⟨Term.var,rfl,fun rho _ => ⟨rho,compose_identity_right rho⟩⟩
        · obtain ⟨n,t,present,included,different,forced⟩ := list_disagreement xs ys sigma unifies identical
          have free := occurs_check sigma n t different (forced sigma unifies)
          let mu := Thesis.Lifting.bind n t
          have smaller : (support (xs.map (Term.subst mu)) (ys.map (Term.subst mu))).card < N := by
            rw [← count]
            exact binding_support_decreases xs ys n t present included free
          have hnew := maps_after_binding xs ys sigma n t unifies (forced sigma unifies)
          obtain ⟨nu,nuSolves,nuGeneral⟩ := lower _ smaller
            (xs.map (Term.subst mu)) (ys.map (Term.subst mu)) rfl sigma hnew
          refine ⟨compose nu mu, ?_, ?_⟩
          · simpa only [terms_compose] using nuSolves
          · intro rho hrho
            have hforce := forced rho hrho
            have hnewRho := maps_after_binding xs ys rho n t hrho hforce
            obtain ⟨delta,factor⟩ := nuGeneral rho hnewRho
            refine ⟨delta, ?_⟩
            rw [compose_assoc,factor]
            exact binding_factor rho n t hforce
  exact main (support xs ys).card xs ys rfl sigma unifies

/-- Supplies the exact classical theorem parameter requested by v18/v19.
No MSEL derivability, correspondence or completeness premise is used. -/
theorem atom_mgu_existence (Func : Type u) (Pred : Type v) : Thesis.MGU.Existence Func Pred := by
  intro a b witness
  obtain ⟨sigma,unifies⟩ := witness
  have predicates : a.pred = b.pred := by
    have hp := congrArg (fun c : Atom Func Pred => c.pred) unifies
    simpa only [Atom.subst] using hp
  have arguments : a.args.map (Term.subst sigma) = b.args.map (Term.subst sigma) :=
    congrArg Atom.args unifies
  obtain ⟨mu,solves,general⟩ := list_mgu_exists a.args b.args sigma arguments
  refine ⟨mu,?_,?_⟩
  · cases a with
    | mk ap aa =>
      cases b with
      | mk bp ba =>
        change ap = bp at predicates
        change aa.map (Term.subst mu) = ba.map (Term.subst mu) at solves
        subst bp
        simpa only [Atom.subst] using congrArg (Atom.mk ap) solves
  · intro rho hrho
    exact general rho (congrArg Atom.args hrho)

end MSEL.ClassicalUnification



