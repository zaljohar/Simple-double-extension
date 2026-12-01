import MLEST.Enlargement

/-! All finite-depth models are assembled into a single model by a
nonprincipal ultraproduct, rather than by an assumed coherent tower. -/
noncomputable section
namespace MLEST.Reference
open FirstOrder FirstOrder.Language Filter
open scoped Filter

theorem limit_exists : LimitObligation := by
  intro h
  let S : (i : Nat) → FiniteStage (i+1) := fun i => Classical.choice (h (i+1) (by omega))
  let A : Nat → Type := fun i => (S i).A
  letI : ∀ i, Nonempty (A i) := fun i => (S i).inhabited
  letI : ∀ i, L.Structure (A i) := fun i => structureOf (S i).m
  let B := Product A
  letI : Nonempty B := ⟨mk (fun i => Classical.choice (S i).inhabited)⟩
  have H (d : Nat) (hd : 1 ≤ d) : Core (membershipOf B) d := by
    apply core_of_valid hd
    intro P c hc w
    apply product_valid c.formula _ w
    filter_upwards [eventual_tail d] with i hi
    intro val
    have Hc : Core (membershipOf (A i)) (i+1) := by
      change Core (@membershipOf (A i) (structureOf (S i).m)) (i+1)
      rw [membership_structure]
      exact coreOf (S i)
    exact core_valid Hc c (Code.allowed_mono (by omega) c hc) val
  refine ⟨B,inferInstance,membershipOf B,⟨(H 1 le_rfl).ext1,?_,(H 1 le_rfl).induction⟩⟩
  intro n hn
  exact (H n (by omega)).levels n hn le_rfl

end MLEST.Reference

namespace MLEST

theorem all_finite_models : ∀ d, 1 ≤ d → Nonempty (FiniteStage d) :=
  finite_models_conditional Base.base_exists Reference.enlarge_stage

theorem exists_model : ModelExists := Reference.limit_exists all_finite_models

end MLEST
