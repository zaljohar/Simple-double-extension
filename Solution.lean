import DEST.USPairing
import DEST.Pairing
import DEST.Model
import DEST.Specification
import DEST.SemanticAudit
import DEST.ReferenceLogic
import DESTUVPairing.OpenObligations
import DESTUVPairing.Compactness

set_option autoImplicit false
set_option maxHeartbeats 0

namespace DESTVerification

/-- Bridge from the actual construction to the independently stated challenge. -/
theorem exists_model : ∃ (D : Set DEST.A) (r : D → D → Prop)
    (num : ℕ → D) (w : D), ModelSpec D r num w := by
  obtain ⟨r, hax, hwf, hw, hn⟩ := DEST.exists_DEST_model
  refine ⟨DEST.M, r, DEST.numeral, DEST.omegaObj, ?_⟩
  exact ⟨hax, hwf, hw, hn, DEST.numeral_injective, DEST.numeral_zero,
    DEST.numeral_succ, DEST.omega_exact, DEST.omega_inductive,
    DEST.omega_least_inductive, DEST.natural_induction, DEST.full_set_induction⟩

end DESTVerification

namespace DESTSemantic

/-- The old endpoint and the independent closed-sentence reference theory
    hold in exactly the same model. The consistency proof is a consequence. -/
theorem exists_audited_model : ∃ (D : Set DEST.A) (r : D → D → Prop)
    (num : ℕ → D) (w : D),
    DESTVerification.ModelSpec D r num w ∧
    DESTReference.Satisfies (DESTVerification.first D) r := by
  obtain ⟨D, r, num, w, h⟩ := DESTVerification.exists_model
  exact ⟨D, r, num, w, h, model_satisfies_reference D r num w h⟩

/-- The reference theory has a nonempty ordinary first-order model. -/
theorem exists_reference_model : ∃ (X : Type 1) (m1 m2 : X → X → Prop),
    Nonempty X ∧ DESTReference.Satisfies m1 m2 ∧ WellFounded m1 := by
  obtain ⟨D, r, num, w, h, hsat⟩ := exists_audited_model
  exact ⟨D, DESTVerification.first D, r, ⟨w⟩, hsat, h.2.1⟩

/-- No derivation of falsity in the declared classical first-order calculus. -/
theorem reference_consistent : DESTReference.Consistent := by
  obtain ⟨X, m1, m2, _, hsat, _⟩ := exists_reference_model
  exact DESTReference.consistent_of_model m1 m2 hsat

end DESTSemantic

namespace DESTPairing

/-- Same carrier and same model specification as the original verified theorem. -/
theorem exists_model_with_pairing : ∃ (D : Set DEST.A) (r : D → D → Prop)
    (num : ℕ → D) (w : D), DESTVerification.ModelSpec D r num w ∧
    ExtendedSatisfies (DESTVerification.first D) r ∧
    Pairing (DESTVerification.first D) ∧
    ∃ v i g : D, MixedSingletonBijection (DESTVerification.first D) r v i g := by
  obtain ⟨r, hax, hwf, hw, hn⟩ := DEST.exists_DEST_model
  have h : DESTVerification.ModelSpec DEST.M r DEST.numeral DEST.omegaObj :=
    ⟨hax, hwf, hw, hn, DEST.numeral_injective, DEST.numeral_zero,
     DEST.numeral_succ, DEST.omega_exact, DEST.omega_inductive,
     DEST.omega_least_inductive, DEST.natural_induction, DEST.full_set_induction⟩
  have hsat := DESTSemantic.model_satisfies_reference DEST.M r DEST.numeral DEST.omegaObj h
  have hp := original_model_pairing
  exact ⟨DEST.M, r, DEST.numeral, DEST.omegaObj, h,
    (extended_correct _ _).mpr ⟨hsat, hp⟩, hp, mixed_cantorian _ _ hsat hp⟩

/-- Syntactic consistency of the reference theory with the new closed sentence. -/
theorem extended_consistent : ExtendedConsistent := by
  obtain ⟨D, r, num, w, _, hs, _, _⟩ := exists_model_with_pairing
  exact extended_consistent_of_model (DESTVerification.first D) r hs

end DESTPairing

namespace DESTUSPairing

/-- Unconditional in Lean's foundations, using the already constructed rank cut. -/
theorem exists_US_pairing_model : ModelExists := by
  obtain ⟨r, h, hu, ht⟩ := DESTRank.rank_original_SU_TI
  have hp := DESTRank.rank_model_pairing
  exact ⟨DESTRank.Carrier, DESTRank.mem₁, r, inferInstance,
    (satisfies_correct _ _).mpr ⟨h, hu, hp⟩, h, hu, hp, ht,
    mixed_cantorian_original _ _ h hp⟩

theorem consistent_US_pairing : Consistent := by
  obtain ⟨X, m, r, _, hs, _⟩ := exists_US_pairing_model
  exact consistent_of_model m r hs

end DESTUSPairing

set_option autoImplicit false
set_option maxHeartbeats 0
namespace DESTUVPairing

theorem every_finite_fragment (active : Set Formula) (hf : active.Finite) : FragmentExists active := by
  obtain ⟨X,R,order,⟨frame⟩⟩ := exists_finite_rank_frame active hf
  let : LinearOrder R := order
  exact fragment_of_frame frame

/-- Unconditional model existence for the frozen first-order axiom schemes. -/
theorem exists_model_with_pairing : ModelExists :=
  finite_fragments_to_model every_finite_fragment

end DESTUVPairing
