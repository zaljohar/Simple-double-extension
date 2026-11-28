import DEST.UniversalCollectionRankSpecification

set_option autoImplicit false
universe u
namespace DESTUC
open DESTReference DESTStrength

-- Statement fixtures only, never imported by UCSolution.
theorem uv_correct {X : Type u} (m r : X → X → Prop) :
    uvSentence.eval m r Fin.elim0 ↔ UV m r := by sorry

theorem up_correct {X : Type u} (m r : X → X → Prop) :
    upSentence.eval m r Fin.elim0 ↔ UP m r := by sorry

theorem uc2_correct {X : Type u} (m r : X → X → Prop) :
    uc2Sentence.eval m r Fin.elim0 ↔ UC2 m r := by sorry

theorem satisfies_iff_theory {X : Type u} (m r : X → X → Prop) :
    DESTUC.Satisfies m r ↔ Theory m r := by sorry

theorem finite_assignment_range {X : Type u} [Countable X] (m : X → X → Prop) (U : Set X)
    (qs : List Unary) (D : Set (Set X)) (h : HullData m U qs D) :
    ∃ F : X → Set X, Function.Injective F ∧
      (∀ B ∈ D, ∃ a, F a = B) ∧
      (∀ a, F a = Trace m a ↔ a ∈ U) ∧
      (∀ a, Protected m U qs (F a) → a ∉ U → a ∈ F a) ∧
      (∀ a, F a ∈ D) := by sorry

theorem standard_induction {X : Type u} (m : X → X → Prop) (num : ℕ → X) (w : X)
    (h : StandardNat m num w) (he : ∀ a b, (∀ y, m y a ↔ m y b) → a = b) :
    ∀ z, DESTOriginal.Zero m z → ∀ P : X → Prop, P z →
      (∀ a, DESTOriginal.Natural m z a → ∀ b, DESTOriginal.Succ m a b → P a → P b) →
      ∀ a, DESTOriginal.Natural m z a → P a := by sorry

theorem fragment_model_of_data {X : Type u} [Countable X] (m : X → X → Prop)
    (U : Set X) (qs : List Unary) (D : Set (Set X)) (num : ℕ → X) (w : X)
    (h : HullData m U qs D) (hn : StandardNat m num w) (hc : CollectionData m U D) :
    ∃ r : X → X → Prop, FragmentSat m r qs ∧ (∀ a, DESTOriginal.Uniform m r a ↔ a ∈ U) := by sorry

theorem consistent_of_rank_frames (h : RankFramesExist) : DESTUC.Consistent := by sorry

theorem model_of_rank_frames (h : RankFramesExist) :
    ∃ (X : Type) (m r : X → X → Prop), Nonempty X ∧ Theory m r := by sorry

-- These are independent comparator statement fixtures, not proof imports.
theorem rankFramesExist : RankFramesExist := by sorry

theorem consistent_UV_UP_UC2 : DESTUC.Consistent := by sorry

theorem model_UV_UP_UC2 :
    ∃ (X : Type) (m r : X → X → Prop), Nonempty X ∧ Theory m r := by sorry
end DESTUC
