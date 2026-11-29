import DESTUVPairing.MatchingModel
import DESTUVPairing.SelectedFrame
import DESTUVPairing.RankRecode

set_option autoImplicit false
set_option maxHeartbeats 0
namespace DESTUVPairing

/-- O1: reflecting tagged-rank frame existence for every finite uniformity
fragment. The frame has standard internal naturals, an external rank cut,
and bounded representation for ALL first-language formulas. -/
theorem exists_finite_rank_frame (active : Set Formula) (_hf : active.Finite) :
    ∃ (X R : Type) (order : LinearOrder R), Nonempty (@RankFrame X R order active) := by
  let : Countable TaggedHierarchy.FrameObjects := TaggedHierarchy.countable_objects
  let : Countable TaggedHierarchy.ChosenRanks := TaggedHierarchy.countable_ranks
  let : Small.{0} TaggedHierarchy.FrameObjects := Countable.toSmall _
  let : Small.{0} TaggedHierarchy.ChosenRanks := Countable.toSmall _
  let X := Shrink TaggedHierarchy.FrameObjects
  let R := Shrink TaggedHierarchy.ChosenRanks
  let e := (equivShrink TaggedHierarchy.FrameObjects).symm
  let f := (orderIsoShrink TaggedHierarchy.ChosenRanks).symm
  exact ⟨X, R, inferInstance, ⟨(TaggedHierarchy.chosenFrame active).recode e f⟩⟩

end DESTUVPairing
