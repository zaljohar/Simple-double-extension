import MLEST
import Challenge

open FirstOrder FirstOrder.Language

namespace MLEST
open Reference

theorem positive_only {A : Type} (m m' : Membership A)
    (h : ∀ i, 1 ≤ i → m' i = m i) : Theory m' ↔ Theory m := by
  have transfer (a b : Membership A) (hab : ∀ i, 1 ≤ i → b i = a i)
      (T : Theory a) : Theory b :=
    ⟨by simpa only [Ext, hab 1 le_rfl] using T.ext1,
      fun n hn => AtLevel.congr hn (fun i hi _ => hab i hi) (T.levels n hn),
      induction_congr (hab 1 le_rfl) T.induction⟩
  exact ⟨transfer m' m (fun i hi => (h i hi).symm), transfer m m' h⟩

example : ReferenceModelTarget := exists_model
example : ReferenceConsistent := reference_consistent
example : EnlargementObligation := enlarge_stage
example : LimitObligation := limit_exists

#print axioms positive_only
#print axioms recode
#print axioms induction_congr
#print axioms derives_sound
end MLEST
