import DEST.UniversalCollectionSpecification
set_option autoImplicit false
universe u v
namespace DESTUC
open DESTReference DESTStrength

structure RankFrame (X : Type u) (R : Type v) [LinearOrder R]
    (qs : List Unary) where
  m : X → X → Prop
  D : Set (Set X)
  rank : X → R
  cap : R
  low : R
  stage : ℕ → R
  universal : X
  num : ℕ → X
  omega : X
  countableD : D.Countable
  ext : Function.Injective (Trace m)
  rank_lt : ∀ a, rank a < cap
  stage_lt : ∀ i, stage i < cap
  low_lt : ∀ i, low < stage i
  descending : ∀ i, stage (i+1) < stage i
  cap_limit : ∀ d, d < cap → ∃ e, d < e ∧ e < cap
  rank_cofinal : ∀ d, d < cap → ∃ a, d ≤ rank a
  universal_rank : rank universal ≤ low
  universal_trace : ∀ x, m x universal
  small_trace : ∀ a, a ≠ universal → ∀ x, m x a → rank x ≤ max (rank a) low
  trace_mem : ∀ a, Trace m a ∈ D
  singleton_mem : ∀ a, ({a} : Set X) ∈ D
  extension_mem : ∀ q ∈ qs, ∀ p : Fin q.1 → X, Extension m q p ∈ D
  bounded_rep : ∀ B ∈ D, ∀ d, d < cap → (∀ x ∈ B, rank x < d) →
    ∃ a, Trace m a = B ∧ rank a ≤ max d low
  reflected_rep : ∀ i, ∀ q ∈ qs, ∀ p : Fin q.1 → X,
    (∀ j, rank (p j) < stage i) → ∀ a, Trace m a = Extension m q p → rank a < stage i
  power_mem : ∀ a, {b | DESTOriginal.Sub m b a} ∈ D
  power_rank : ∀ a, a ≠ universal → ∀ b, DESTOriginal.Sub m b a →
    rank b ≤ max (rank a) low
  naturals : StandardNat m num omega

/-- Explicit boundary: the reflecting, omega-standard rank-frame existence
must be supplied for every finite list.  This declaration does not assert it. -/
def RankFramesExist : Prop := ∀ qs : List Unary,
  ∃ (X R : Type) (_ : Countable X) (ord : LinearOrder R),
    Nonempty (@RankFrame X R ord qs)


end DESTUC
