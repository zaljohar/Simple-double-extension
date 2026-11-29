import DEST.USPairingSpecification
import DEST.USOriginalClosed
import DEST.RankModel
import DEST.Pairing

set_option autoImplicit false
set_option maxHeartbeats 0
universe u

namespace DESTRank
open DEST

/-- Same rank carrier as the existing US + TI construction. -/
theorem rank_original_SU_TI : ∃ r : Carrier → Carrier → Prop,
    DESTOriginal.Original mem₁ r ∧ DESTOriginal.SU1 mem₁ r ∧ DESTOriginal.TI1 mem₁ r := by
  classical
  obtain ⟨r,⟨ext1,ext2,comp,unif⟩,hwf,hw,hn,hfix⟩ := exists_rank_model
  have hO : DESTOriginal.Original mem₁ r := by
    refine ⟨ext1,ext2,?_,?_,?_⟩
    · intro n p hp v
      obtain ⟨a,ha⟩ := comp (DESTSemantic.erase p) (DESTSemantic.params v)
      exact ⟨a,fun y => (ha y).trans (DESTSemantic.unary_translation M r p hp v y).symm⟩
    · intro n p hp v hv a ha hs
      have hr : ∀ y, r y a ↔ (DESTSemantic.erase p).eval M
          (y.val :: (DESTSemantic.params v).map Subtype.val) :=
        fun y => (ha y).trans (DESTSemantic.unary_translation M r p hp v y)
      exact unif (DESTSemantic.erase p) (DESTSemantic.params v)
        (DESTSemantic.params_all _ v hv) a hr (fun hh => hs ((ha a).mp hh))
    · intro z hz n p v hb hs a ha
      have ez : z = numeral 0 := ext1 _ _ (fun y => ⟨fun hy => (hz y hy).elim,
        fun hy => (numeral_zero y hy).elim⟩)
      subst z
      have hm : mem₁ a omegaObj := ha omegaObj omega_inductive
      apply natural_induction (fun y => p.eval mem₁ r (DESTReference.push y v)) hb _ a hm
      intro k hk
      have hN : DESTOriginal.Natural mem₁ (numeral 0) (numeral k) :=
        fun t ht => omega_least_inductive t ht _ ((omega_exact _).mpr ⟨k,rfl⟩)
      exact hs _ hN _ (fun y => numeral_succ y k) hk
  refine ⟨r,hO,?_,?_⟩
  · intro a b ha hb
    have hu := (hfix a).mp ha
    exact (hfix b).mpr ⟨cut_subset_closed hu.1 (subset_reflect b a hb),b.property⟩
  · intro n p v hs a
    exact hwf.induction a hs


theorem rank_model_pairing : DESTPairing.Pairing mem₁ := by
  classical
  intro a b
  let p : DEST.Formula := .imp (.imp (.eq 0 1) .bot) (.eq 0 2)
  have ht (y : DEST.A) : DEST.truth p [y, a.val, b.val] ↔
      y = a.val ∨ y = b.val := by
    change ((¬ ∃ z : DEST.A, some y = some z ∧ some a.val = some z) →
      ∃ z : DEST.A, some y = some z ∧ some b.val = some z) ↔ _
    simp only [Option.some.injEq]
    -- Equality atoms are existentially totalized in the original syntax.
    constructor
    · intro h
      by_cases ha : y = a.val
      · exact Or.inl ha
      · have hn : ¬ ∃ z : DEST.A, y = z ∧ a.val = z := by
          rintro ⟨z, hz, haz⟩
          exact ha (hz.trans haz.symm)
        obtain ⟨z, hz, hbz⟩ := h hn
        exact Or.inr (hz.trans hbz.symm)
    · rintro (ha | hb) h
      · exact (h ⟨y, rfl, ha.symm⟩).elim
      · exact ⟨y, rfl, hb.symm⟩
  have hex : ∃ c : DEST.A, ∀ y : DEST.A, y ∈ c ↔ DEST.truth p (y :: [a.val, b.val]) := by
    refine ⟨insert a.val (insert b.val (∅ : DEST.A)), ?_⟩
    intro y
    rw [ht, ZFSet.mem_insert_iff, ZFSet.mem_insert_iff]
    simp [ZFSet.notMem_empty]
  have hl : DEST.Supported M [a.val, b.val] := by
    exact DEST.supported_cons a.property (DEST.supported_cons b.property (by simp [DEST.Supported]))
  obtain ⟨c, hc, hrep⟩ := DEST.hull_witness (avoid := Cut) (seed := DEST.seed)
    (.rep p) [a.val, b.val] [] hl (by simp [DEST.Supported]) hex
  refine ⟨⟨c, hc⟩, ?_⟩
  intro y
  change y.val ∈ c ↔ y = a ∨ y = b
  change ∀ z : DEST.A, z ∈ c ↔ DEST.truth p (z :: [a.val, b.val]) at hrep
  rw [hrep, ht]
  constructor
  · rintro (h | h)
    · exact Or.inl (Subtype.ext h)
    · exact Or.inr (Subtype.ext h)
  · rintro (h | h)
    · exact Or.inl (congrArg Subtype.val h)
    · exact Or.inr (congrArg Subtype.val h)

end DESTRank

namespace DESTUSPairing
open DESTReference DESTPairing

theorem us_correct {X : Type u} (m r : X → X → Prop) :
    usSentence.eval m r Fin.elim0 ↔ DESTOriginal.SU1 m r := by
  simp only [usSentence, Formula.eval, DESTSemantic.uniformF_correct,
    push_zero, push_succ, DESTOriginal.SU1, DESTOriginal.Sub, DESTOriginal.Uniform]

theorem satisfies_correct {X : Type u} (m r : X → X → Prop) :
    Satisfies m r ↔ DESTOriginal.Original m r ∧ DESTOriginal.SU1 m r ∧ Pairing m := by
  constructor
  · intro h
    refine ⟨(DESTOriginalClosed.satisfies_iff_original m r).mp
      (fun s hs => h s (Or.inl hs)), ?_, ?_⟩
    · exact (us_correct m r).mp (h _ (Or.inr (Or.inl rfl)))
    · exact (pairing_correct m r).mp (h _ (Or.inr (Or.inr rfl)))
  · rintro ⟨h, hu, hp⟩ s (hs | hs | hs)
    · exact (DESTOriginalClosed.satisfies_iff_original m r).mpr h s hs
    · subst s
      exact (us_correct m r).mpr hu
    · subst s
      exact (pairing_correct m r).mpr hp

theorem mixed_cantorian_original {X : Type u} (m r : X → X → Prop)
    (h : DESTOriginal.Original m r) (hp : Pairing m) :
    ∃ v i g, MixedSingletonBijection m r v i g := by
  have he := h.ext1
  have collect (p : Formula 1) (hp : p.firstOnly) :
      ∃ a, ∀ y, r y a ↔ p.eval m r (push y Fin.elim0) :=
    h.comp p hp Fin.elim0
  obtain ⟨v, hv₀⟩ := collect (top : Formula 1) (by
    simp [top, Formula.firstOnly])
  have hv (x : X) : r x v := (hv₀ x).mpr (by simp)
  obtain ⟨i, hi₀⟩ := collect singletonCollectionF singletonCollection_firstOnly
  have hi (y : X) : r y i ↔ ∃ x, Singleton m x y :=
    (hi₀ y).trans (singletonCollection_correct m r y)
  obtain ⟨g, hg₀⟩ := collect singletonGraphF singletonGraph_firstOnly
  have hg (p : X) : r p g ↔ ∃ x y, Singleton m x y ∧ OrderedPair m x y p :=
    (hg₀ p).trans (singletonGraph_correct m r p)
  have hrel (x y : X) : GraphRel m r g x y ↔ Singleton m x y := by
    constructor
    · rintro ⟨p, hpg, hxy⟩
      obtain ⟨x', y', hs, hxy'⟩ := (hg p).mp hpg
      obtain ⟨hx, hy⟩ := orderedPair_injective hxy hxy'
      simpa only [hx, hy] using hs
    · intro hs
      obtain ⟨p, hxy⟩ := orderedPair_exists hp x y
      exact ⟨p, (hg p).mpr ⟨x, y, hs, hxy⟩, hxy⟩
  refine ⟨v, i, g, hv, hi, hg, hrel, ?_, ?_⟩
  · intro x _
    obtain ⟨y, hy⟩ := singleton_exists hp x
    refine ⟨y, ⟨(hi y).mpr ⟨x, hy⟩, (hrel x y).mpr hy⟩, ?_⟩
    intro z hz
    exact singleton_unique he ((hrel x z).mp hz.2) hy
  · intro y hy
    obtain ⟨x, hx⟩ := (hi y).mp hy
    refine ⟨x, ⟨hv x, (hrel x y).mpr hx⟩, ?_⟩
    intro z hz
    exact singleton_injective ((hrel z y).mp hz.2) hx

theorem consistent_of_model {X : Type u} (m r : X → X → Prop)
    (h : Satisfies m r) : Consistent := by
  intro hd
  exact DESTReference.soundness m r Axiom h hd Fin.elim0

end DESTUSPairing
