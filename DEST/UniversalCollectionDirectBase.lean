import DEST.UniversalCollectionShift
import DEST.UniversalCollectionCountableHull
import Mathlib.SetTheory.Cardinal.Order
import Mathlib.Order.WellFounded

/-! Ordinary rank data, before any quotient. The extension sort is the full
powerset of the ordinary rank carrier; only countably many extension-valued
functions will be selected later. No countability or descending-stage property
is imposed on this ordinary structure. -/
set_option autoImplicit false
set_option maxHeartbeats 0
universe u v w
namespace DESTUC.RankConstruction.Direct
open DESTReference DESTStrength Reflection

structure Base (I : Type u) [LinearOrder I] (X : Type v) (R : Type w)
    [LinearOrder R] (qs : List Unary) where
  m : X → X → Prop
  rank : X → R
  cap : R
  low : R
  beta : I → R
  universal : X
  num : ℕ → X
  omega : X
  ext : Function.Injective (Trace m)
  rank_lt : ∀ x, rank x < cap
  stage_lt : ∀ i, beta i < cap
  low_lt : ∀ i, low < beta i
  beta_strict : StrictMono beta
  cap_limit : ∀ d, d < cap → ∃ e, d < e ∧ e < cap
  rank_cofinal : ∀ d, d < cap → ∃ x, d ≤ rank x
  universal_rank : rank universal ≤ low
  universal_trace : ∀ x, m x universal
  small_trace : ∀ a, a ≠ universal → ∀ x, m x a → rank x ≤ max (rank a) low
  bounded_rep : ∀ (B : Set X) d, d < cap → (∀ x ∈ B, rank x < d) →
    ∃ a, Trace m a = B ∧ rank a ≤ max d low
  reflected_rep : ∀ i, ∀ q ∈ qs, ∀ p : Fin q.1 → X,
    (∀ j, rank (p j) < beta i) → ∀ a, Trace m a = Extension m q p → rank a < beta i
  power_rank : ∀ a, a ≠ universal → ∀ b, DESTOriginal.Sub m b a →
    rank b ≤ max (rank a) low
  naturals : StandardNat m num omega

/-- The rank-domain construction uses the shifted relation from V2.
External subsets can be formed by separation in the ambient rank set.
The bounded representative field uses only subsets bounded below the cap. -/
theorem ordinary_base (I : Type) [LinearOrder I]
    (wf : WellFounded ((· < ·) : I → I → Prop)) (qs : List Unary) :
    ∃ cap : O, Nonempty (Base I (RankDomain cap) O qs) := by
  classical
  obtain ⟨cap,β,hc,hβ,hlim,hcap,hst⟩ := Shift.reflecting_shifted_stages wf qs
  let m := restricted Shift.relation (ZFSet.vonNeumann cap : Set A)
  let v : RankDomain cap := ⟨Shift.marker 0,Shift.marker_in_stage hc 0⟩
  refine ⟨cap,⟨{
    m := m
    rank := fun a => a.val.rank
    cap := cap
    low := Shift.low
    beta := β
    universal := v
    num := Shift.numeral hc
    omega := Shift.omegaObj hc
    ext := Shift.trace_injective hc
    rank_lt := fun a => ZFSet.mem_vonNeumann.mp a.property
    stage_lt := fun i => (hst i).2.1
    low_lt := fun i => (hst i).1
    beta_strict := hβ
    cap_limit := hlim
    rank_cofinal := ?_
    universal_rank := (Shift.marker_low 0).le
    universal_trace := fun x => Or.inl rfl
    small_trace := ?_
    bounded_rep := ?_
    reflected_rep := ?_
    power_rank := ?_
    naturals := Shift.standard_nat hc }⟩⟩
  · intro d hd
    exact ⟨⟨ZFSet.vonNeumann d,ZFSet.mem_vonNeumann.mpr (by simpa only [ZFSet.rank_vonNeumann] using hd)⟩,
      by simp only [ZFSet.rank_vonNeumann,le_refl]⟩
  · intro a ha x hx
    exact Shift.small_trace x.property (fun e => ha (Subtype.ext e)) hx
  · intro B d hd hB
    let E := ZFSet.sep (fun x => ∃ a : RankDomain cap, a ∈ B ∧ a.val = x) (ZFSet.vonNeumann cap)
    have hE (x : A) (hx : x ∈ E) : x.rank < d := by
      obtain ⟨_,a,ha,rfl⟩ := ZFSet.mem_sep.mp hx
      exact hB a ha
    obtain ⟨a,ha,he,hr⟩ := Shift.bounded_rep hc hd E hE
    refine ⟨⟨a,ha⟩,?_,hr⟩
    ext x
    change Shift.relation x.val a ↔ x ∈ B
    rw [Shift.relation_iff_G cap _ _ x.property,he]
    constructor
    · intro hx
      obtain ⟨_,b,hb,hbx⟩ := ZFSet.mem_sep.mp hx
      have e : b = x := Subtype.ext hbx
      exact e ▸ hb
    · intro hx
      exact ZFSet.mem_sep.mpr ⟨x.property,x,hx,rfl⟩
  · intro i q hq p hp a ha
    exact representative_in_smaller_rank Shift.relation qs (β i) cap
      (hst i).2.1.le (hst i).2.2 hcap (Shift.trace_injective hc) q hq p hp a ha
  · intro a ha b hb
    exact Shift.power_rank hc a b (fun e => ha (Subtype.ext e)) hb

/-- Cantor's diagonal argument supplies a small uncountable index type. -/
theorem index_uncountable : ¬ (Set.univ : Set (Set ℕ)).Countable := by
  classical
  intro h
  letI : Countable ↥(Set.univ : Set (Set ℕ)) := h
  letI : Countable (Set ℕ) := Function.Injective.countable (f :=
    (fun x : Set ℕ => (⟨x,Set.mem_univ x⟩ : ↥(Set.univ : Set (Set ℕ)))))
    (fun _ _ e => congrArg Subtype.val e)
  obtain ⟨f,hf⟩ := exists_surjective_nat (Set ℕ)
  let S : Set ℕ := {n | n ∉ f n}
  obtain ⟨n,hn⟩ := hf S
  have hdiag : n ∈ f n ↔ n ∉ f n := by
    calc
      n ∈ f n ↔ n ∈ S := by rw [hn]
      _ ↔ n ∉ f n := Iff.rfl
  by_cases hmem : n ∈ f n
  · exact (hdiag.mp hmem) hmem
  · exact hmem (hdiag.mpr hmem)

/-- An uncountable support has an uncountable fiber for any natural-valued
map. No assumption about the cofinality of an external countable order is used. -/
theorem fiber_uncountable {I : Type u} (S : Set I) (hS : ¬ S.Countable) (f : I → ℕ) :
    ∃ T : Set I, ¬ T.Countable ∧ T ⊆ S ∧ ∃ n, ∀ i ∈ T, f i = n := by
  classical
  by_contra h
  have hc (n : ℕ) : {i ∈ S | f i = n}.Countable := by
    by_contra hn
    exact h ⟨{i ∈ S | f i = n},hn,fun _ hi => hi.1,n,fun _ hi => hi.2⟩
  apply hS
  apply (Set.countable_iUnion hc).mono
  intro i hi
  exact Set.mem_iUnion.mpr ⟨f i,hi,rfl⟩

/-- Thinning works on any well-ordered uncountable support. Map every
nonmaximal member to its next member of the support, and give that successor
the OLD value at its predecessor. This dispenses with ordinal enumeration
of internal subsets and the regularity-interface obligation from V2. -/
theorem thin_uncountable {I : Type u} [LinearOrder I]
    (wf : WellFounded ((· < ·) : I → I → Prop)) (S : Set I) (hS : ¬ S.Countable)
    (f : I → I) (hf : StrictMonoOn f S) :
    ∃ (T : Set I) (g : I → I), ¬ T.Countable ∧ T ⊆ S ∧ StrictMonoOn g T ∧
      ∀ i ∈ T, g i < f i := by
  classical
  let P : Set I := {x ∈ S | ∃ y ∈ S, x < y}
  have hP : ¬ P.Countable := by
    intro hp
    have hs : (S \ P).Subsingleton := by
      intro x hx y hy
      rcases lt_trichotomy x y with h | h | h
      · exact (hx.2 ⟨hx.1,y,hy.1,h⟩).elim
      · exact h
      · exact (hy.2 ⟨hy.1,x,hx.1,h⟩).elim
    exact hS ((hp.union hs.countable).mono (by
      intro x hx
      by_cases h : x ∈ P
      · exact Or.inl h
      · exact Or.inr ⟨hx,h⟩))
  let next (x : ↥P) : I := wf.min {y ∈ S | x.val < y} x.property.2
  have hn (x : ↥P) : next x ∈ S ∧ x.val < next x :=
    wf.min_mem {y ∈ S | x.val < y} x.property.2
  have hnle (x : ↥P) (y : I) (hy : y ∈ S) (hxy : x.val < y) : next x ≤ y :=
    wf.min_le (s := {z ∈ S | x.val < z}) ⟨hy,hxy⟩
  have hmono (x y : ↥P) (hxy : x.val < y.val) : next x < next y :=
    lt_of_le_of_lt (hnle x y.val y.property.1 hxy) (hn y).2
  have hinj : Function.Injective next := by
    intro x y he
    apply Subtype.ext
    rcases lt_trichotomy x.val y.val with h | h | h
    · exact (ne_of_lt (hmono x y h) he).elim
    · exact h
    · exact (ne_of_lt (hmono y x h) he.symm).elim
  let T := Set.range next
  have hT : ¬ T.Countable := by
    intro ht
    letI : Countable ↥T := ht
    apply hP
    exact Function.Injective.countable (f := fun x : ↥P => (⟨next x,⟨x,rfl⟩⟩ : ↥T))
      (fun x y e => hinj (congrArg Subtype.val e))
  let g (i : I) : I := if h : i ∈ T then f (Classical.choose h).val else f i
  have hg (x : ↥P) : g (next x) = f x.val := by
    have hx : next x ∈ T := ⟨x,rfl⟩
    have he : Classical.choose hx = x := hinj (Classical.choose_spec hx)
    simp only [g,dif_pos hx,he]
  refine ⟨T,g,hT,?_,?_,?_⟩
  · rintro _ ⟨x,rfl⟩
    exact (hn x).1
  · rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩ hxy
    rw [hg,hg]
    have h : x.val < y.val := by
      rcases lt_trichotomy x.val y.val with h | h | h
      · exact h
      · have e : x = y := Subtype.ext h
        subst y
        exact (lt_irrefl _ hxy).elim
      · exact (lt_asymm (hmono y x h) hxy).elim
    exact hf x.property.1 y.property.1 h
  · rintro _ ⟨x,rfl⟩
    rw [hg]
    exact hf x.property.1 (hn x).1 (hn x).2

end DESTUC.RankConstruction.Direct
