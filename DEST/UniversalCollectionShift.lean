import DEST.UniversalCollectionReflection

/-! The fixed shifted membership relation of the mathematical proof.
The markers are exactly omega+n+1, expressed by recursion from the existing
von Neumann omegaSet. All lemmas concern actual well-founded rank stages
before the restricted ultrapower is formed. -/
set_option autoImplicit false
set_option maxHeartbeats 0
namespace DESTUC
namespace RankConstruction
namespace Shift
open Reflection DESTStrength

noncomputable def marker : ℕ → A
  | 0 => insert DEST.omegaSet DEST.omegaSet
  | n+1 => insert (marker n) (marker n)

theorem marker_mem_of_lt {n k : ℕ} (h : n < k) : marker n ∈ marker k := by
  induction k with
  | zero => omega
  | succ k ih =>
    change marker n ∈ insert (marker k) (marker k)
    rw [ZFSet.mem_insert_iff]
    by_cases he : n = k
    · exact Or.inl (congrArg marker he)
    · exact Or.inr (ih (by omega))

theorem marker_injective : Function.Injective marker := by
  intro n k h
  rcases lt_trichotomy n k with hlt | he | hgt
  · have hm := marker_mem_of_lt hlt
    rw [h] at hm
    exact (lt_irrefl _ (ZFSet.rank_lt_of_mem hm)).elim
  · exact he
  · have hm := marker_mem_of_lt hgt
    rw [h] at hm
    exact (lt_irrefl _ (ZFSet.rank_lt_of_mem hm)).elim

theorem omega_mem_marker (n : ℕ) : DEST.omegaSet ∈ marker n := by
  induction n with
  | zero =>
    change DEST.omegaSet ∈ insert DEST.omegaSet DEST.omegaSet
    exact ZFSet.mem_insert_iff.mpr (Or.inl rfl)
  | succ n ih => exact ZFSet.mem_insert_iff.mpr (Or.inr ih)

theorem marker_ne_omega (n : ℕ) : marker n ≠ DEST.omegaSet := by
  intro he
  have hm := omega_mem_marker n
  rw [he] at hm
  exact lt_irrefl _ (ZFSet.rank_lt_of_mem hm)

theorem marker_ne_numeral (n k : ℕ) : marker n ≠ DEST.vn k := by
  intro he
  have hm := omega_mem_marker n
  rw [he] at hm
  have hn : DEST.vn k ∈ DEST.omegaSet := ZFSet.mem_range_self (f := DEST.vn) k
  exact lt_irrefl _ ((ZFSet.rank_lt_of_mem hm).trans (ZFSet.rank_lt_of_mem hn))

/-- All shifted markers, all numerals, and omega lie strictly below low. -/
noncomputable def low : O := max (ZFSet.rank (ZFSet.range marker)) (Order.succ DEST.omegaSet.rank)

theorem marker_low (n : ℕ) : (marker n).rank < low :=
  lt_of_lt_of_le (ZFSet.rank_lt_of_mem (ZFSet.mem_range_self (f := marker) n)) (le_max_left _ _)

theorem omega_low : DEST.omegaSet.rank < low := lt_of_lt_of_le (Order.lt_succ _) (le_max_right _ _)

theorem numeral_low (n : ℕ) : (DEST.vn n).rank < low :=
  (ZFSet.rank_lt_of_mem (ZFSet.mem_range_self (f := DEST.vn) n)).trans omega_low

noncomputable def pred (a : A) : A := by
  classical
  exact if h : ∃ n, a = marker (n+1) then marker (Classical.choose h) else a

theorem pred_marker (n : ℕ) : pred (marker (n+1)) = marker n := by
  classical
  have h : ∃ k, marker (n+1) = marker (k+1) := ⟨n,rfl⟩
  have he : n+1 = Classical.choose h+1 := marker_injective (Classical.choose_spec h)
  have hn : Classical.choose h = n := by omega
  rw [pred,dif_pos h,hn]

theorem pred_other (a : A) (h : ∀ n, a ≠ marker (n+1)) : pred a = a := by
  classical
  have hnot : ¬ ∃ n, a = marker (n+1) := fun ⟨n,he⟩ => h n he
  rw [pred,dif_neg hnot]

/-- One relation on ambient ZFSet, fixed independently of the rank cap. -/
def relation (x a : A) : Prop := a = marker 0 ∨ x ∈ pred a

noncomputable def G (cap : O) (a : A) : A := by
  classical
  exact if a = marker 0 then ZFSet.vonNeumann cap else pred a

theorem G_universal (cap : O) : G cap (marker 0) = ZFSet.vonNeumann cap := by
  classical
  simp [G]

theorem G_marker (cap : O) (n : ℕ) : G cap (marker (n+1)) = marker n := by
  classical
  have h : marker (n+1) ≠ marker 0 := fun he => by have := marker_injective he; omega
  rw [G,if_neg h,pred_marker]

theorem G_other (cap : O) (a : A) (ha : ∀ n, a ≠ marker n) : G cap a = a := by
  classical
  rw [G,if_neg (ha 0),pred_other a (fun n => ha (n+1))]

theorem marker_in_stage {cap : O} (hc : low < cap) (n : ℕ) : marker n ∈ ZFSet.vonNeumann cap :=
  ZFSet.mem_vonNeumann.mpr ((marker_low n).trans hc)

theorem stage_ne_marker {cap : O} (hc : low < cap) (n : ℕ) : ZFSet.vonNeumann cap ≠ marker n := by
  intro he
  have hr := congrArg ZFSet.rank he
  rw [ZFSet.rank_vonNeumann] at hr
  exact lt_irrefl _ ((marker_low n).trans (hc.trans_le hr.le))

theorem relation_iff_G (cap : O) (x a : A) (hx : x ∈ ZFSet.vonNeumann cap) :
    relation x a ↔ x ∈ G cap a := by
  classical
  by_cases h : a = marker 0
  · simp [relation,G,h,hx]
  · simp [relation,G,h]

theorem G_nonuniv_rank {cap : O} {a : A} (ha : a ≠ marker 0) :
    (G cap a).rank ≤ max a.rank low := by
  classical
  by_cases h : ∃ n, a = marker (n+1)
  · obtain ⟨n,rfl⟩ := h
    rw [G_marker]
    exact (marker_low n).le.trans (le_max_right _ _)
  · rw [G_other cap a (by
      intro n hn
      cases n with
      | zero => exact ha hn
      | succ n => exact h ⟨n,hn⟩)]
    exact le_max_left _ _

theorem G_nonuniv_stage {cap : O} (hc : low < cap) {a : A}
    (ha : a ∈ ZFSet.vonNeumann cap) (hv : a ≠ marker 0) : G cap a ∈ ZFSet.vonNeumann cap :=
  ZFSet.mem_vonNeumann.mpr (lt_of_le_of_lt (G_nonuniv_rank hv)
    (max_lt_iff.mpr ⟨ZFSet.mem_vonNeumann.mp ha,hc⟩))

/-- Explicit inverse on the extension reservoir H union {H}. -/
noncomputable def inverse (cap : O) (a : A) : A := by
  classical
  exact if a = ZFSet.vonNeumann cap then marker 0 else
    if h : ∃ n, a = marker n then marker (Classical.choose h+1) else a

theorem inverse_universal (cap : O) : inverse cap (ZFSet.vonNeumann cap) = marker 0 := by
  classical
  simp [inverse]

theorem inverse_marker {cap : O} (hc : low < cap) (n : ℕ) : inverse cap (marker n) = marker (n+1) := by
  classical
  have h : ∃ k, marker n = marker k := ⟨n,rfl⟩
  have he := marker_injective (Classical.choose_spec h)
  rw [inverse,if_neg (Ne.symm (stage_ne_marker hc n)),dif_pos h,← he]

theorem inverse_other (cap : O) (a : A) (ha : a ≠ ZFSet.vonNeumann cap)
    (hm : ∀ n, a ≠ marker n) : inverse cap a = a := by
  classical
  rw [inverse,if_neg ha,dif_neg (fun ⟨n,he⟩ => hm n he)]

theorem G_left_inverse {cap : O} (hc : low < cap) (a : A) (ha : a ∈ ZFSet.vonNeumann cap) :
    inverse cap (G cap a) = a := by
  classical
  by_cases hm : ∃ n, a = marker n
  · obtain ⟨n,rfl⟩ := hm
    cases n with
    | zero => rw [G_universal,inverse_universal]
    | succ n => rw [G_marker,inverse_marker hc]
  · have hother : ∀ n, a ≠ marker n := fun n he => hm ⟨n,he⟩
    have hne : a ≠ ZFSet.vonNeumann cap := by
      intro he
      have hlt := ZFSet.mem_vonNeumann.mp ha
      rw [he,ZFSet.rank_vonNeumann] at hlt
      exact lt_irrefl _ hlt
    rw [G_other cap a hother,inverse_other cap a hne hother]

theorem G_injective_on {cap : O} (hc : low < cap) :
    Set.InjOn (G cap) (ZFSet.vonNeumann cap : Set A) := by
  intro a ha b hb he
  have h := congrArg (inverse cap) he
  rw [G_left_inverse hc a ha,G_left_inverse hc b hb] at h
  exact h

/-- Every bounded ambient extension has a representative with the exact
rank estimate needed by the abstract RankFrame.bounded_rep field. -/
theorem bounded_rep {cap d : O} (hc : low < cap) (hd : d < cap) (E : A)
    (hE : ∀ x ∈ E, x.rank < d) : ∃ a : A, a ∈ ZFSet.vonNeumann cap ∧ G cap a = E ∧
      a.rank ≤ max d low := by
  classical
  have hr : E.rank ≤ d := ZFSet.rank_le_iff.mpr (fun _ hx => hE _ hx)
  by_cases hm : ∃ n, E = marker n
  · obtain ⟨n,rfl⟩ := hm
    exact ⟨marker (n+1),marker_in_stage hc _,G_marker cap n,
      (marker_low _).le.trans (le_max_right _ _)⟩
  · exact ⟨E,ZFSet.mem_vonNeumann.mpr (hr.trans_lt hd),
      G_other cap E (fun n he => hm ⟨n,he⟩),hr.trans (le_max_left _ _)⟩

theorem small_trace {cap : O} {a x : A} (hx : x ∈ ZFSet.vonNeumann cap)
    (ha : a ≠ marker 0) (hm : relation x a) : x.rank ≤ max a.rank low := by
  have h := (relation_iff_G cap x a hx).mp hm
  exact (ZFSet.rank_lt_of_mem h).le.trans (G_nonuniv_rank ha)

theorem G_subset_stage {cap : O} (hc : low < cap) (a : A) (ha : a ∈ ZFSet.vonNeumann cap) :
    G cap a ⊆ ZFSet.vonNeumann cap := by
  by_cases hv : a = marker 0
  · rw [hv,G_universal] <;> exact fun _ h => h
  · intro x hx
    exact ZFSet.mem_vonNeumann.mpr ((ZFSet.rank_lt_of_mem hx).trans
      (ZFSet.mem_vonNeumann.mp (G_nonuniv_stage hc ha hv)))

/-- First extensionality on the actual ordinary rank domain. -/
theorem trace_injective {cap : O} (hc : low < cap) :
    Function.Injective (Trace (restricted relation (ZFSet.vonNeumann cap : Set A))) := by
  intro a b he
  apply Subtype.ext
  apply G_injective_on hc a.property b.property
  ext x
  constructor
  · intro hx
    have hX := G_subset_stage hc a.val a.property hx
    let y : RankDomain cap := ⟨x,hX⟩
    have hy : y ∈ Trace (restricted relation _) a := (relation_iff_G cap x a.val hX).mpr hx
    rw [he] at hy
    exact (relation_iff_G cap x b.val hX).mp hy
  · intro hx
    have hX := G_subset_stage hc b.val b.property hx
    let y : RankDomain cap := ⟨x,hX⟩
    have hy : y ∈ Trace (restricted relation _) b := (relation_iff_G cap x b.val hX).mpr hx
    rw [← he] at hy
    exact (relation_iff_G cap x a.val hX).mp hy

/-- Subset rank control. The marker cases already have low rank; all
other cases use ordinary subset rank monotonicity. -/
theorem power_rank {cap : O} (hc : low < cap) (a b : RankDomain cap)
    (hv : a.val ≠ marker 0) (hs : DESTOriginal.Sub (restricted relation _) b a) :
    b.val.rank ≤ max a.val.rank low := by
  have hsub : G cap b.val ⊆ G cap a.val := by
    intro x hx
    have hX := G_subset_stage hc b.val b.property hx
    let y : RankDomain cap := ⟨x,hX⟩
    exact (relation_iff_G cap x a.val hX).mp (hs y ((relation_iff_G cap x b.val hX).mpr hx))
  by_cases hm : ∃ n, b.val = marker n
  · obtain ⟨n,he⟩ := hm
    rw [he]
    exact (marker_low n).le.trans (le_max_right _ _)
  · have he : G cap b.val = b.val := G_other cap _ (fun n he => hm ⟨n,he⟩)
    have hle := ZFSet.rank_mono hsub
    rw [he] at hle
    exact hle.trans (G_nonuniv_rank hv)

/-- Numerals and omega are unaffected by the shift. -/
noncomputable def numeral {cap : O} (hc : low < cap) (n : ℕ) : RankDomain cap :=
  ⟨DEST.vn n,ZFSet.mem_vonNeumann.mpr ((numeral_low n).trans hc)⟩
noncomputable def omegaObj {cap : O} (hc : low < cap) : RankDomain cap :=
  ⟨DEST.omegaSet,ZFSet.mem_vonNeumann.mpr (omega_low.trans hc)⟩

theorem G_numeral (cap : O) (n : ℕ) : G cap (DEST.vn n) = DEST.vn n :=
  G_other _ _ (fun k => Ne.symm (marker_ne_numeral k n))
theorem G_omega (cap : O) : G cap DEST.omegaSet = DEST.omegaSet :=
  G_other _ _ (fun k => Ne.symm (marker_ne_omega k))

theorem standard_nat {cap : O} (hc : low < cap) :
    StandardNat (restricted relation (ZFSet.vonNeumann cap : Set A)) (numeral hc) (omegaObj hc) := by
  constructor
  · intro x h
    have hm := (relation_iff_G cap x.val (DEST.vn 0) x.property).mp h
    rw [G_numeral] at hm
    exact ZFSet.notMem_empty x.val hm
  · intro n x
    change relation x.val (DEST.vn (n+1)) ↔ x = numeral hc n ∨ relation x.val (DEST.vn n)
    rw [relation_iff_G cap x.val (DEST.vn (n+1)) x.property,
      relation_iff_G cap x.val (DEST.vn n) x.property,G_numeral cap (n+1),G_numeral cap n]
    change x.val ∈ insert (DEST.vn n) (DEST.vn n) ↔ _
    rw [ZFSet.mem_insert_iff]
    exact or_congr ⟨fun h => Subtype.ext h,fun h => congrArg Subtype.val h⟩ Iff.rfl
  · intro x
    change relation x.val DEST.omegaSet ↔ ∃ n, numeral hc n = x
    rw [relation_iff_G cap _ _ x.property,G_omega]
    constructor
    · intro h
      obtain ⟨n,hn⟩ := ZFSet.mem_range.mp h
      exact ⟨n,Subtype.ext hn⟩
    · rintro ⟨n,hn⟩
      exact ZFSet.mem_range.mpr ⟨n,congrArg Subtype.val hn⟩

/-- Assemble the ordinary reflecting stages for the shifted relation.
This is an actual existence statement in ambient ZFSet. It does not yet
construct the countable restricted ultrapower of these stages. -/
theorem reflecting_shifted_stages {I : Type} [LinearOrder I]
    (wf : WellFounded ((· < ·) : I → I → Prop)) (qs : List Unary) :
    ∃ (cap : O) (β : I → O), low < cap ∧ StrictMono β ∧
      (∀ d < cap, ∃ e, d < e ∧ e < cap) ∧
      WitnessClosed relation (representativeQueries qs) (ZFSet.vonNeumann cap : Set A) ∧
      (∀ i, low < β i ∧ β i < cap ∧
        WitnessClosed relation (representativeQueries qs) (ZFSet.vonNeumann (β i) : Set A)) := by
  let Q := representativeQueries qs
  let cap := reflectingCap relation Q wf low
  let β := reflectingSequence relation Q wf low
  let start := max low (ZFSet.rank (ZFSet.range (fun i : I => ZFSet.vonNeumann (β i))))
  have hcap : cap = reflectingRank relation Q start := rfl
  refine ⟨cap,β,?_,reflectingSequence_strict relation Q wf low,?_,?_,?_⟩
  · rw [hcap]
    exact lt_of_le_of_lt (le_max_left _ _) (reflectingRank_gt relation Q _)
  · rw [hcap]
    exact reflectingRank_limit relation Q start
  · rw [hcap]
    exact reflecting_rank_closed relation Q start
  · intro i
    refine ⟨?_,reflectingSequence_lt_cap relation Q wf low i,
      reflectingSequence_closed relation Q wf low i⟩
    change low < reflectingSequence relation Q wf low i
    rw [reflectingSequence_eq relation Q wf low i]
    exact lt_of_le_of_lt (le_max_left _ _) (reflectingRank_gt relation Q _)

end Shift
end RankConstruction
end DESTUC
