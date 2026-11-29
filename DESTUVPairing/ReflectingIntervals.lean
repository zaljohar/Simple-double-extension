import DESTUVPairing.TaggedReflection
import DESTUVPairing.RankSelection

set_option autoImplicit false

namespace DESTUVPairing.TaggedHierarchy

open RankIntervals
open scoped Ordinal

noncomputable def height : Ordinal.{0} :=
  Ordinal.enumOrd reflectingOrdinals ω₁

theorem height_reflects : height ∈ reflectingOrdinals :=
  Ordinal.enumOrd_mem reflectingOrdinals_unbounded _

abbrev Coordinate := (ω₁ : Ordinal.{0}).ToType
abbrev Rank := height.ToType

noncomputable def rankIndex (o : Set.Iio (ω₁ : Ordinal.{0})) : Rank :=
  Ordinal.ToType.mk ⟨Ordinal.enumOrd reflectingOrdinals o.val,
    Ordinal.enumOrd_strictMono reflectingOrdinals_unbounded o.property⟩

theorem rankIndex_strict : StrictMono rankIndex := by
  intro a b hab
  apply Ordinal.ToType.mk.strictMono
  exact Ordinal.enumOrd_strictMono reflectingOrdinals_unbounded hab

theorem rankIndex_reflects (o : Set.Iio (ω₁ : Ordinal.{0})) :
    (rankIndex o).toOrd.val ∈ reflectingOrdinals := by
  change (Ordinal.ToType.mk.symm (rankIndex o)).val ∈ reflectingOrdinals
  simp only [rankIndex, OrderIso.symm_apply_apply]
  exact Ordinal.enumOrd_mem reflectingOrdinals_unbounded _

noncomputable def candidate (i : Coordinate) : Set Rank :=
  Set.range (fun j : i.toOrd.val.ToType => rankIndex ⟨j.toOrd.val, (show j.toOrd.val < i.toOrd.val from j.toOrd.property).trans (show i.toOrd.val < ω₁ from i.toOrd.property)⟩)

theorem candidate_reflects {i : Coordinate} {r : Rank} (h : r ∈ candidate i) :
    r.toOrd.val ∈ reflectingOrdinals := by
  unfold candidate at h
  obtain ⟨j, rfl⟩ := h
  exact rankIndex_reflects _

theorem candidate_length (i : Coordinate) : length (candidate i) = i.toOrd.val := by
  let f (j : i.toOrd.val.ToType) : candidate i :=
    ⟨rankIndex ⟨j.toOrd.val, (show j.toOrd.val < i.toOrd.val from j.toOrd.property).trans (show i.toOrd.val < ω₁ from i.toOrd.property)⟩, Set.mem_range_self j⟩
  have hMono : StrictMono f := fun _ _ h => rankIndex_strict (Ordinal.ToType.mk.symm.strictMono h)
  have hSurj : Function.Surjective f := by
    intro x
    have hx := x.property
    unfold candidate at hx
    obtain ⟨j, hj⟩ := hx
    exact ⟨j, Subtype.ext hj⟩
  let e : i.toOrd.val.ToType ≃o candidate i := OrderIso.ofSurjective (OrderEmbedding.ofStrictMono f hMono) hSurj
  have h := Ordinal.type_eq.mpr ⟨e.toRelIsoLT⟩
  simpa only [Ordinal.type_toType] using h.symm

theorem candidate_wide : UnboundedLengths candidate := by
  intro a ha
  have hlim : Order.IsSuccPrelimit (ω₁ : Ordinal.{0}) := by
    rw [← Cardinal.ord_aleph]
    exact (Cardinal.isSuccLimit_ord Cardinal.aleph0_lt_aleph_one.le).isSuccPrelimit
  obtain ⟨b, hab, hb⟩ := hlim.lt_iff_nonempty_Ioo.mp ha
  let i : Coordinate := Ordinal.ToType.mk ⟨b, hb⟩
  refine ⟨i, ?_⟩
  rw [candidate_length]
  change a < (Ordinal.ToType.mk.symm (Ordinal.ToType.mk ⟨b, hb⟩)).val
  simpa only [OrderIso.symm_apply_apply] using hab

theorem candidate_small (i : Coordinate) : length (candidate i) < ω₁ := by
  rw [candidate_length]
  exact i.toOrd.property

end DESTUVPairing.TaggedHierarchy
