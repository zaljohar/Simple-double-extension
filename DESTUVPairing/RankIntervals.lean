import Mathlib.SetTheory.Cardinal.Regular

set_option autoImplicit false
set_option maxHeartbeats 0

namespace DESTUVPairing.RankIntervals

open Order
open scoped Ordinal Cardinal

universe u v

variable {I : Type v} {R : Type u} [LinearOrder R] [WellFoundedLT R]

abbrev length (s : Set R) : Ordinal.{u} := typeLT s

def UnboundedLengths (J : I → Set R) : Prop :=
  ∀ a : Ordinal.{u}, a < ω₁ → ∃ i, a < length (J i)

theorem length_mono {s t : Set R} (h : s ⊆ t) : length s ≤ length t := by
  let f (x : s) : t := ⟨x.val, h x.property⟩
  have hMono : StrictMono f := fun _ _ hxy => hxy
  exact (⟨⟨f, hMono.injective⟩, hMono.lt_iff_lt⟩ :
    ((· < ·) : s → s → Prop) ↪r ((· < ·) : t → t → Prop)).ordinal_type_le

theorem length_lt_omega_one {s : Set R} (h : s.Countable) : length s < ω₁ := by
  rw [← Cardinal.ord_aleph, Cardinal.lt_ord, Ordinal.card_type, Cardinal.lt_aleph_one_iff]
  exact Cardinal.mk_le_aleph0_iff.mpr h.to_subtype

theorem length_split_le (s : Set R) (x : R) :
    length s ≤ length {a | a ∈ s ∧ a ≤ x} + length {a | a ∈ s ∧ x < a} := by
  classical
  let f (a : s) : {a | a ∈ s ∧ a ≤ x} ⊕ₗ {a | a ∈ s ∧ x < a} :=
    if ha : a.val ≤ x then toLex (Sum.inl ⟨a.val, a.property, ha⟩)
    else toLex (Sum.inr ⟨a.val, a.property, lt_of_not_ge ha⟩)
  have mono : StrictMono f := by
    intro a b h
    by_cases ha : a.val ≤ x <;> by_cases hb : b.val ≤ x
    · simpa [f, ha, hb] using h
    · simp [f, ha, hb]
    · exact (ha ((show a.val < b.val from h).le.trans hb)).elim
    · simpa [f, ha, hb] using h
  let orderMap : ((· < ·) : s → s → Prop) ↪r
      ((· < ·) : ({a | a ∈ s ∧ a ≤ x} ⊕ₗ {a | a ∈ s ∧ x < a}) →
        ({a | a ∈ s ∧ a ≤ x} ⊕ₗ {a | a ∈ s ∧ x < a}) → Prop) :=
    ⟨⟨f, mono.injective⟩, mono.lt_iff_lt⟩
  simpa only [Ordinal.type_lt_sum_lex] using orderMap.ordinal_type_le

private theorem add_lt_omega_one {a b : Ordinal.{u}} (ha : a < ω₁) (hb : b < ω₁) :
    a + b < ω₁ := by
  rw [← Cardinal.ord_aleph] at *
  exact Ordinal.isPrincipal_add_ord (Cardinal.aleph0_lt_aleph_one.le) ha hb

theorem rank_split {J : I → Set R} (wide : UnboundedLengths J) (f : I → R) :
    UnboundedLengths (fun i => {a | a ∈ J i ∧ f i < a}) ∨
      UnboundedLengths (fun i => {a | a ∈ J i ∧ a ≤ f i}) := by
  by_contra h
  unfold UnboundedLengths at h
  push Not at h
  obtain ⟨⟨a, ha, hUpper⟩, b, hb, hLower⟩ := h
  obtain ⟨i, hi⟩ := wide (b + a) (add_lt_omega_one hb ha)
  exact hi.not_ge ((length_split_le (J i) (f i)).trans (add_le_add (hLower i) (hUpper i)))

theorem restrict_fiber {J : I → Set R} (wide : UnboundedLengths J)
    {A : Type*} [Countable A] (f : I → A) :
    ∃ a, UnboundedLengths (fun i => {z | z ∈ J i ∧ f i = a}) := by
  classical
  by_contra h
  have bounds (a : A) : ∃ o : Ordinal.{u}, o < ω₁ ∧
      ∀ i, length {z | z ∈ J i ∧ f i = a} ≤ o := by
    have hn : ¬ UnboundedLengths (fun i => {z | z ∈ J i ∧ f i = a}) := fun hh => h ⟨a, hh⟩
    unfold UnboundedLengths at hn
    push Not at hn
    exact hn
  choose g hg hg' using bounds
  obtain ⟨i, hi⟩ := wide (⨆ a, g a) (Ordinal.iSup_lt_omega_one hg)
  have he : {z | z ∈ J i ∧ f i = f i} = J i := by simp
  exact hi.not_ge ((he ▸ hg' (f i) i).trans (Ordinal.le_iSup g (f i)))

private theorem countable_predecessors (i : Set.Iio (ω₁ : Ordinal.{u})) :
    Countable {j : Set.Iio (ω₁ : Ordinal.{u}) // j < i} := by
  let : Countable (Set.Iio i.val) := (Cardinal.countable_Iio_of_lt_omega_one i.property).to_subtype
  exact Function.Injective.countable (f := fun j : {j // j < i} =>
    (⟨j.val.val, j.property⟩ : Set.Iio i.val))
    (fun _ _ e => Subtype.ext (Subtype.ext (congrArg (fun x : Set.Iio i.val => x.val) e)))

private theorem candidate_indices {J : I → Set R} (wide : UnboundedLengths J)
    (small : ∀ i, length (J i) < ω₁) :
    ∃ f : Set.Iio (ω₁ : Ordinal.{u}) → I,
      Function.Injective f ∧ ∀ d, 1 + d.val + 1 < length (J (f d)) := by
  classical
  let step (d : Set.Iio (ω₁ : Ordinal.{u})) (f : ∀ e < d, I) : Ordinal.{u} :=
    max (1 + d.val + 1) (⨆ e : {e // e < d}, length (J (f e.val e.property)))
  have hStep (d : Set.Iio (ω₁ : Ordinal.{u})) (f : ∀ e < d, I) : step d f < ω₁ := by
    let : Countable {e // e < d} := countable_predecessors d
    have h1 : (1 : Ordinal.{u}) < ω₁ := Ordinal.one_lt_omega0.trans Ordinal.omega0_lt_omega_one
    exact max_lt (add_lt_omega_one (add_lt_omega_one h1 d.property) h1)
      (Ordinal.iSup_lt_omega_one fun e => small (f e.val e.property))
  let pick (d : Set.Iio (ω₁ : Ordinal.{u})) (f : ∀ e < d, I) : I :=
    Classical.choose (wide (step d f) (hStep d f))
  let f := (wellFounded_lt : WellFounded
    ((· < ·) : Set.Iio (ω₁ : Ordinal.{u}) → Set.Iio (ω₁ : Ordinal.{u}) → Prop)).fix pick
  have chosen (d : Set.Iio (ω₁ : Ordinal.{u})) :
      step d (fun e _ => f e) < length (J (f d)) := by
    have h := Classical.choose_spec (wide (step d (fun e _ => f e)) (hStep d (fun e _ => f e)))
    have hf : f d = pick d (fun e _ => f e) := WellFounded.fix_eq _ _ d
    simpa only [hf] using h
  refine ⟨f, ?_, fun d => (le_max_left _ _).trans_lt (chosen d)⟩
  have strict : StrictMono (fun d => length (J (f d))) := by
    intro a b h
    exact (Ordinal.le_iSup _ (⟨a, h⟩ : {e // e < b})).trans_lt
      ((le_max_right _ _).trans_lt (chosen b))
  exact fun _ _ e => strict.injective (congrArg (fun i => length (J i)) e)

private theorem interval_inside {s : Set R} (d : Ordinal.{u})
    (h : 1 + d + 1 < length s) :
    ∃ l u t : s, u < t ∧ d ≤ length {x | x ∈ s ∧ l.val < x ∧ x < u.val} := by
  have hu : 1 + d < length s := (lt_add_one _).trans h
  have one_le (a : Ordinal.{u}) : (1 : Ordinal.{u}) ≤ 1 + a := by
    simpa only [add_zero] using (Ordinal.isNormal_add_right (1 : Ordinal.{u})).strictMono.monotone
      (show (0 : Ordinal.{u}) ≤ a from zero_le)
  have h1 := one_le d
  have h0 : 0 < length s := zero_lt_one.trans_le (h1.trans hu.le)
  let first := Ordinal.enum ((· < ·) : s → s → Prop) ⟨0, h0⟩
  let upper := Ordinal.enum ((· < ·) : s → s → Prop) ⟨1 + d, hu⟩
  let after := Ordinal.enum ((· < ·) : s → s → Prop) ⟨1 + d + 1, h⟩
  refine ⟨first, upper, after, Ordinal.enum_lt_enum.mpr ?_, ?_⟩
  · change 1 + d < 1 + d + 1
    exact lt_add_one _
  have shift : StrictMono (fun x : Ordinal.{u} => 1 + x) :=
    (Ordinal.isNormal_add_right 1).strictMono
  let position (x : d.ToType) : Ordinal.{u} := x.toOrd.val
  have hp (x : d.ToType) : position x < d := x.toOrd.property
  let index (x : d.ToType) : Set.Iio (length s) :=
    ⟨1 + position x, (shift (hp x)).trans hu⟩
  let middle (x : d.ToType) : s := Ordinal.enum ((· < ·) : s → s → Prop) (index x)
  let image (x : d.ToType) : {x | x ∈ s ∧ first.val < x ∧ x < upper.val} :=
    ⟨(middle x).val, (middle x).property,
      (Ordinal.enum_lt_enum (r := (· < ·)) (o₁ := ⟨0, h0⟩) (o₂ := index x)).mpr (by
        change 0 < 1 + position x
        exact zero_lt_one.trans_le (one_le (position x))),
      (Ordinal.enum_lt_enum (r := (· < ·)) (o₁ := index x) (o₂ := ⟨1 + d, hu⟩)).mpr (by
        change 1 + position x < 1 + d
        exact shift (hp x))⟩
  have hMono : StrictMono image := by
    intro a b hx
    apply (Ordinal.enum_lt_enum (r := (· < ·)) (o₁ := index a) (o₂ := index b)).mpr
    change 1 + position a < 1 + position b
    exact shift (Ordinal.ToType.mk.symm.strictMono hx)
  have hType := (⟨⟨image, hMono.injective⟩, hMono.lt_iff_lt⟩ :
    ((· < ·) : d.ToType → d.ToType → Prop) ↪r
      ((· < ·) : {x | x ∈ s ∧ first.val < x ∧ x < upper.val} →
        {x | x ∈ s ∧ first.val < x ∧ x < upper.val} → Prop)).ordinal_type_le
  simpa only [Ordinal.type_toType] using hType

/-- Replace a family by open intervals without losing unbounded order types.
    A reserved stage beyond the upper endpoint permits strictly decreasing
    high boundaries on later refinements. -/
theorem refine_interval [Nonempty R] {J : I → Set R} (wide : UnboundedLengths J)
    (small : ∀ i, length (J i) < ω₁) :
    ∃ (K : I → Set R) (lo hi : I → R),
      UnboundedLengths K ∧
      (∀ i z, z ∈ K i → z ∈ J i ∧ lo i < z ∧ z < hi i) ∧
      (∀ i, (K i).Nonempty → lo i ∈ J i ∧ hi i ∈ J i ∧ ∃ t ∈ J i, hi i < t) := by
  classical
  obtain ⟨f, hf, hWide⟩ := candidate_indices wide small
  have localInterval (d : Set.Iio (ω₁ : Ordinal.{u})) :=
    interval_inside d.val (hWide d)
  choose l upper t ht hSize using localInterval
  let : Nonempty (Set.Iio (ω₁ : Ordinal.{u})) :=
    ⟨⟨0, (Ordinal.one_lt_omega0.trans Ordinal.omega0_lt_omega_one).trans_le' zero_le_one⟩⟩
  let default : R := Classical.choice inferInstance
  let lo (i : I) : R := if i ∈ Set.range f then (l (Function.invFun f i)).val else default
  let hi (i : I) : R := if i ∈ Set.range f then (upper (Function.invFun f i)).val else default
  let K (i : I) : Set R := {z | i ∈ Set.range f ∧ z ∈ J i ∧ lo i < z ∧ z < hi i}
  have lo_eq (d : Set.Iio (ω₁ : Ordinal.{u})) : lo (f d) = (l d).val := by
    dsimp only [lo]
    rw [ite_eq_left (Set.mem_range_self d), Function.leftInverse_invFun hf d]
  have hi_eq (d : Set.Iio (ω₁ : Ordinal.{u})) : hi (f d) = (upper d).val := by
    dsimp only [hi]
    rw [ite_eq_left (Set.mem_range_self d), Function.leftInverse_invFun hf d]
  refine ⟨K, lo, hi, ?_, fun _ _ h => h.2, ?_⟩
  · intro d hd
    have hNext : d + 1 < ω₁ := add_lt_omega_one hd (Ordinal.one_lt_omega0.trans Ordinal.omega0_lt_omega_one)
    let j : Set.Iio (ω₁ : Ordinal.{u}) := ⟨d + 1, hNext⟩
    have hEq : K (f j) = {z | z ∈ J (f j) ∧ (l j).val < z ∧ z < (upper j).val} := by
      ext z
      simp only [K, Set.mem_ofPred_eq, lo_eq, hi_eq, Set.mem_range_self, true_and]
    exact ⟨f j, (lt_add_one d).trans_le (hEq ▸ hSize j)⟩
  · rintro i ⟨z, hz⟩
    obtain ⟨d, rfl⟩ := hz.1
    rw [lo_eq, hi_eq]
    exact ⟨(l d).property, (upper d).property, (t d).val, (t d).property, ht d⟩

end DESTUVPairing.RankIntervals
