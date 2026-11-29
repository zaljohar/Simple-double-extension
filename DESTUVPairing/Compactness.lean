import DESTUVPairing.Language
import Mathlib.Order.Filter.Finite
import Mathlib.Order.Filter.Germ.Basic
import Mathlib.Order.Filter.Ultrafilter.Defs

set_option autoImplicit false
set_option maxHeartbeats 0

namespace DESTUVPairing
open Filter

variable {I : Type} {M : I → Type} (u : Ultrafilter I)

private abbrev Product := (u : Filter I).Product M

private def point (x : ∀ i, M i) : Product (M := M) u := ↑x

private def relation (R : ∀ i, M i → M i → Prop) :
    Product (M := M) u → Product (M := M) u → Prop :=
  fun x y => Quotient.liftOn₂ x y (fun a b => ∀ᶠ i in u, R i (a i) (b i)) (by
    intro a b c d hac hbd
    apply propext
    constructor <;> intro h
    · filter_upwards [h, hac, hbd] with i hR h₁ h₂
      simpa only [← h₁, ← h₂] using hR
    · filter_upwards [h, hac, hbd] with i hR h₁ h₂
      simpa only [h₁, h₂] using hR)

private theorem relation_point (R : ∀ i, M i → M i → Prop) (a b : ∀ i, M i) :
    relation u R (point u a) (point u b) ↔ ∀ᶠ i in u, R i (a i) (b i) :=
  Iff.rfl

private theorem point_eq (a b : ∀ i, M i) :
    point u a = point u b ↔ ∀ᶠ i in u, a i = b i :=
  Quotient.eq''

private theorem forall_point (P : Product (M := M) u → Prop) :
    (∀ q, P q) ↔ ∀ a : ∀ i, M i, P (point u a) :=
  Quotient.forall

private theorem exists_point (P : Product (M := M) u → Prop) :
    (∃ q, P q) ↔ ∃ a : ∀ i, M i, P (point u a) :=
  Quotient.exists

private theorem eventually_iff_of_ultra (P Q : I → Prop) :
    (∀ᶠ i in u, P i ↔ Q i) ↔ ((∀ᶠ i in u, P i) ↔ ∀ᶠ i in u, Q i) := by
  simp only [iff_iff_implies_and_implies, eventually_and, Ultrafilter.eventually_imp]

variable [∀ i, Nonempty (M i)]

private theorem exists_sections (P : ∀ i, M i → Prop) :
    (∃ a : ∀ i, M i, ∀ᶠ i in u, P i (a i)) ↔ ∀ᶠ i in u, ∃ x, P i x := by
  constructor
  · rintro ⟨a, ha⟩
    exact ha.mono fun i hi => ⟨a i, hi⟩
  · intro h
    classical
    refine ⟨fun i => Classical.epsilon (P i), h.mono fun _ h' => Classical.epsilon_spec h'⟩

private theorem forall_sections (P : ∀ i, M i → Prop) :
    (∀ a : ∀ i, M i, ∀ᶠ i in u, P i (a i)) ↔ ∀ᶠ i in u, ∀ x, P i x := by
  constructor
  · intro h
    by_contra hn
    have hex : ∀ᶠ i in u, ∃ x, ¬ P i x :=
      ((Ultrafilter.eventually_not (f := u)).2 hn).mono fun _ hi => not_forall.mp hi
    obtain ⟨a, ha⟩ := (exists_sections u _).2 hex
    exact (Ultrafilter.eventually_not.mp ha) (h a)
  · intro h a
    exact h.mono fun i hi => hi (a i)

omit [∀ i, Nonempty (M i)] in
private theorem point_upd (v : Nat → ∀ i, M i) (j : Nat) (a : ∀ i, M i) :
    upd (fun k => point u (v k)) j (point u a) = fun k => point u (upd v j a k) := by
  funext k
  by_cases h : k = j <;> simp [upd, h]

omit [∀ i, Nonempty (M i)] in
private theorem section_upd (v : Nat → ∀ i, M i) (j k : Nat) (a : ∀ i, M i) (i : I) :
    upd v j a k i = upd (fun n => v n i) j (a i) k := by
  by_cases h : k = j <;> simp [upd, h]

-- Łoś for the named syntax used by the specification.
private theorem eval_product (m r : ∀ i, M i → M i → Prop) (p : Formula)
    (v : Nat → ∀ i, M i) :
    p.eval (relation u m) (relation u r) (fun k => point u (v k)) ↔
      ∀ᶠ i in u, p.eval (m i) (r i) (fun k => v k i) := by
  induction p generalizing v with
  | eq => exact point_eq u _ _
  | mem => exact relation_point u m _ _
  | mem2 => exact relation_point u r _ _
  | bot => simp only [Formula.eval, eventually_const]
  | neg p ih => simp only [Formula.eval, ih, Ultrafilter.eventually_not]
  | and p q hp hq => simp only [Formula.eval, hp, hq, eventually_and]
  | or p q hp hq => simp only [Formula.eval, hp, hq, Ultrafilter.eventually_or]
  | imp p q hp hq => simp only [Formula.eval, hp, hq, Ultrafilter.eventually_imp]
  | iff p q hp hq => simp only [Formula.eval, hp, hq, eventually_iff_of_ultra]
  | all j p ih =>
    simp only [Formula.eval, forall_point, point_upd, ih, section_upd, ← forall_sections]
  | ex j p ih =>
    simp only [Formula.eval, exists_point, point_upd, ih, section_upd, ← exists_sections]

omit [∀ i, Nonempty (M i)] in
private theorem lift_valuation (v : Nat → Product (M := M) u) :
    ∃ w : Nat → ∀ i, M i, v = fun j => point u (w j) := by
  have hs (j : Nat) : ∃ w : ∀ i, M i, v j = point u w := by
    induction v j using Quotient.ind with
    | _ w => exact ⟨w, rfl⟩
  choose w hw using hs
  exact ⟨w, funext hw⟩

private theorem product_core (m r : ∀ i, M i → M i → Prop) (h : ∀ i, Core (m i) (r i)) :
    Core (relation u m) (relation u r) := by
  have extensional (s : ∀ i, M i → M i → Prop)
      (hs : ∀ i, ∀ a b, (∀ x, s i x a ↔ s i x b) → a = b) :
      ∀ a b, (∀ x, relation u s x a ↔ relation u s x b) → a = b := by
    simpa only [forall_point, relation_point, point_eq, ← forall_sections,
      eventually_iff_of_ultra, Ultrafilter.eventually_imp] using
      (Eventually.of_forall (f := (u : Filter I)) hs)
  refine ⟨extensional m (fun i => (h i).ext1), extensional r (fun i => (h i).ext2),
    ?_, ?_, ?_⟩
  · intro p hp v
    obtain ⟨w, rfl⟩ := lift_valuation u v
    simpa only [exists_point, forall_point, relation_point, point_upd,
      eval_product, section_upd, ← exists_sections, ← forall_sections,
      eventually_iff_of_ultra] using
      (Eventually.of_forall (f := (u : Filter I)) (fun i => (h i).comp p hp (fun j => w j i)))
  · intro p v
    obtain ⟨w, rfl⟩ := lift_valuation u v
    simpa only [Zero, NatPred, Ind, Succ, forall_point, exists_point, relation_point,
      point_eq, point_upd, eval_product, section_upd, ← exists_sections, ← forall_sections,
      eventually_iff_of_ultra, eventually_and, Ultrafilter.eventually_not,
      Ultrafilter.eventually_or, Ultrafilter.eventually_imp] using
      (Eventually.of_forall (f := (u : Filter I)) (fun i => (h i).induction5 p (fun j => w j i)))
  · simpa only [Uniform, forall_point, relation_point, ← forall_sections,
      eventually_iff_of_ultra, Ultrafilter.eventually_imp] using
      (Eventually.of_forall (f := (u : Filter I)) (fun i => (h i).uc2))

private theorem product_uniformity (m r : ∀ i, M i → M i → Prop)
    (p : Formula)
    (h : ∀ᶠ i in u, ∀ (v : Nat → M i) (a : M i),
      (∀ j, p.free j → j ≠ 0 → Uniform (m i) (r i) (v j)) →
      (∀ x, r i x a ↔ p.eval (m i) (r i) (upd v 0 x)) →
      ¬ r i a a → Uniform (m i) (r i) a) :
    ∀ (v : Nat → Product (M := M) u) (a : Product (M := M) u),
      (∀ j, p.free j → j ≠ 0 → Uniform (relation u m) (relation u r) (v j)) →
      (∀ x, relation u r x a ↔ p.eval (relation u m) (relation u r) (upd v 0 x)) →
      ¬ relation u r a a → Uniform (relation u m) (relation u r) a := by
  intro v a
  obtain ⟨w, rfl⟩ := lift_valuation u v
  induction a using Quotient.ind with
  | _ a =>
    change _ → _ → ¬ relation u r (point u a) (point u a) → _
    have params :
        (∀ j, p.free j → j ≠ 0 → Uniform (relation u m) (relation u r) (point u (w j))) →
        ∀ᶠ i in u, ∀ j, p.free j → j ≠ 0 → Uniform (m i) (r i) (w j i) := by
      intro hv
      have hf (j : Fin p.bound) : ∀ᶠ i in u,
          p.free j.val → j.val ≠ 0 → Uniform (m i) (r i) (w j.val i) := by
        simpa only [Uniform, forall_point, relation_point, ← forall_sections,
          eventually_iff_of_ultra, Ultrafilter.eventually_imp, eventually_const] using hv j.val
      exact (eventually_all.mpr hf).mono fun i hi j hj => hi ⟨j, free_lt_bound p j hj⟩ hj
    intro hv ha hn
    change (∀ x, relation u r x (point u a) ↔ _) at ha
    have h' := h.mono fun i hi => hi (fun j => w j i) (a i)
    have he : ∀ᶠ i in u, ∀ x, r i x (a i) ↔ p.eval (m i) (r i) (upd (fun j => w j i) 0 x) := by
      simpa only [forall_point, relation_point, point_upd, eval_product, section_upd,
        ← forall_sections, eventually_iff_of_ultra] using ha
    have hn' := (Ultrafilter.eventually_not (f := u)).2 (mt (relation_point u r a a).2 hn)
    have hu : ∀ᶠ i in u, Uniform (m i) (r i) (a i) := by
      filter_upwards [h', params hv, he, hn'] with i hi hv' ha' hn''
      exact hi hv' ha' hn''
    change Uniform (relation u m) (relation u r) (point u a)
    simpa only [Uniform, forall_point, relation_point, ← forall_sections,
      eventually_iff_of_ultra] using hu

/-- Compactness for the frozen schemes, via their ultraproduct over the
    directed set of finite uniformity fragments. -/
theorem finite_fragments_to_model
    (h : ∀ active : Set Formula, active.Finite → FragmentExists active) : ModelExists := by
  classical
  let I := Finset Formula
  have models (s : I) := h (↑s) s.finite_toSet
  choose M m r hn hf using models
  let u : Ultrafilter I := Ultrafilter.of (Filter.atTop : Filter I)
  let : ∀ i, Nonempty (M i) := hn
  refine ⟨Product (M := M) u, relation u m, relation u r,
    ⟨point u (fun s => Classical.choice (hn s))⟩, ?_⟩
  refine ⟨⟨product_core u m r (fun i => (hf i).1), ?_, ?_, ?_⟩, ?_⟩
  · intro p hp
    apply product_uniformity u m r p
    have hs : ∀ᶠ i in (Filter.atTop : Filter I), p ∈ i :=
      eventually_atTop.mpr ⟨{p}, fun _ hi => Finset.mem_of_subset hi (Finset.mem_singleton_self p)⟩
    exact (hs.filter_mono (Ultrafilter.of_le _)).mono fun i hi => (hf i).2.1 p hi hp
  · simpa only [Uniform, forall_point, exists_point, relation_point, ← forall_sections,
      ← exists_sections, eventually_iff_of_ultra, eventually_and] using
      (Eventually.of_forall (f := (u : Filter I)) (fun i => (hf i).2.2.1))
  · simpa only [UP, Uniform, Sub, forall_point, exists_point, relation_point, ← forall_sections,
      ← exists_sections, eventually_iff_of_ultra, eventually_and, Ultrafilter.eventually_imp] using
      (Eventually.of_forall (f := (u : Filter I)) (fun i => (hf i).2.2.2.1))
  · simpa only [Pairing, forall_point, exists_point, relation_point, point_eq, ← forall_sections,
      ← exists_sections, eventually_iff_of_ultra, Ultrafilter.eventually_or] using
      (Eventually.of_forall (f := (u : Filter I)) (fun i => (hf i).2.2.2.2))

end DESTUVPairing
