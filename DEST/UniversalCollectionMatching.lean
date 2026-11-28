import DEST.Strength
set_option autoImplicit false
set_option maxHeartbeats 0
universe u
namespace DESTUC
open DESTStrength
variable {X : Type u} [Countable X] (m : X → X → Prop) (U : Set X)
  (qs : List Unary) (D : Set (Set X))

/-- The finite-fragment back-and-forth step, independent of the ambient
    cumulative hierarchy and of any truth predicate for a proper class. -/
theorem finite_assignment_range (h : HullData m U qs D) :
    ∃ F : X → Set X, Function.Injective F ∧
      (∀ B ∈ D, ∃ a, F a = B) ∧
      (∀ a, F a = Trace m a ↔ a ∈ U) ∧
      (∀ a, Protected m U qs (F a) → a ∉ U → a ∈ F a) ∧
      (∀ a, F a ∈ D) := by
  classical
  have fresh (l : List (Outside U)) : ∃ b : Outside U, b ∉ l := by
    obtain ⟨b,hbu,hbl⟩ := h.outside_fresh (l.map Subtype.val)
    exact ⟨⟨b,hbu⟩,fun hb => hbl (List.mem_map.mpr ⟨_,hb,rfl⟩)⟩
  have single_fixed (b : Outside U) : ¬ Fixed m U {b.val} := by
    intro hb
    exact h.singleton_not_fixed b.val b.property hb
  let single (b : Outside U) : Free m U D :=
    ⟨{b.val},h.singleton_mem b.val b.property,single_fixed b⟩
  letI : Countable ↥D := h.countable
  letI : Countable (Free m U D) :=
    Function.Injective.countable (f := fun b : Free m U D => (⟨b.val,b.property.1⟩ : ↥D))
      (by intro a b he; apply Subtype.ext; exact congrArg (fun t : ↥D => t.val) he)
  obtain ⟨b,_⟩ := fresh []
  letI : Nonempty (Outside U) := ⟨b⟩
  letI : Nonempty (Free m U D) := ⟨single b⟩
  have left (a : Outside U) (l : List (Free m U D)) :
      ∃ B, B ∉ l ∧ Allowed m U qs D a B := by
    let f : Outside U → Set X := fun b => {b.val}
    have hf : Function.Injective f := by
      intro b c he
      apply Subtype.ext
      have hm : b.val ∈ f c := by rw [← he]; simp [f]
      exact Set.mem_singleton_iff.mp hm
    obtain ⟨k,hk⟩ := DEST.pullback_list hf (Trace m a.val :: l.map Subtype.val)
    obtain ⟨c,hc⟩ := fresh k
    refine ⟨single c,?_,?_,?_⟩
    · intro hm
      apply hc
      apply hk
      exact List.mem_cons.mpr (Or.inr (List.mem_map.mpr ⟨single c,hm,rfl⟩))
    · intro he
      apply hc
      apply hk
      exact List.mem_cons.mpr (Or.inl he.symm)
    · intro hp
      exact (h.singleton_unprotected c.val c.property hp).elim
  have right (B : Free m U D) (l : List (Outside U)) :
      ∃ a, a ∉ l ∧ Allowed m U qs D a B := by
    by_cases hp : Protected m U qs B.val
    · obtain ⟨a,ha,hl,hm⟩ := h.protected_fresh B.val B.property.1 hp B.property.2 (l.map Subtype.val)
      refine ⟨⟨a,ha⟩,?_,?_,fun _ => hm⟩
      · intro he
        exact hl (List.mem_map.mpr ⟨_,he,rfl⟩)
      · intro he
        exact ha (h.protected_trace a B.val hp he)
    · let f : Outside U → Set X := fun a => Trace m a.val
      have hf : Function.Injective f := fun _ _ he => Subtype.ext (h.ext he)
      obtain ⟨k,hk⟩ := DEST.pullback_list hf [B.val]
      obtain ⟨a,ha⟩ := fresh (l ++ k)
      refine ⟨a,fun he => ha (List.mem_append.mpr (Or.inl he)),?_,fun he => (hp he).elim⟩
      intro he
      exact ha (List.mem_append.mpr (Or.inr (hk a (by simpa using he))))
  obtain ⟨e,he⟩ := DEST.countable_matching (Allowed m U qs D) left right
  let F (a : X) : Set X := if ha : a ∈ U then Trace m a else (e ⟨a,ha⟩).val
  have pos (a : X) (ha : a ∈ U) : F a = Trace m a := by simp [F,ha]
  have neg' (a : X) (ha : a ∉ U) : F a = (e ⟨a,ha⟩).val := by simp [F,ha]
  refine ⟨F,?_,?_,?_,?_,?_⟩
  · intro a c hac
    by_cases ha : a ∈ U <;> by_cases hc : c ∈ U
    · exact h.ext ((pos a ha).symm.trans (hac.trans (pos c hc)))
    · exact ((e ⟨c,hc⟩).property.2 ⟨a,ha,((pos a ha).symm.trans hac).trans (neg' c hc)⟩).elim
    · exact ((e ⟨a,ha⟩).property.2 ⟨c,hc,((pos c hc).symm.trans hac.symm).trans (neg' a ha)⟩).elim
    · have heq : e ⟨a,ha⟩ = e ⟨c,hc⟩ :=
        Subtype.ext ((neg' a ha).symm.trans (hac.trans (neg' c hc)))
      exact congrArg Subtype.val (e.injective heq)
  · intro B hB
    by_cases hf : Fixed m U B
    · obtain ⟨a,ha,heq⟩ := hf
      exact ⟨a,(pos a ha).trans heq⟩
    · obtain ⟨a,ha⟩ := e.surjective ⟨B,hB,hf⟩
      exact ⟨a.val,(neg' a.val a.property).trans (congrArg Subtype.val ha)⟩
  · intro a
    constructor
    · intro hf
      by_contra hn
      exact (he ⟨a,hn⟩).1 (hf.symm.trans (neg' a hn))
    · exact pos a
  · intro a hp hn
    have hh := neg' a hn
    rw [hh] at hp ⊢
    exact (he ⟨a,hn⟩).2 hp

  · intro a
    by_cases ha : a ∈ U
    · rw [pos a ha]
      exact h.trace_mem a ha
    · rw [neg' a ha]
      exact (e ⟨a,ha⟩).property.1

end DESTUC
