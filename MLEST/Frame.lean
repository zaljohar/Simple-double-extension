import MLEST.Matching

namespace MLEST
universe u
variable {A : Type u}

abbrev Outside (pool : Set A) := {a : A // a ∉ pool}
abbrev Unmatched (old : A → Set A) (D : Set (Set A)) (pool : Set A) :=
  {s : Set A // s ∈ D ∧ ∀ a ∈ pool, old a ≠ s}

def Allowed (old : A → Set A) (P : Set A → Prop)
    {D : Set (Set A)} {pool : Set A}
    (a : Outside pool) (s : Unmatched old D pool) : Prop :=
  old a.val ≠ s.val ∧ (P s.val → a.val ∈ s.val)

/-- Exact combinatorial hypotheses, not axioms of the object theory.
    The intended proof uses countable elementary enlargements. -/
structure Frame (old : A → Set A) (D : Set (Set A))
    (P : Set A → Prop) (pool : Set A) where
  oldInj : Function.Injective old
  fixedInD : ∀ a ∈ pool, old a ∈ D
  collection : ∀ s ∈ D, s ⊆ pool → ∃ a ∈ pool, old a = s
  universal : ∃ v ∈ pool, old v = Set.univ
  power : ∀ a ∈ pool, ∃ b ∈ pool, old b = {x | old x ⊆ old a}
  outsideFresh : Fresh (fun a => a ∉ pool)
  protectedFresh : ∀ s ∈ D, P s → (∀ a ∈ pool, old a ≠ s) →
    Fresh (fun a => a ∉ pool ∧ a ∈ s)
  singletonFresh : Fresh (fun b => ({b} : Set A) ∈ D ∧ ¬ P {b} ∧
    ∀ a ∈ pool, old a ≠ {b})
  leftEnum : Enumeration (Outside pool)
  rightEnum : Enumeration (Unmatched old D pool)

variable {old : A → Set A} {D : Set (Set A)} {P : Set A → Prop} {pool : Set A}

theorem allowed_left (F : Frame old D P pool) (a : Outside pool) :
    Fresh (Allowed old P a : Unmatched old D pool → Prop) := by
  classical
  intro xs
  have hi : Function.Injective (fun b : A => ({b} : Set A)) := by
    intro b c h
    change ({b} : Set A) = {c} at h
    have hb : b ∈ ({b} : Set A) := by simp
    rw [h] at hb
    simpa using hb
  obtain ⟨b,hb,_,hn⟩ := fresh_avoid_image hi F.singletonFresh []
    (old a.val :: xs.map Subtype.val)
  let s : Unmatched old D pool := ⟨{b},hb.1,hb.2.2⟩
  refine ⟨s,⟨?_,?_⟩,?_⟩
  · intro h
    apply hn
    exact List.mem_cons.mpr (Or.inl h.symm)
  · intro h
    exact False.elim (hb.2.1 h)
  · intro h
    apply hn
    exact List.mem_cons.mpr (Or.inr (List.mem_map.mpr ⟨s,h,rfl⟩))

theorem allowed_right (F : Frame old D P pool) (s : Unmatched old D pool) :
    Fresh (fun a : Outside pool => Allowed old P a s) := by
  classical
  intro xs
  have hf : Fresh (fun a => a ∉ pool ∧ (P s.val → a ∈ s.val)) := by
    intro l
    by_cases hP : P s.val
    · obtain ⟨a,ha,hl⟩ := F.protectedFresh s.val s.property.1 hP s.property.2 l
      exact ⟨a,⟨ha.1,fun _ => ha.2⟩,hl⟩
    · obtain ⟨a,ha,hl⟩ := F.outsideFresh l
      exact ⟨a,⟨ha,fun h => False.elim (hP h)⟩,hl⟩
  obtain ⟨a,ha,hx,hs⟩ := fresh_avoid_image F.oldInj hf (xs.map Subtype.val) [s.val]
  let b : Outside pool := ⟨a,ha.1⟩
  refine ⟨b,⟨?_,ha.2⟩,?_⟩
  · intro h
    exact hs (List.mem_cons.mpr (Or.inl h))
  · intro h
    exact hx (List.mem_map.mpr ⟨b,h,rfl⟩)

/-- What the matching lemma actually establishes. No elementarity or
    compactness is hidden in this result. -/
structure MapResult (old : A → Set A) (D : Set (Set A))
    (P : Set A → Prop) (pool : Set A) where
  E : A → Set A
  injective : Function.Injective E
  range_eq : Set.range E = D
  fixed_iff : ∀ a, E a = old a ↔ a ∈ pool
  protected_ok : ∀ a, P (E a) → a ∉ E a → E a = old a
  uc : ∀ a, E a ⊆ pool → E a = old a

theorem build_map (F : Frame old D P pool) : Nonempty (MapResult old D P pool) := by
  classical
  obtain ⟨f,hf,hR⟩ := matching_exists (Allowed old P : Outside pool → Unmatched old D pool → Prop)
    (allowed_left F) (allowed_right F) F.leftEnum F.rightEnum
  let E : A → Set A := fun a => if h : a ∈ pool then old a else (f ⟨a,h⟩).val
  have hin : ∀ a, a ∈ pool → E a = old a := by
    intro a h
    simp [E,h]
  have hout : ∀ a (h : a ∉ pool), E a = (f ⟨a,h⟩).val := by
    intro a h
    simp [E,h]
  have hfix : ∀ a, E a = old a ↔ a ∈ pool := by
    intro a
    constructor
    · intro he
      by_contra hn
      rw [hout a hn] at he
      exact (hR ⟨a,hn⟩).1 he.symm
    · exact hin a
  have hE : Function.Injective E := by
    intro a b he
    by_cases ha : a ∈ pool <;> by_cases hb : b ∈ pool
    · exact F.oldInj ((hin a ha).symm.trans (he.trans (hin b hb)))
    · exact False.elim ((f ⟨b,hb⟩).property.2 a ha
        ((hin a ha).symm.trans (he.trans (hout b hb))))
    · exact False.elim ((f ⟨a,ha⟩).property.2 b hb
        ((hin b hb).symm.trans (he.symm.trans (hout a ha))))
    · have hsub : f ⟨a,ha⟩ = f ⟨b,hb⟩ := Subtype.ext
        ((hout a ha).symm.trans (he.trans (hout b hb)))
      exact congrArg Subtype.val (hf.1 hsub)
  have hrange : Set.range E = D := by
    apply Set.ext
    intro s
    constructor
    · rintro ⟨a,rfl⟩
      by_cases ha : a ∈ pool
      · rw [hin a ha]
        exact F.fixedInD a ha
      · rw [hout a ha]
        exact (f ⟨a,ha⟩).property.1
    · intro hs
      by_cases h : ∃ a ∈ pool, old a = s
      · obtain ⟨a,ha,he⟩ := h
        exact ⟨a,(hin a ha).trans he⟩
      · have hu : ∀ a ∈ pool, old a ≠ s := fun a ha he => h ⟨a,ha,he⟩
        obtain ⟨a,ha⟩ := hf.2 (⟨s,hs,hu⟩ : Unmatched old D pool)
        exact ⟨a.val,(hout a.val a.property).trans (congrArg Subtype.val ha)⟩
  have hprotected : ∀ a, P (E a) → a ∉ E a → E a = old a := by
    intro a hp hn
    by_cases ha : a ∈ pool
    · exact hin a ha
    · exfalso
      rw [hout a ha] at hp hn
      exact hn ((hR ⟨a,ha⟩).2 hp)
  have huc : ∀ a, E a ⊆ pool → E a = old a := by
    intro a ha
    have hd : E a ∈ D := by
      rw [← hrange]
      exact ⟨a,rfl⟩
    obtain ⟨b,hb,he⟩ := F.collection (E a) hd ha
    have hab : a = b := hE (he.symm.trans (hin b hb).symm)
    subst b
    exact hin a hb
  exact ⟨⟨E,hE,hrange,hfix,hprotected,huc⟩⟩

end MLEST
