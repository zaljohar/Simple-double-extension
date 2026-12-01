import MLEST.Step

namespace MLEST
universe u v
variable {A : Type u}

/-- Externally finite; this predicate is used only in the metatheory. -/
def Covered (s : Set A) : Prop := ∃ l : List A, ∀ x ∈ s, x ∈ l

theorem covered_singleton (a : A) : Covered ({a} : Set A) := by
  refine ⟨[a],?_⟩
  intro x hx
  simpa using hx

/-- Enumerate all subsets of a finite list of points. -/
def subsets : List A → List (Set A)
  | [] => [∅]
  | a::l => subsets l ++ (subsets l).map (insert a)

theorem subset_in_subsets (l : List A) (s : Set A) (h : ∀ x ∈ s, x ∈ l) :
    s ∈ subsets l := by
  classical
  induction l generalizing s with
  | nil =>
    have he : s = ∅ := by
      ext x
      constructor
      · intro hx
        exact False.elim (by simpa using h x hx)
      · intro hx
        exact False.elim (by simpa using hx)
    simp [subsets,he]
  | cons a l ih =>
    by_cases ha : a ∈ s
    · let t : Set A := {x | x ∈ s ∧ x ≠ a}
      have ht : ∀ x ∈ t, x ∈ l := by
        intro x hx
        exact (List.mem_cons.mp (h x hx.1)).resolve_left hx.2
      have hst : insert a t = s := by
        ext x
        constructor
        · intro hx
          rcases Set.mem_insert_iff.mp hx with he | he
          · simpa [he] using ha
          · exact he.1
        · intro hx
          by_cases he : x = a
          · exact Set.mem_insert_iff.mpr (Or.inl he)
          · exact Set.mem_insert_iff.mpr (Or.inr ⟨hx,he⟩)
      exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨t,ih t ht,hst⟩))
    · have ht : ∀ x ∈ s, x ∈ l := by
        intro x hx
        apply (List.mem_cons.mp (h x hx)).resolve_left
        intro he
        exact ha (he ▸ hx)
      exact List.mem_append.mpr (Or.inl (ih s ht))

theorem power_covered {old : A → Set A} (hi : Function.Injective old)
    {a : A} (ha : Covered (old a)) : Covered {x | old x ⊆ old a} := by
  obtain ⟨l,hl⟩ := ha
  obtain ⟨xs,hxs⟩ := preimage_list hi (subsets l)
  refine ⟨xs,?_⟩
  intro x hx
  exact hxs x (subset_in_subsets l (old x) (fun y hy => hl y (hx hy)))

theorem fresh_not_covered {S : Set A} (h : Fresh (fun a => a ∈ S)) : ¬ Covered S := by
  rintro ⟨l,hl⟩
  obtain ⟨a,ha,hn⟩ := h l
  exact hn (hl a ha)

noncomputable def Enumeration.restrict (e : Enumeration A) (P : A → Prop) :
    Enumeration {a : A // P a} := by
  classical
  let f : Nat → Option {a : A // P a} := fun n =>
    match e.get n with
    | none => none
    | some a => if h : P a then some ⟨a,h⟩ else none
  refine ⟨f,?_⟩
  intro a
  obtain ⟨n,hn⟩ := e.covers a.val
  exact ⟨n,by simp [f,hn,a.property]⟩

noncomputable def Enumeration.image {B : Type v} (e : Enumeration A)
    (f : A → B) (hs : Function.Surjective f) : Enumeration B where
  get n := (e.get n).map f
  covers b := by
    obtain ⟨a,ha⟩ := hs b
    obtain ⟨n,hn⟩ := e.covers a
    exact ⟨n,by simp [hn,ha]⟩

/-- A single formula for the preceding extension. -/
theorem old_def (m : Membership A) (n : Nat) (hn : 2 ≤ n) (a : A) :
    oldMap m n a ∈ DefFamily m n := by
  refine ⟨.mem (n-1) (.var 0) (.par a),?_,?_⟩
  · change 1 ≤ n-1 ∧ n-1 < n
    omega
  · intro y
    rfl

theorem singleton_def (m : Membership A) (n : Nat) (a : A) :
    ({a} : Set A) ∈ DefFamily m n := by
  refine ⟨.eq (.var 0) (.par a),trivial,?_⟩
  intro y
  rfl

theorem univ_def (m : Membership A) (n : Nat) :
    (Set.univ : Set A) ∈ DefFamily m n := by
  refine ⟨.eq (.var 0) (.var 0),trivial,?_⟩
  intro y
  simp [Formula.sat,Formula.eval,Term.eval]

theorem power_protected (m : Membership A) (n : Nat) (hn : 2 ≤ n)
    (small : Set A) {a : A} (ha : a ∈ small) :
    Protected m n small {x | oldMap m n x ⊆ oldMap m n a} := by
  refine ⟨.all 1 (.impl (.mem (n-1) (.var 1) (.var 0))
      (.mem (n-1) (.var 1) (.par a))),?_,?_,?_⟩
  · change (1 ≤ n-1 ∧ n-1 < n) ∧ (1 ≤ n-1 ∧ n-1 < n)
    omega
  · simp [Formula.good,Term.good,ha]
  · intro x
    simp [Formula.sat,Formula.eval,Term.eval,put,oldMap,Set.subset_def]

theorem Term.good_mono {P Q : A → Prop} (h : ∀ a, P a → Q a)
    (t : Term A) : t.good P → t.good Q := by
  cases t with
  | var _ => intro _; trivial
  | par a => exact h a

theorem Formula.good_mono {P Q : A → Prop} (h : ∀ a, P a → Q a)
    (p : Formula A) : p.good P → p.good Q := by
  induction p with
  | eq a b => exact fun hg => ⟨Term.good_mono h a hg.1,Term.good_mono h b hg.2⟩
  | mem i a b => exact fun hg => ⟨Term.good_mono h a hg.1,Term.good_mono h b hg.2⟩
  | neg p ih => exact ih
  | conj p q ihp ihq => exact fun hg => ⟨ihp hg.1,ihq hg.2⟩
  | disj p q ihp ihq => exact fun hg => ⟨ihp hg.1,ihq hg.2⟩
  | impl p q ihp ihq => exact fun hg => ⟨ihp hg.1,ihq hg.2⟩
  | iff p q ihp ihq => exact fun hg => ⟨ihp hg.1,ihq hg.2⟩
  | all i p ih => exact ih
  | ex i p ih => exact ih

theorem protected_mono (m : Membership A) (n : Nat)
    {small large : Set A} (h : small ⊆ large) {s : Set A} :
    Protected m n small s → Protected m n large s := by
  rintro ⟨p,hp,hg,hs⟩
  exact ⟨p,hp,Formula.good_mono (fun _ ha => h ha) p hg,hs⟩

/-- The precise finite-image consequences of an elementary enlargement
    used by the mathematical proof. They are not part of the target theory.
    An existence construction is provided in Enlargement.lean. -/
structure EnlargementData (m : Membership A) (n : Nat) (small : Set A) where
  oldInj : Function.Injective (oldMap m n)
  universal : ∃ v ∈ small, oldMap m n v = Set.univ
  finiteRep : ∀ s : Set A, Covered s → s ⊆ small →
    ∃ a ∈ small, oldMap m n a = s
  finiteMembers : ∀ a ∈ small, Covered (oldMap m n a) → oldMap m n a ⊆ small
  finiteProtected : ∀ s : Set A, Covered s → Protected m n small s → s ⊆ small
  infiniteOutside : ∀ s ∈ DefFamily m n, ¬ Covered s →
    Fresh (fun a => a ∉ small ∧ a ∈ s)
  univInfinite : ¬ Covered (Set.univ : Set A)
  carrierEnum : Enumeration A
  definableEnum : Enumeration {s : Set A // s ∈ DefFamily m n}

def finitePool (m : Membership A) (n : Nat) (small : Set A) : Set A :=
  {a | a ∈ small ∧ (Covered (oldMap m n a) ∨ oldMap m n a = Set.univ)}

/-- No closure iteration is needed: take all members of the small elementary
    submodel whose preceding extensions are finite or universal. -/
noncomputable def frame_of_enlargement (m : Membership A) (n : Nat) (hn : 2 ≤ n)
    (small : Set A) (H : EnlargementData m n small) :
    Frame (oldMap m n) (DefFamily m n) (Protected m n (finitePool m n small))
      (finitePool m n small) := by
  classical
  let pool := finitePool m n small
  have hps : pool ⊆ small := fun _ h => h.1
  have hOut : Fresh (fun a => a ∉ small) := by
    intro l
    obtain ⟨a,ha,hl⟩ := H.infiniteOutside Set.univ (univ_def m n) H.univInfinite l
    exact ⟨a,ha.1,hl⟩
  have hFinite : ∀ s : Set A, Covered s → s ⊆ small →
      ∃ a ∈ pool, oldMap m n a = s := by
    intro s hf hs
    obtain ⟨a,ha,he⟩ := H.finiteRep s hf hs
    have hc : Covered (oldMap m n a) := by rw [he]; exact hf
    exact ⟨a,⟨ha,Or.inl hc⟩,he⟩
  refine { oldInj := H.oldInj
           fixedInD := fun a _ => old_def m n hn a
           collection := ?_
           universal := ?_
           power := ?_
           outsideFresh := ?_
           protectedFresh := ?_
           singletonFresh := ?_
           leftEnum := H.carrierEnum.restrict (fun a => a ∉ pool)
           rightEnum := ?_ }
  · intro s hsD hs
    have hf : Covered s := by
      by_contra hnf
      obtain ⟨a,ha,_⟩ := H.infiniteOutside s hsD hnf []
      exact ha.1 (hps (hs ha.2))
    exact hFinite s hf (fun a ha => hps (hs ha))
  · obtain ⟨v,hv,he⟩ := H.universal
    exact ⟨v,⟨hv,Or.inr he⟩,he⟩
  · intro a ha
    rcases ha.2 with hf | hu
    · let s : Set A := {x | oldMap m n x ⊆ oldMap m n a}
      have hs : Covered s := power_covered H.oldInj hf
      have hsub : s ⊆ small := H.finiteProtected s hs (power_protected m n hn small ha.1)
      exact hFinite s hs hsub
    · refine ⟨a,ha,?_⟩
      rw [hu]
      ext x
      simp
  · intro l
    obtain ⟨a,ha,hl⟩ := hOut l
    exact ⟨a,fun hp => ha (hps hp),hl⟩
  · intro s hs hp hnot l
    have hf : ¬ Covered s := by
      intro hc
      have hsub := H.finiteProtected s hc (protected_mono m n hps hp)
      obtain ⟨a,ha,he⟩ := hFinite s hc hsub
      exact hnot a ha he
    obtain ⟨a,ha,hl⟩ := H.infiniteOutside s hs hf l
    exact ⟨a,⟨fun hb => ha.1 (hps hb),ha.2⟩,hl⟩
  · intro l
    obtain ⟨b,hb,hl⟩ := hOut l
    refine ⟨b,⟨singleton_def m n b,?_,?_⟩,hl⟩
    · intro hp
      have hsub := H.finiteProtected {b} (covered_singleton b) (protected_mono m n hps hp)
      exact hb (hsub (by simp))
    · intro a ha he
      have hf : Covered (oldMap m n a) := by rw [he]; exact covered_singleton b
      have hm := H.finiteMembers a ha.1 hf
      exact hb (hm (by rw [he]; simp))
  · let e := H.definableEnum.restrict (fun s => ∀ a ∈ pool, oldMap m n a ≠ s.val)
    exact e.image (fun s => ⟨s.val.val,s.val.property,s.property⟩)
      (fun s => ⟨⟨⟨s.val,s.property.1⟩,s.property.2⟩,Subtype.ext rfl⟩)

end MLEST
