import MLEST.Specification

namespace MLEST
universe u v
variable {X : Type u} {Y : Type v}

/-- Every finite list can be avoided; this is not a cardinality bound on UC. -/
def Fresh (P : X → Prop) : Prop := ∀ xs : List X, ∃ x, P x ∧ x ∉ xs

/-- An optional enumeration also works for an empty domain. -/
structure Enumeration (X : Type u) where
  get : Nat → Option X
  covers : ∀ x, ∃ n, get n = some x

/-- Finite matching, in list form. -/
def Good (R : X → Y → Prop) (l : List (X × Y)) : Prop :=
  (∀ p ∈ l, R p.1 p.2) ∧
  (∀ p ∈ l, ∀ q ∈ l, p.1 = q.1 → p.2 = q.2) ∧
  (∀ p ∈ l, ∀ q ∈ l, p.2 = q.2 → p.1 = q.1)

def Includes (l k : List (X × Y)) : Prop := ∀ p ∈ l, p ∈ k

theorem good_nil (R : X → Y → Prop) : Good R [] := by
  simp [Good]

theorem good_cons {R : X → Y → Prop} {l : List (X × Y)}
    (h : Good R l) {x : X} {y : Y} (hr : R x y)
    (hx : ∀ p ∈ l, p.1 ≠ x) (hy : ∀ p ∈ l, p.2 ≠ y) :
    Good R ((x,y) :: l) := by
  rcases h with ⟨hR, hL, hR'⟩
  refine ⟨?_, ?_, ?_⟩
  · intro p hp
    rcases List.mem_cons.mp hp with rfl | hp
    · exact hr
    · exact hR p hp
  · intro p hp q hq he
    rcases List.mem_cons.mp hp with rfl | hp <;>
      rcases List.mem_cons.mp hq with rfl | hq
    · rfl
    · exact False.elim (hx q hq he.symm)
    · exact False.elim (hx p hp he)
    · exact hL p hp q hq he
  · intro p hp q hq he
    rcases List.mem_cons.mp hp with rfl | hp <;>
      rcases List.mem_cons.mp hq with rfl | hq
    · rfl
    · exact False.elim (hy q hq he.symm)
    · exact False.elim (hy p hp he)
    · exact hR' p hp q hq he

theorem extend_left {R : X → Y → Prop}
    (hl : ∀ x, Fresh (R x)) {l : List (X × Y)} (h : Good R l) (x : X) :
    ∃ k, Good R k ∧ Includes l k ∧ ∃ y, (x,y) ∈ k := by
  classical
  by_cases hx : ∃ y, (x,y) ∈ l
  · exact ⟨l, h, fun _ hp => hp, hx⟩
  · obtain ⟨y, hry, hy⟩ := hl x (l.map Prod.snd)
    have hx' : ∀ p ∈ l, p.1 ≠ x := by
      intro p hp he
      apply hx
      refine ⟨p.2, ?_⟩
      obtain ⟨a,b⟩ := p
      dsimp at he ⊢
      simpa [he] using hp
    have hy' : ∀ p ∈ l, p.2 ≠ y := by
      intro p hp he
      apply hy
      rw [← he]
      exact List.mem_map.mpr ⟨p,hp,rfl⟩
    exact ⟨(x,y)::l, good_cons h hry hx' hy',
      fun p hp => List.mem_cons.mpr (Or.inr hp),
      y, List.mem_cons.mpr (Or.inl rfl)⟩

theorem extend_right {R : X → Y → Prop}
    (hr : ∀ y, Fresh (fun x => R x y)) {l : List (X × Y)}
    (h : Good R l) (y : Y) :
    ∃ k, Good R k ∧ Includes l k ∧ ∃ x, (x,y) ∈ k := by
  classical
  by_cases hy : ∃ x, (x,y) ∈ l
  · exact ⟨l, h, fun _ hp => hp, hy⟩
  · obtain ⟨x, hxy, hx⟩ := hr y (l.map Prod.fst)
    have hx' : ∀ p ∈ l, p.1 ≠ x := by
      intro p hp he
      apply hx
      rw [← he]
      exact List.mem_map.mpr ⟨p,hp,rfl⟩
    have hy' : ∀ p ∈ l, p.2 ≠ y := by
      intro p hp he
      apply hy
      refine ⟨p.1, ?_⟩
      obtain ⟨a,b⟩ := p
      dsimp at he ⊢
      simpa [he] using hp
    exact ⟨(x,y)::l, good_cons h hxy hx' hy',
      fun p hp => List.mem_cons.mpr (Or.inr hp),
      x, List.mem_cons.mpr (Or.inl rfl)⟩

def CoversLeft (l : List (X × Y)) : Option X → Prop
  | none => True
  | some x => ∃ y, (x,y) ∈ l

def CoversRight (l : List (X × Y)) : Option Y → Prop
  | none => True
  | some y => ∃ x, (x,y) ∈ l

theorem extend_both {R : X → Y → Prop}
    (hl : ∀ x, Fresh (R x)) (hr : ∀ y, Fresh (fun x => R x y))
    {l : List (X × Y)} (h : Good R l) (a : Option X) (b : Option Y) :
    ∃ k, Good R k ∧ Includes l k ∧ CoversLeft k a ∧ CoversRight k b := by
  have ha : ∃ j, Good R j ∧ Includes l j ∧ CoversLeft j a := by
    cases a with
    | none => exact ⟨l,h,fun _ hp => hp, trivial⟩
    | some x => exact extend_left hl h x
  obtain ⟨j,hj,hi,ha⟩ := ha
  have hb : ∃ k, Good R k ∧ Includes j k ∧ CoversRight k b := by
    cases b with
    | none => exact ⟨j,hj,fun _ hp => hp,trivial⟩
    | some y => exact extend_right hr hj y
  obtain ⟨k,hk,hjk,hb⟩ := hb
  refine ⟨k,hk,fun p hp => hjk p (hi p hp),?_,hb⟩
  cases a with
  | none => trivial
  | some x =>
    obtain ⟨y,hy⟩ := ha
    exact ⟨y,hjk (x,y) hy⟩

noncomputable def nextMatch (R : X → Y → Prop)
    (hl : ∀ x, Fresh (R x)) (hr : ∀ y, Fresh (fun x => R x y))
    (l : {l : List (X × Y) // Good R l}) (a : Option X) (b : Option Y) :
    {k : List (X × Y) // Good R k ∧ Includes l.val k ∧ CoversLeft k a ∧ CoversRight k b} :=
  ⟨Classical.choose (extend_both hl hr l.property a b),
   Classical.choose_spec (extend_both hl hr l.property a b)⟩

noncomputable def stage (R : X → Y → Prop)
    (hl : ∀ x, Fresh (R x)) (hr : ∀ y, Fresh (fun x => R x y))
    (ex : Enumeration X) (ey : Enumeration Y) : Nat → {l : List (X × Y) // Good R l}
  | 0 => ⟨[], good_nil R⟩
  | n+1 =>
    let k := nextMatch R hl hr (stage R hl hr ex ey n) (ex.get n) (ey.get n)
    ⟨k.val,k.property.1⟩

theorem stage_step (R : X → Y → Prop)
    (hl : ∀ x, Fresh (R x)) (hr : ∀ y, Fresh (fun x => R x y))
    (ex : Enumeration X) (ey : Enumeration Y) (n : Nat) :
    Includes (stage R hl hr ex ey n).val (stage R hl hr ex ey (n+1)).val ∧
    CoversLeft (stage R hl hr ex ey (n+1)).val (ex.get n) ∧
    CoversRight (stage R hl hr ex ey (n+1)).val (ey.get n) := by
  exact (nextMatch R hl hr (stage R hl hr ex ey n) (ex.get n) (ey.get n)).property.2

theorem stage_mono (R : X → Y → Prop)
    (hl : ∀ x, Fresh (R x)) (hr : ∀ y, Fresh (fun x => R x y))
    (ex : Enumeration X) (ey : Enumeration Y) {n m : Nat} (h : n ≤ m) :
    Includes (stage R hl hr ex ey n).val (stage R hl hr ex ey m).val := by
  induction m with
  | zero =>
    have he : n = 0 := by omega
    subst n
    exact fun _ hp => hp
  | succ m ih =>
    by_cases he : n = m+1
    · subst n
      exact fun _ hp => hp
    · have hn : n ≤ m := by omega
      exact fun p hp => (stage_step R hl hr ex ey m).1 p (ih hn p hp)

/-- Countable back-and-forth with infinitely many choices on both sides. -/
theorem matching_exists (R : X → Y → Prop)
    (hl : ∀ x, Fresh (R x)) (hr : ∀ y, Fresh (fun x => R x y))
    (ex : Enumeration X) (ey : Enumeration Y) :
    ∃ f : X → Y, Function.Bijective f ∧ ∀ x, R x (f x) := by
  classical
  let G : X → Y → Prop := fun x y => ∃ n, (x,y) ∈ (stage R hl hr ex ey n).val
  have hleft : ∀ x, ∃ y, G x y := by
    intro x
    obtain ⟨n,hn⟩ := ex.covers x
    have h := (stage_step R hl hr ex ey n).2.1
    rw [hn] at h
    obtain ⟨y,hy⟩ := h
    exact ⟨y,n+1,hy⟩
  have hright : ∀ y, ∃ x, G x y := by
    intro y
    obtain ⟨n,hn⟩ := ey.covers y
    have h := (stage_step R hl hr ex ey n).2.2
    rw [hn] at h
    obtain ⟨x,hx⟩ := h
    exact ⟨x,n+1,hx⟩
  have hG : ∀ x y, G x y → R x y := by
    intro x y h
    obtain ⟨n,hn⟩ := h
    exact (stage R hl hr ex ey n).property.1 (x,y) hn
  have hlu : ∀ x y z, G x y → G x z → y = z := by
    intro x y z hy hz
    obtain ⟨n,hn⟩ := hy
    obtain ⟨m,hm⟩ := hz
    let k := max n m
    have hn' := stage_mono R hl hr ex ey (show n ≤ k from le_max_left _ _) (x,y) hn
    have hm' := stage_mono R hl hr ex ey (show m ≤ k from le_max_right _ _) (x,z) hm
    exact (stage R hl hr ex ey k).property.2.1 (x,y) hn' (x,z) hm' rfl
  have hru : ∀ x z y, G x y → G z y → x = z := by
    intro x z y hx hz
    obtain ⟨n,hn⟩ := hx
    obtain ⟨m,hm⟩ := hz
    let k := max n m
    have hn' := stage_mono R hl hr ex ey (show n ≤ k from le_max_left _ _) (x,y) hn
    have hm' := stage_mono R hl hr ex ey (show m ≤ k from le_max_right _ _) (z,y) hm
    exact (stage R hl hr ex ey k).property.2.2 (x,y) hn' (z,y) hm' rfl
  let f : X → Y := fun x => Classical.choose (hleft x)
  have hf : ∀ x, G x (f x) := fun x => Classical.choose_spec (hleft x)
  refine ⟨f, ⟨?_,?_⟩, fun x => hG x (f x) (hf x)⟩
  · intro x z h
    apply hru x z (f x) (hf x)
    simpa [h] using hf z
  · intro y
    obtain ⟨x,hx⟩ := hright y
    exact ⟨x,hlu x (f x) y (hf x) hx⟩

/-- Finite forbidden images of an injection have a finite preimage list. -/
theorem preimage_list {f : X → Y} (hf : Function.Injective f) (ys : List Y) :
    ∃ xs : List X, ∀ x, f x ∈ ys → x ∈ xs := by
  classical
  induction ys with
  | nil => exact ⟨[], by simp⟩
  | cons y ys ih =>
    obtain ⟨xs,hxs⟩ := ih
    by_cases h : ∃ x, f x = y
    · obtain ⟨a,ha⟩ := h
      refine ⟨a::xs,?_⟩
      intro x hx
      rcases List.mem_cons.mp hx with he | he
      · exact List.mem_cons.mpr (Or.inl (hf (he.trans ha.symm)))
      · exact List.mem_cons.mpr (Or.inr (hxs x he))
    · refine ⟨xs,?_⟩
      intro x hx
      rcases List.mem_cons.mp hx with he | he
      · exact False.elim (h ⟨x,he⟩)
      · exact hxs x he

theorem fresh_avoid_image {f : X → Y} (hf : Function.Injective f)
    {P : X → Prop} (hP : Fresh P) (xs : List X) (ys : List Y) :
    ∃ x, P x ∧ x ∉ xs ∧ f x ∉ ys := by
  obtain ⟨zs,hzs⟩ := preimage_list hf ys
  obtain ⟨x,hx,hn⟩ := hP (xs ++ zs)
  refine ⟨x,hx,?_,?_⟩
  · intro h
    exact hn (List.mem_append.mpr (Or.inl h))
  · intro h
    exact hn (List.mem_append.mpr (Or.inr (hzs x h)))

end MLEST
