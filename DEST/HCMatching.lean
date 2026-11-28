import Mathlib.SetTheory.Cardinal.Arithmetic

set_option autoImplicit false
set_option maxHeartbeats 0

/-! Cardinal matching for the hereditarily countable construction.
The first countable block is assigned before the remaining bijection is made.
The final completion uses a restricted Cantor–Bernstein argument rather than
permuting the accidental fixed points of an arbitrary bijection. -/
namespace DESTHC
universe u
open Cardinal

/-- An injective choice of witnesses from uncountable sets, indexed by a
countable type. Each witness avoids the fixed countable set `U`. -/
theorem countableFresh {X P : Type u} [Countable P] (U : Set X)
    (hU : U.Countable) (E : P → Set X) (hE : ∀ p, ¬ (E p).Countable) :
    ∃ f : P → X, Function.Injective f ∧ ∀ p, f p ∈ E p ∧ f p ∉ U := by
  classical
  by_cases hP : Nonempty P
  · letI : Nonempty P := hP
    obtain ⟨e, he⟩ := exists_surjective_nat P
    have fresh (n : ℕ) (S : Set X) (hS : S.Countable) :
        ∃ x, x ∈ E (e n) ∧ x ∉ U ∧ x ∉ S := by
      by_contra hn
      apply hE (e n)
      apply (hU.union hS).mono
      intro x hx
      by_cases hu : x ∈ U
      · exact Or.inl hu
      · exact Or.inr (by by_contra hs; exact hn ⟨x,hx,hu,hs⟩)
    let step (n : ℕ) (S : Set X) : X :=
      if h : ∃ x, x ∈ E (e n) ∧ x ∉ U ∧ x ∉ S then Classical.choose h
      else Classical.choose (fresh 0 ∅ Set.countable_empty)
    let state : ℕ → Set X := Nat.rec ∅ (fun n S => insert (step n S) S)
    have hstate (n : ℕ) : (state n).Countable := by
      induction n with
      | zero => exact Set.countable_empty
      | succ n ih => exact ih.insert _
    let s (n : ℕ) := step n (state n)
    have hs (n : ℕ) : s n ∈ E (e n) ∧ s n ∉ U ∧ s n ∉ state n := by
      have h := fresh n (state n) (hstate n)
      simpa only [s, step, dif_pos h] using Classical.choose_spec h
    have inc : Monotone state := by
      apply monotone_nat_of_le_succ
      intro n x hx
      change x ∈ insert (s n) (state n)
      exact Or.inr hx
    have hsInj : Function.Injective s := by
      intro n m h
      by_contra hn
      rcases lt_or_gt_of_ne hn with hlt | hlt
      · have hmem : s n ∈ state (n+1) := by change s n ∈ insert (s n) (state n); simp
        exact (hs m).2.2 (h ▸ inc (Nat.succ_le_of_lt hlt) hmem)
      · have hmem : s m ∈ state (m+1) := by change s m ∈ insert (s m) (state m); simp
        exact (hs n).2.2 (h.symm ▸ inc (Nat.succ_le_of_lt hlt) hmem)
    let idx (p : P) := Classical.choose (he p)
    have hi (p : P) : e (idx p) = p := Classical.choose_spec (he p)
    refine ⟨fun p => s (idx p), ?_, ?_⟩
    · intro p q hp
      have h := congrArg e (hsInj hp)
      simpa only [hi] using h
    · intro p
      have h := hs (idx p)
      rw [hi] at h
      exact ⟨h.1,h.2.1⟩
  · let f : P → X := fun p => (hP ⟨p⟩).elim
    exact ⟨f, fun p _ _ => (hP ⟨p⟩).elim, fun p => (hP ⟨p⟩).elim⟩

/-- Cantor–Bernstein preserving a specified allowed-edge relation. -/
theorem allowedSB {X Y : Type u} (R : X → Y → Prop)
    (f : X → Y) (g : Y → X) (hf : Function.Injective f) (hg : Function.Injective g)
    (hF : ∀ x, R x (f x)) (hG : ∀ y, R (g y) y) :
    ∃ e : X ≃ Y, ∀ x, R x (e x) := by
  classical
  let S : Set X := {x | ∀ T : Set X,
    (∀ a, a ∉ Set.range g → a ∈ T) → (∀ a ∈ T, g (f a) ∈ T) → x ∈ T}
  have base (a : X) (ha : a ∉ Set.range g) : a ∈ S := by
    intro T hT _; exact hT a ha
  have close (a : X) (ha : a ∈ S) : g (f a) ∈ S := by
    intro T hT hc; exact hc a (ha T hT hc)
  have decomp (a : X) (ha : a ∈ S) : a ∉ Set.range g ∨ ∃ b ∈ S, g (f b) = a := by
    let T : Set X := {x | x ∉ Set.range g ∨ ∃ b ∈ S, g (f b) = x}
    have hT (x : X) (hx : x ∉ Set.range g) : x ∈ T := Or.inl hx
    have hsub (x : X) (hx : x ∈ T) : x ∈ S := by
      rcases hx with h | ⟨b,hb,rfl⟩
      · exact base x h
      · exact close b hb
    have hc (x : X) (hx : x ∈ T) : g (f x) ∈ T := Or.inr ⟨x,hsub x hx,rfl⟩
    exact ha T hT hc
  have pre (a : X) (ha : a ∉ S) : ∃ y, g y = a := by
    by_contra hn
    exact ha (base a hn)
  let h (a : X) : Y := if ha : a ∈ S then f a else Classical.choose (pre a ha)
  have pos (a : X) (ha : a ∈ S) : h a = f a := by simp [h,ha]
  have neg (a : X) (ha : a ∉ S) : g (h a) = a := by
    simpa only [h,dif_neg ha] using Classical.choose_spec (pre a ha)
  have bij : Function.Bijective h := by
    constructor
    · intro a b hab
      by_cases ha : a ∈ S <;> by_cases hb : b ∈ S
      · exact hf ((pos a ha).symm.trans (hab.trans (pos b hb)))
      · have he : g (f a) = b := by rw [← pos a ha,hab,neg b hb]
        exact (hb (he ▸ close a ha)).elim
      · have he : g (f b) = a := by rw [← pos b hb,← hab,neg a ha]
        exact (ha (he ▸ close b hb)).elim
      · exact (neg a ha).symm.trans ((congrArg g hab).trans (neg b hb))
    · intro y
      by_cases hy : g y ∈ S
      · rcases decomp (g y) hy with hn | ⟨a,ha,he⟩
        · exact (hn ⟨y,rfl⟩).elim
        · exact ⟨a,(pos a ha).trans (hg he)⟩
      · exact ⟨g y,hg (neg (g y) hy)⟩
  refine ⟨Equiv.ofBijective h bij,?_⟩
  intro a
  change R a (h a)
  by_cases ha : a ∈ S
  · rw [pos a ha]; exact hF a
  · have he := hG (h a)
    rw [neg a ha] at he
    exact he

/-- Removing a countable subset from an uncountable type preserves its
cardinality. -/
theorem card_compl {X : Type u} (hX : ¬ Countable X) (B : Set X)
    (hB : B.Countable) : Cardinal.mk ↥(Bᶜ) = Cardinal.mk X := by
  have hx : Cardinal.aleph0 < Cardinal.mk X := lt_of_not_ge (fun h => hX (Cardinal.mk_le_aleph0_iff.mp h))
  letI : Infinite X := Cardinal.aleph0_le_mk_iff.mp hx.le
  exact Cardinal.mk_compl_of_infinite B (lt_of_le_of_lt (Cardinal.mk_le_aleph0_iff.mpr hB) hx)

/-- Two disjoint candidate copies suffice to avoid any one forbidden target.
The forward injection is already allowed. -/
theorem finishMatching {X Y : Type u} (hX : ¬ Countable X)
    (hcard : Cardinal.mk X = Cardinal.mk Y) (f : X → Y)
    (hf : Function.Injective f) (bad : X → Y → Prop)
    (hF : ∀ x, ¬ bad x (f x))
    (uniqueBad : ∀ y x x', bad x y → bad x' y → x = x') :
    ∃ e : X ≃ Y, ∀ x, ¬ bad x (e x) := by
  classical
  have hx : Cardinal.aleph0 < Cardinal.mk X := lt_of_not_ge (fun h => hX (Cardinal.mk_le_aleph0_iff.mp h))
  letI : Infinite X := Cardinal.aleph0_le_mk_iff.mp hx.le
  obtain ⟨q⟩ := Cardinal.eq.mp hcard
  have hp : Cardinal.mk (X × X) = Cardinal.mk X := by
    rw [← Cardinal.mul_def,Cardinal.mul_eq_self hx.le]
  obtain ⟨j⟩ := Cardinal.eq.mp hp
  obtain ⟨a,b,hab⟩ := exists_pair_ne X
  let g (y : Y) : X := if bad (j (q.symm y,a)) y then j (q.symm y,b) else j (q.symm y,a)
  have hG (y : Y) : ¬ bad (g y) y := by
    by_cases hy : bad (j (q.symm y,a)) y
    · intro h
      have h' : bad (j (q.symm y,b)) y := by simpa only [g,if_pos hy] using h
      exact hab (congrArg Prod.snd (j.injective (uniqueBad y _ _ hy h')))
    · simpa only [g,if_neg hy] using hy
  have hg : Function.Injective g := by
    intro y z h
    have hh (w : Y) : (j.symm (g w)).1 = q.symm w := by
      by_cases hw : bad (j (q.symm w,a)) w <;> simp [g,hw]
    exact q.symm.injective ((hh y).symm.trans ((congrArg (fun x => (j.symm x).1) h).trans (hh z)))
  exact allowedSB (fun x y => ¬ bad x y) f g hf hg hF hG

end DESTHC
