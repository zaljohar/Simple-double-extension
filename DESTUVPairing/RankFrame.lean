import DESTUVPairing.Language

set_option autoImplicit false
set_option maxHeartbeats 0
namespace DESTUVPairing
universe u v

/-- A precise interface for the proposed reflecting-cut construction.
    These fields are proof obligations, not extra DEST axioms. In particular
    the existence of such a frame for every finite active set is not assumed
    by the final target. No well-foundedness of first membership is required. -/
structure RankFrame (X : Type u) (R : Type v) [LinearOrder R] (active : Set Formula) where
  m : X → X → Prop
  U : Set X
  C : Set R
  rank : X → R
  v : X
  num : Nat → X
  w : X
  countable : Countable X
  ext1 : ∀ a b, E m a = E m b → a = b
  v_in : v ∈ U
  v_all : ∀ x, m x v
  rank_cut : ∀ x, x ∈ U ↔ rank x ∈ C
  lower : ∀ {s t}, s ≤ t → t ∈ C → s ∈ C
  upper_gap : ∀ t, t ∉ C → ∃ s, s < t ∧ s ∉ C
  outside_fresh : ∀ l : List X, ∃ a, a ∉ U ∧ a ∉ l
  -- v is the sole exception to ordinary downward membership closure.
  low_members : ∀ a ∈ U, a ≠ v → ∀ x, m x a → x ∈ U
  subset_rank : ∀ a b, a ≠ v → b ≠ v → Sub m a b → rank a ≤ rank b
  -- Bounded Separation in the tagged rank universe, plus successor-closure
  -- of the lower cut. This is ONLY for first-language definable collections.
  rank_rep : ∀ S : Set X, Definable m S → ∀ t : R,
    (∀ x ∈ S, rank x ≤ t) → ∃ a, E m a = S ∧ (t ∈ C → a ∈ U)
  -- Least upper bound in the rank sort, for a bounded definable collection.
  rank_sup : ∀ S : Set X, Definable m S → ∀ t : R,
    (∀ x ∈ S, rank x ≤ t) → ∃ s : R,
      (∀ x ∈ S, rank x ≤ s) ∧ (∀ r : R, r < s → ∃ x ∈ S, r < rank x)
  -- The representative formula for each active first-language formula
  -- reflects below the cut whenever its free parameters are in U.
  protected_reflect : ∀ S : Set X, Protected m U active S → ∀ a,
    E m a = S → a ∈ U
  zero : Zero m (num 0)
  succ : ∀ n, Succ m (num n) (num (n+1))
  omega_exact : ∀ x, m x w ↔ ∃ n : Nat, num n = x

variable {X R : Type} [LinearOrder R] {active : Set Formula}
variable (h : RankFrame X R active)

theorem low_le_high {a : X} (ha : a ∈ h.U) {t : R} (ht : t ∉ h.C) : h.rank a ≤ t := by
  by_contra hn
  exact ht (h.lower (le_of_lt (lt_of_not_ge hn)) ((h.rank_cut a).mp ha))

/-- UC2's boundedness step: a definable collection of low objects has a low
    representative, even if its defining parameters are not low. -/
theorem uniform_collection (S : Set X) (hd : Definable h.m S) (hs : S ⊆ h.U) :
    Fixed h.m h.U S := by
  obtain ⟨b,hb,_⟩ := h.outside_fresh []
  have ht : h.rank b ∉ h.C := fun hc => hb ((h.rank_cut b).mpr hc)
  obtain ⟨s,hbound,hleast⟩ := h.rank_sup S hd (h.rank b) (fun x hx => low_le_high h (hs hx) ht)
  have hc : s ∈ h.C := by
    by_contra hn
    obtain ⟨t,hts,htc⟩ := h.upper_gap s hn
    obtain ⟨x,hx,hxt⟩ := hleast t hts
    exact (not_lt_of_ge (low_le_high h (hs hx) htc)) hxt
  obtain ⟨a,ha,hu⟩ := h.rank_rep S hd s hbound
  exact ⟨a,hu hc,ha⟩

private def listBound (f : X → R) (t : R) : List X → R
  | [] => t
  | a::l => max (f a) (listBound f t l)

private theorem base_le_listBound (f : X → R) (t : R) (l : List X) :
    t ≤ listBound f t l := by
  induction l with
  | nil => exact le_rfl
  | cons a l ih => exact le_trans ih (le_max_right _ _)

private theorem mem_le_listBound (f : X → R) (t : R) (l : List X) {x : X} (hx : x ∈ l) :
    f x ≤ listBound f t l := by
  induction l with
  | nil => simp at hx
  | cons a l ih =>
    rcases List.mem_cons.mp hx with e | e
    · subst x; exact le_max_left _ _
    · exact le_trans (ih e) (le_max_right _ _)

/-- Protected free extensions cannot have only finitely many outside points. -/
theorem protected_fresh (S : Set X) (hd : Definable h.m S)
    (hp : Protected h.m h.U active S) (hn : ¬ Fixed h.m h.U S) (l : List X) :
    ∃ x, x ∉ h.U ∧ x ∉ l ∧ x ∈ S := by
  classical
  by_contra H
  obtain ⟨b,hb,_⟩ := h.outside_fresh []
  have ht : h.rank b ∉ h.C := fun hc => hb ((h.rank_cut b).mpr hc)
  let t := listBound h.rank (h.rank b) l
  have hbound : ∀ x ∈ S, h.rank x ≤ t := by
    intro x hx
    by_cases hu : x ∈ h.U
    · exact le_trans (low_le_high h hu ht) (base_le_listBound h.rank (h.rank b) l)
    · have hl : x ∈ l := by
        by_contra he
        exact H ⟨x,hu,he,hx⟩
      exact mem_le_listBound h.rank (h.rank b) l hl
  obtain ⟨a,ha,_⟩ := h.rank_rep S hd t hbound
  exact hn ⟨a,h.protected_reflect S hp a ha,ha⟩

/-- The needed unrestricted pairing is derived from bounded representation;
    the coordinates can be outside U and may include the universal object. -/
theorem first_pairing : Pairing h.m := by
  intro a b
  obtain ⟨c,hc,_⟩ := h.rank_rep {a,b} (def_pair h.m a b) (max (h.rank a) (h.rank b)) (by
    intro x hx
    rcases (show x = a ∨ x = b by simpa using hx) with rfl | rfl
    · exact le_max_left _ _
    · exact le_max_right _ _)
  exact ⟨c,fun x => by
    change x ∈ E h.m c ↔ _
    rw [hc]
    simp⟩

theorem uniform_power (a : X) (ha : a ∈ h.U) :
    ∃ p ∈ h.U, ∀ x, h.m x p ↔ Sub h.m x a := by
  classical
  by_cases e : a = h.v
  · subst a
    exact ⟨h.v,h.v_in,fun x => ⟨fun _ y _ => h.v_all y,fun _ => h.v_all x⟩⟩
  · have hbound : ∀ x ∈ ({x | Sub h.m x a} : Set X), h.rank x ≤ h.rank a := by
      intro x hx
      have hxv : x ≠ h.v := by
        intro ex
        subst x
        have eq : E h.m a = E h.m h.v := by
          ext y
          exact ⟨fun _ => h.v_all y,fun hy => hx y hy⟩
        exact e (h.ext1 _ _ eq)
      exact h.subset_rank x a hxv e hx
    obtain ⟨p,hp,hu⟩ := h.rank_rep _ (def_subsets h.m a) (h.rank a) hbound
    exact ⟨p,hu ((h.rank_cut a).mp ha),fun x => by
      change x ∈ E h.m p ↔ Sub h.m x a
      rw [hp]
      rfl⟩

/-- An outside singleton extension is neither fixed nor protected. -/
theorem singleton_free (a : X) (ha : a ∉ h.U) : ¬ Fixed h.m h.U {a} := by
  rintro ⟨b,hb,he⟩
  have hne : b ≠ h.v := by
    intro e
    subst b
    obtain ⟨c,_,hc⟩ := h.outside_fresh [a]
    have hm : c ∈ E h.m h.v := h.v_all c
    rw [he] at hm
    exact hc (by simpa using hm)
  apply ha
  apply h.low_members b hb hne a
  change a ∈ E h.m b
  rw [he]; simp

theorem singleton_unprotected (a : X) (ha : a ∉ h.U) : ¬ Protected h.m h.U active {a} := by
  intro hp
  obtain ⟨b,hb,_⟩ := h.rank_rep {a} (def_singleton h.m a) (h.rank a) (by
    intro x hx
    have e : x = a := by simpa using hx
    subst x
    exact le_rfl)
  exact singleton_free h a ha ⟨b,h.protected_reflect _ hp b hb,hb⟩

-- Standard numerals are used only at finite-fragment model construction.
-- The eventual compactness model is NOT claimed to be externally standard.
theorem omega_ind : Ind h.m (h.num 0) h.w := by
  refine ⟨(h.omega_exact _).mpr ⟨0,rfl⟩, ?_⟩
  intro n hn
  obtain ⟨k,rfl⟩ := (h.omega_exact n).mp hn
  exact ⟨h.num (k+1), h.succ k, (h.omega_exact _).mpr ⟨k+1,rfl⟩⟩

theorem num_in_ind (a : X) (ha : Ind h.m (h.num 0) a) (n : Nat) : h.m (h.num n) a := by
  induction n with
  | zero => exact ha.1
  | succ n ih =>
    obtain ⟨s,hs,hm⟩ := ha.2 _ ih
    have e : s = h.num (n+1) := h.ext1 _ _ (by
      ext x; exact (hs x).trans ((h.succ n x).symm))
    simpa [e] using hm

theorem nat_exact (x : X) : NatPred h.m (h.num 0) x ↔ ∃ n : Nat, h.num n = x := by
  constructor
  · intro hx
    exact (h.omega_exact x).mp (hx h.w (omega_ind h))
  · rintro ⟨n,rfl⟩ a ha
    exact num_in_ind h a ha n

theorem full_induction (r : X → X → Prop) (p : Formula) (v : Nat → X) (z : X)
    (hz : Zero h.m z) (h0 : p.eval h.m r (upd v 0 z))
    (hs : ∀ n s, NatPred h.m z n → Succ h.m n s → p.eval h.m r (upd v 0 n) → p.eval h.m r (upd v 0 s)) :
    ∀ n, NatPred h.m z n → p.eval h.m r (upd v 0 n) := by
  have ez : z = h.num 0 := h.ext1 _ _ (by
    ext x
    exact ⟨fun hx => (hz x hx).elim, fun hx => (h.zero x hx).elim⟩)
  subst z
  intro n hn
  obtain ⟨k,rfl⟩ := (nat_exact h n).mp hn
  clear hn
  induction k with
  | zero => exact h0
  | succ k ih => exact hs _ _ ((nat_exact h _).mpr ⟨k,rfl⟩) (h.succ k) ih

end DESTUVPairing
