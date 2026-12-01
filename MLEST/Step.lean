import MLEST.Frame

namespace MLEST
universe u
variable {A : Type u}

/-- Formula truth only depends on the membership symbols actually allowed. -/
theorem Formula.eval_congr {m m' : Membership A} {n : Nat}
    (h : ∀ i, 1 ≤ i → i < n → ∀ x y, m i x y ↔ m' i x y)
    (p : Formula A) (e : Nat → A) (hp : p.belowLevel n) :
    p.eval m e ↔ p.eval m' e := by
  induction p generalizing e with
  | eq a b => rfl
  | mem i a b => exact h i hp.1 hp.2 _ _
  | neg p ih => exact not_congr (ih e hp)
  | conj p q ihp ihq => exact and_congr (ihp e hp.1) (ihq e hp.2)
  | disj p q ihp ihq => exact or_congr (ihp e hp.1) (ihq e hp.2)
  | impl p q ihp ihq => exact imp_congr (ihp e hp.1) (ihq e hp.2)
  | iff p q ihp ihq => exact iff_congr (ihp e hp.1) (ihq e hp.2)
  | all i p ih => exact forall_congr' (fun a => ih (put e i a) hp)
  | ex i p ih => exact exists_congr (fun a => ih (put e i a) hp)

theorem Term.good_congr {P Q : A → Prop} (h : ∀ a, P a ↔ Q a) (t : Term A) :
    t.good P ↔ t.good Q := by
  cases t with
  | var _ => rfl
  | par a => exact h a

theorem Formula.good_congr {P Q : A → Prop} (h : ∀ a, P a ↔ Q a) (p : Formula A) :
    p.good P ↔ p.good Q := by
  induction p with
  | eq a b => exact and_congr (Term.good_congr h a) (Term.good_congr h b)
  | mem i a b => exact and_congr (Term.good_congr h a) (Term.good_congr h b)
  | neg p ih => exact ih
  | conj p q ihp ihq => exact and_congr ihp ihq
  | disj p q ihp ihq => exact and_congr ihp ihq
  | impl p q ihp ihq => exact and_congr ihp ihq
  | iff p q ihp ihq => exact and_congr ihp ihq
  | all i p ih => exact ih
  | ex i p ih => exact ih

def oldMap (m : Membership A) (n : Nat) : A → Set A :=
  fun a => {y | m (n-1) y a}

def DefFamily (m : Membership A) (n : Nat) : Set (Set A) :=
  {s | ∃ p : Formula A, p.belowLevel n ∧ ∀ y, p.sat m y ↔ y ∈ s}

def Protected (m : Membership A) (n : Nat) (pool : Set A) (s : Set A) : Prop :=
  ∃ p : Formula A, p.belowLevel n ∧ p.good (fun a => a ∈ pool) ∧
    ∀ y, p.sat m y ↔ y ∈ s

def update (m : Membership A) (n : Nat) (E : A → Set A) : Membership A :=
  fun i x y => if i = n then x ∈ E y else m i x y

@[simp] theorem update_same (m : Membership A) (n : Nat) (E : A → Set A) (x y : A) :
    update m n E n x y ↔ x ∈ E y := by simp [update]

theorem update_other (m : Membership A) (n i : Nat) (E : A → Set A) (h : i ≠ n) (x y : A) :
    update m n E i x y ↔ m i x y := by simp [update,h]

theorem update_lower (m : Membership A) (n : Nat) (E : A → Set A) :
    ∀ i, 1 ≤ i → i < n → ∀ x y, m i x y ↔ update m n E i x y := by
  intro i _ hi x y
  exact (update_other m n i E (by omega) x y).symm

theorem update_uniform {m : Membership A} {n : Nat} (hn : 2 ≤ n)
    (E : A → Set A) (a : A) :
    U (update m n E) n a ↔ E a = oldMap m n a := by
  have hne : n-1 ≠ n := by omega
  constructor
  · intro h
    apply Set.ext
    intro y
    have hh := h y
    exact (update_same m n E y a).symm.trans
      (hh.symm.trans (update_other m n (n-1) E hne y a))
  · intro h y
    exact (update_other m n (n-1) E hne y a).trans
      (show m (n-1) y a ↔ update m n E n y a from by
        rw [update_same, h]
        rfl)

/-- The genuine one-stage theorem. The model-theoretic existence of a frame
    is a separate obligation and is not asserted by this theorem. -/
theorem extend_at_level (m : Membership A) (n : Nat) (hn : 2 ≤ n)
    (pool : Set A)
    (F : Frame (oldMap m n) (DefFamily m n) (Protected m n pool) pool) :
    ∃ m' : Membership A, (∀ i, i < n → m' i = m i) ∧ AtLevel m' n := by
  classical
  obtain ⟨r⟩ := build_map F
  let m' := update m n r.E
  have hlow : ∀ i, 1 ≤ i → i < n → ∀ x y, m i x y ↔ m' i x y :=
    update_lower m n r.E
  have hpred : ∀ x y, m' (n-1) x y ↔ m (n-1) x y :=
    update_other m n (n-1) r.E (by omega)
  have hnew : ∀ x y, m' n x y ↔ x ∈ r.E y := update_same m n r.E
  have hU : ∀ a, U m' n a ↔ a ∈ pool :=
    fun a => (update_uniform hn r.E a).trans (r.fixed_iff a)
  have hs : ∀ (p : Formula A), p.belowLevel n → ∀ a, p.sat m a ↔ p.sat m' a := by
    intro p hp a
    exact Formula.eval_congr hlow p (fun _ => a) hp
  refine ⟨m',?_,⟨?_,?_,?_,?_,?_,?_⟩⟩
  · intro i hi
    funext x y
    exact propext (update_other m n i r.E (by omega) x y)
  · intro a b h
    apply r.injective
    apply Set.ext
    intro y
    exact (hnew y a).symm.trans ((h y).trans (hnew y b))
  · intro p hp
    let s : Set A := {y | p.sat m y}
    have hD : s ∈ DefFamily m n := ⟨p,hp,fun _ => Iff.rfl⟩
    have hR : s ∈ Set.range r.E := by rw [r.range_eq]; exact hD
    obtain ⟨a,ha⟩ := hR
    refine ⟨a,?_⟩
    intro y
    exact (hnew y a).trans (by rw [ha]; exact hs p hp y)
  · intro p hp hg a ha hnself
    have hP : Protected m n pool (r.E a) := by
      refine ⟨p,hp,(Formula.good_congr hU p).mp hg,?_⟩
      intro y
      exact (hs p hp y).trans ((ha y).symm.trans (hnew y a))
    exact (update_uniform hn r.E a).mpr
      (r.protected_ok a hP (fun h => hnself ((hnew a a).mpr h)))
  · obtain ⟨v,hv,he⟩ := F.universal
    refine ⟨v,?_,(hU v).mpr hv⟩
    intro y
    apply (hpred y v).mpr
    change y ∈ oldMap m n v
    rw [he]
    trivial
  · intro a ha
    obtain ⟨b,hb,he⟩ := F.power a ((hU a).mp ha)
    refine ⟨b,?_,(hU b).mpr hb⟩
    intro x
    constructor
    · intro hx y hy
      have hx' : x ∈ oldMap m n b := (hpred x b).mp hx
      rw [he] at hx'
      exact (hpred y a).mpr (hx' ((hpred y x).mp hy))
    · intro hx
      apply (hpred x b).mpr
      change x ∈ oldMap m n b
      rw [he]
      intro y hy
      exact (hpred y a).mp (hx y ((hpred y x).mpr hy))
  · intro a ha
    apply (update_uniform hn r.E a).mpr
    apply r.uc a
    intro y hy
    exact (hU y).mp (ha y ((hnew y a).mpr hy))

end MLEST
