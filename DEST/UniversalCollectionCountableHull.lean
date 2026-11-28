import DEST.UniversalCollectionRankSpecification
import Mathlib.Data.Countable.Basic
import Mathlib.Tactic.DeriveCountable

/-! Countable witness hull for the ambient two-relation language. This is
independent of the existing DEST-specific hull: the ambient relations can
be membership and ordinal comparison on a sufficiently large H_chi.
Finite resource assertions must later be encoded in that structure. -/
set_option autoImplicit false
set_option maxHeartbeats 0
universe u
namespace DESTUC
namespace RankConstruction
namespace CountableHull
open DESTReference DESTStrength

/-- Erase only the context indices; all atom indices and constructors are
retained. The resulting countable syntax is not used as a replacement for
well-scoped formulas in any satisfaction statement. -/
inductive Code where
  | bot
  | eq (i j : ℕ)
  | mem1 (i j : ℕ)
  | mem2 (i j : ℕ)
  | imp (p q : Code)
  | all (p : Code)
  deriving Countable

def encode : {n : ℕ} → Formula n → Code
  | _, .bot => .bot
  | _, .eq i j => .eq i.val j.val
  | _, .mem1 i j => .mem1 i.val j.val
  | _, .mem2 i j => .mem2 i.val j.val
  | _, .imp p q => .imp (encode p) (encode q)
  | _, .all p => .all (encode p)

theorem encode_injective {n : ℕ} : Function.Injective (@encode n) := by
  intro p
  induction p with
  | bot =>
    intro q h
    cases q <;> simp_all [encode]
  | eq i j =>
    intro q h
    cases q <;> simp_all [encode, Fin.ext_iff]
  | mem1 i j =>
    intro q h
    cases q <;> simp_all [encode, Fin.ext_iff]
  | mem2 i j =>
    intro q h
    cases q <;> simp_all [encode, Fin.ext_iff]
  | imp p q ihp ihq =>
    intro r h
    cases r <;> try exact Code.noConfusion h
    obtain ⟨hp, hq⟩ := Code.imp.inj h
    rw [ihp hp, ihq hq]
  | all p ih =>
    intro q h
    cases q <;> try exact Code.noConfusion h
    rw [ih (Code.all.inj h)]

local instance formula_countable (n : ℕ) : Countable (Formula n) :=
  Function.Injective.countable (f := @encode n) encode_injective

-- Dependent arity is retained in the family of queries.

variable {A : Type u} [Nonempty A] (m₁ m₂ : A → A → Prop)

noncomputable def select (P : A → Prop) : A := by
  classical
  exact if h : ∃ a, P a then Classical.choose h else Classical.choice ‹Nonempty A›

theorem select_spec {P : A → Prop} (h : ∃ a, P a) : P (select P) := by
  classical
  rw [select,dif_pos h]
  exact Classical.choose_spec h

noncomputable def step (S : Set A) : Set A :=
  S ∪ Set.range (fun t : (Σ q : Unary, Fin q.1 → ↥S) =>
    select (fun a => ¬ t.1.2.eval m₁ m₂ (push a (fun j => (t.2 j).val))))

theorem step_countable {S : Set A} (h : S.Countable) : (step m₁ m₂ S).Countable := by
  letI : Countable ↥S := h
  exact h.union (Set.countable_range _)

theorem subset_step (S : Set A) : S ⊆ step m₁ m₂ S := fun _ h => Or.inl h

noncomputable def stage (seed : Set A) : ℕ → Set A
  | 0 => seed
  | n+1 => step m₁ m₂ (stage seed n)

noncomputable def hull (seed : Set A) : Set A := ⋃ n, stage m₁ m₂ seed n

theorem stage_countable {seed : Set A} (hs : seed.Countable) (n : ℕ) :
    (stage m₁ m₂ seed n).Countable := by
  induction n with
  | zero => exact hs
  | succ n ih => exact step_countable m₁ m₂ ih

theorem hull_countable {seed : Set A} (hs : seed.Countable) : (hull m₁ m₂ seed).Countable :=
  Set.countable_iUnion (stage_countable m₁ m₂ hs)

theorem stage_mono (seed : Set A) {n k : ℕ} (h : n ≤ k) :
    stage m₁ m₂ seed n ⊆ stage m₁ m₂ seed k := by
  induction k with
  | zero =>
    have he : n = 0 := by omega
    subst n
    exact fun _ hx => hx
  | succ k ih =>
    by_cases hk : n ≤ k
    · exact fun _ hx => subset_step m₁ m₂ _ (ih hk hx)
    · have he : n = k+1 := by omega
      subst n
      exact fun _ hx => hx

theorem seed_in_hull (seed : Set A) : seed ⊆ hull m₁ m₂ seed :=
  fun _ hx => Set.mem_iUnion.mpr ⟨0,hx⟩

theorem tuple_stage (seed : Set A) {n : ℕ} (p : Fin n → A)
    (hp : ∀ j, p j ∈ hull m₁ m₂ seed) :
    ∃ k, ∀ j, p j ∈ stage m₁ m₂ seed k := by
  induction n with
  | zero => exact ⟨0,fun j => Fin.elim0 j⟩
  | succ n ih =>
    obtain ⟨k,hk⟩ := Set.mem_iUnion.mp (hp 0)
    obtain ⟨l,hl⟩ := ih (fun j => p j.succ) (fun j => hp j.succ)
    refine ⟨max k l,fun j => ?_⟩
    refine Fin.cases ?_ (fun i => ?_) j
    · exact stage_mono m₁ m₂ seed (le_max_left k l) hk
    · exact stage_mono m₁ m₂ seed (le_max_right k l) (hl i)

theorem counter_witness (seed : Set A) {n : ℕ} (p : Formula (n+1)) (v : Fin n → A)
    (hv : ∀ j, v j ∈ hull m₁ m₂ seed) (hex : ∃ a, ¬ p.eval m₁ m₂ (push a v)) :
    ∃ a ∈ hull m₁ m₂ seed, ¬ p.eval m₁ m₂ (push a v) := by
  obtain ⟨k,hk⟩ := tuple_stage m₁ m₂ seed v hv
  let a := select (fun a => ¬ p.eval m₁ m₂ (push a v))
  refine ⟨a,Set.mem_iUnion.mpr ⟨k+1,?_⟩,select_spec hex⟩
  change a ∈ step m₁ m₂ (stage m₁ m₂ seed k)
  right
  exact ⟨⟨⟨n,p⟩,fun j => ⟨v j,hk j⟩⟩,rfl⟩

def restriction (r : A → A → Prop) (S : Set A) (a b : ↥S) : Prop := r a.val b.val

theorem elementary (seed : Set A) {n : ℕ} (p : Formula n)
    (v : Fin n → ↥(hull m₁ m₂ seed)) :
    p.eval (restriction m₁ _) (restriction m₂ _) v ↔ p.eval m₁ m₂ (fun j => (v j).val) := by
  classical
  induction p with
  | bot => rfl
  | eq i j => simp only [Formula.eval,Subtype.ext_iff]
  | mem1 i j => rfl
  | mem2 i j => rfl
  | imp p q ihp ihq =>
    change (p.eval _ _ v → q.eval _ _ v) ↔ (p.eval m₁ m₂ _ → q.eval m₁ m₂ _)
    rw [ihp v,ihq v]
  | all p ih =>
    have henv (a : ↥(hull m₁ m₂ seed)) :
        (fun j => (push a v j).val) = push a.val (fun j => (v j).val) := by
      funext j
      refine Fin.cases ?_ (fun k => ?_) j <;> simp
    constructor
    · intro h a
      by_contra hn
      obtain ⟨b,hb,hbad⟩ := counter_witness m₁ m₂ seed p (fun j => (v j).val)
        (fun j => (v j).property) ⟨a,hn⟩
      let b' : ↥(hull m₁ m₂ seed) := ⟨b,hb⟩
      have ht := (ih (push b' v)).mp (h b')
      rw [henv] at ht
      exact hbad ht
    · intro h a
      apply (ih (push a v)).mpr
      rw [henv]
      exact h a.val

/-- Downward Löwenheim–Skolem for the exact reference syntax and a specified
countable seed. No elementarity hypothesis occurs in the conclusion. -/
theorem exists_countable_elementary (seed : Set A) (hs : seed.Countable) :
    ∃ M : Set A, M.Countable ∧ seed ⊆ M ∧
      ∀ {n : ℕ} (p : Formula n) (v : Fin n → ↥M),
        p.eval (restriction m₁ M) (restriction m₂ M) v ↔ p.eval m₁ m₂ (fun j => (v j).val) :=
  ⟨hull m₁ m₂ seed,hull_countable m₁ m₂ hs,seed_in_hull m₁ m₂ seed,elementary m₁ m₂ seed⟩

end CountableHull
end RankConstruction
end DESTUC
