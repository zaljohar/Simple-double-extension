import DESTUVPairing.Specification

set_option autoImplicit false
set_option maxHeartbeats 0
universe u
namespace DESTUVPairing
variable {X : Type u}

theorem eval_first_only (m r s : X → X → Prop) (p : Formula)
    (hp : p.firstOnly) (v : Nat → X) : p.eval m r v ↔ p.eval m s v := by
  induction p generalizing v with
  | eq i j => rfl
  | mem i j => rfl
  | mem2 i j => exact False.elim hp
  | bot => rfl
  | neg p ih => exact not_congr (ih hp v)
  | and p q ihp ihq => exact and_congr (ihp hp.1 v) (ihq hp.2 v)
  | or p q ihp ihq => exact or_congr (ihp hp.1 v) (ihq hp.2 v)
  | imp p q ihp ihq => exact imp_congr (ihp hp.1 v) (ihq hp.2 v)
  | iff p q ihp ihq => simp only [Formula.eval, ihp hp.1 v, ihq hp.2 v]
  | all i p ih => exact forall_congr' (fun x => ih hp (upd v i x))
  | ex i p ih => exact exists_congr (fun x => ih hp (upd v i x))

-- A finite syntactic bound on every variable index, free or bound.
def Formula.bound : Formula → Nat
  | .eq i j | .mem i j | .mem2 i j => max i j + 1
  | .bot => 0
  | .neg p => p.bound
  | .and p q | .or p q | .imp p q | .iff p q => max p.bound q.bound
  | .all i p | .ex i p => max (i+1) p.bound

theorem eval_bounded (m r : X → X → Prop) (p : Formula) (v w : Nat → X)
    (h : ∀ i, i < p.bound → v i = w i) : p.eval m r v ↔ p.eval m r w := by
  induction p generalizing v w with
  | eq i j =>
    have hi := h i (by simp [Formula.bound])
    have hj := h j (by simp [Formula.bound])
    simp [Formula.eval, hi, hj]
  | mem i j =>
    have hi := h i (by simp [Formula.bound])
    have hj := h j (by simp [Formula.bound])
    simp [Formula.eval, hi, hj]
  | mem2 i j =>
    have hi := h i (by simp [Formula.bound])
    have hj := h j (by simp [Formula.bound])
    simp [Formula.eval, hi, hj]
  | bot => rfl
  | neg p ih => exact not_congr (ih v w h)
  | and p q ihp ihq =>
    exact and_congr (ihp v w (fun i hi => h i (by simp [Formula.bound]; omega)))
      (ihq v w (fun i hi => h i (by simp [Formula.bound]; omega)))
  | or p q ihp ihq =>
    exact or_congr (ihp v w (fun i hi => h i (by simp [Formula.bound]; omega)))
      (ihq v w (fun i hi => h i (by simp [Formula.bound]; omega)))
  | imp p q ihp ihq =>
    exact imp_congr (ihp v w (fun i hi => h i (by simp [Formula.bound]; omega)))
      (ihq v w (fun i hi => h i (by simp [Formula.bound]; omega)))
  | iff p q ihp ihq =>
    have hp := ihp v w (fun i hi => h i (by simp [Formula.bound]; omega))
    have hq := ihq v w (fun i hi => h i (by simp [Formula.bound]; omega))
    simp only [Formula.eval, hp, hq]
  | all i p ih =>
    apply forall_congr'
    intro x
    apply ih
    intro j hj
    by_cases e : j = i
    · simp [upd, e]
    · simp [upd, e, h j (by simp [Formula.bound]; omega)]
  | ex i p ih =>
    apply exists_congr
    intro x
    apply ih
    intro j hj
    by_cases e : j = i
    · simp [upd, e]
    · simp [upd, e, h j (by simp [Formula.bound]; omega)]

theorem free_lt_bound (p : Formula) (j : Nat) (h : p.free j) : j < p.bound := by
  induction p with
  | eq a b | mem a b | mem2 a b =>
    rcases h with e | e <;> subst j <;> simp [Formula.bound]
  | bot => exact False.elim h
  | neg p ih => exact ih h
  | and p q hp hq | or p q hp hq | imp p q hp hq | iff p q hp hq =>
    rcases h with h | h
    · exact lt_of_lt_of_le (hp h) (le_max_left _ _)
    · exact lt_of_lt_of_le (hq h) (le_max_right _ _)
  | all k p ih | ex k p ih =>
    exact lt_of_lt_of_le (ih h.2) (le_max_right _ _)

-- Agreement on free variables suffices, even when quantifiers shadow names.
theorem eval_free (m r : X → X → Prop) (p : Formula) (v w : Nat → X)
    (h : ∀ i, p.free i → v i = w i) : p.eval m r v ↔ p.eval m r w := by
  induction p generalizing v w with
  | eq i j | mem i j | mem2 i j =>
    have hi := h i (Or.inl rfl)
    have hj := h j (Or.inr rfl)
    simp [Formula.eval, hi, hj]
  | bot => rfl
  | neg p ih => exact not_congr (ih v w h)
  | and p q ihp ihq =>
    exact and_congr (ihp v w (fun i hi => h i (Or.inl hi)))
      (ihq v w (fun i hi => h i (Or.inr hi)))
  | or p q ihp ihq =>
    exact or_congr (ihp v w (fun i hi => h i (Or.inl hi)))
      (ihq v w (fun i hi => h i (Or.inr hi)))
  | imp p q ihp ihq =>
    exact imp_congr (ihp v w (fun i hi => h i (Or.inl hi)))
      (ihq v w (fun i hi => h i (Or.inr hi)))
  | iff p q ihp ihq =>
    have hp := ihp v w (fun i hi => h i (Or.inl hi))
    have hq := ihq v w (fun i hi => h i (Or.inr hi))
    simp only [Formula.eval, hp, hq]
  | all i p ih | ex i p ih =>
    change (∀ j, (j ≠ i ∧ p.free j) → v j = w j) at h
    first | apply forall_congr' | apply exists_congr
    intro x
    apply ih
    intro j hj
    by_cases e : j = i
    · simp [upd, e]
    · simp [upd, e, h j ⟨e, hj⟩]

-- Only actual first-language predicates with arbitrary finite parameters.
def Extension (m : X → X → Prop) (p : Formula) (v : Nat → X) : Set X :=
  {x | p.eval m m (upd v 0 x)}
def Definable (m : X → X → Prop) (S : Set X) : Prop :=
  ∃ p : Formula, p.firstOnly ∧ ∃ v : Nat → X, Extension m p v = S

def Protected (m : X → X → Prop) (U : Set X) (active : Set Formula) (S : Set X) : Prop :=
  ∃ p : Formula, p ∈ active ∧ p.firstOnly ∧ ∃ v : Nat → X,
    (∀ i, p.free i → i ≠ 0 → v i ∈ U) ∧ Extension m p v = S

def E (m : X → X → Prop) (a : X) : Set X := {x | m x a}
def Fixed (m : X → X → Prop) (U : Set X) (S : Set X) : Prop :=
  ∃ a ∈ U, E m a = S

-- These are real first-order formulas, not unrestricted semantic comprehension.
theorem def_extension (m : X → X → Prop) (a : X) : Definable m (E m a) := by
  refine ⟨.mem 0 1, trivial, fun _ => a, ?_⟩
  ext x; simp [Extension, E, Formula.eval, upd]

theorem def_singleton (m : X → X → Prop) (a : X) : Definable m ({a} : Set X) := by
  refine ⟨.eq 0 1, trivial, fun _ => a, ?_⟩
  ext x; simp [Extension, Formula.eval, upd]

theorem def_pair (m : X → X → Prop) (a b : X) : Definable m ({a,b} : Set X) := by
  refine ⟨.or (.eq 0 1) (.eq 0 2), ⟨trivial,trivial⟩, fun i => if i = 1 then a else b, ?_⟩
  ext x; simp [Extension, Formula.eval, upd]

theorem def_subsets (m : X → X → Prop) (a : X) : Definable m {x | Sub m x a} := by
  refine ⟨.all 2 (.imp (.mem 2 0) (.mem 2 1)), ⟨trivial,trivial⟩, fun _ => a, ?_⟩
  ext x; simp [Extension, Formula.eval, upd, Sub]

-- Countability via finite prefixes; arbitrary total valuations do not enlarge
-- the family beyond countably many definable extensions.
theorem definable_countable (m : X → X → Prop) [Countable X] (d : X) :
    ({S : Set X | Definable m S} : Set (Set X)).Countable := by
  apply (Set.countable_range (fun t : Formula × List X =>
    Extension m t.1 (fun i => t.2[i]?.getD d))).mono
  intro S hS
  obtain ⟨p,hp,v,rfl⟩ := hS
  let l := (List.range p.bound).map v
  refine ⟨(p,l), ?_⟩
  ext x
  apply eval_bounded
  intro i hi
  by_cases e : i = 0
  · simp [upd,e]
  · have hl : l[i]? = some (v i) := by simp [l, hi]
    simp [upd,e,hl]
end DESTUVPairing
