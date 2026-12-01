import Mathlib.ModelTheory.Satisfiability
import Mathlib.ModelTheory.Encoding
import Mathlib.ModelTheory.Ultraproducts
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Data.Set.Countable
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.DeriveCountable

/-! Frozen semantic target. 1-based membership indices; no level-1
comprehension; adjacent (not cumulative) agreement; full UC; L1 induction.
Literal parameters occur in finite first-order syntax. Named-variable
binding has its ordinary lexical semantics. Unary realization identifies
all otherwise unassigned free variables with the distinguished argument;
any ordinary unary formula with finite parameters can be written this way. -/

namespace MLEST
universe u
abbrev Membership (A : Type u) := Nat → A → A → Prop
variable {A : Type u}

def U (m : Membership A) (n : Nat) (a : A) : Prop :=
  ∀ y, m (n-1) y a ↔ m n y a

def Rep (m : Membership A) (i : Nat) (a : A) (P : A → Prop) : Prop :=
  ∀ y, m i y a ↔ P y

def Ext (m : Membership A) (i : Nat) : Prop :=
  ∀ a b, (∀ y, m i y a ↔ m i y b) → a = b

def Sub (m : Membership A) (i : Nat) (a b : A) : Prop :=
  ∀ y, m i y a → m i y b

def Zero (m : Membership A) (a : A) : Prop := ∀ y, ¬ m 1 y a

def Succ (m : Membership A) (a b : A) : Prop :=
  ∀ y, m 1 y b ↔ m 1 y a ∨ y = a

def Trans (m : Membership A) (a : A) : Prop :=
  ∀ x y, m 1 x y → m 1 y a → m 1 x a

def Ord (m : Membership A) (a : A) : Prop :=
  Trans m a ∧
  (∀ x, m 1 x a → Trans m x) ∧
  (∀ x, m 1 x a → ¬ m 1 x x) ∧
  (∀ x y, m 1 x a → m 1 y a → x = y ∨ m 1 x y ∨ m 1 y x) ∧
  (∀ s, Sub m 1 s a → (∃ x, m 1 x s) →
    ∃ x, m 1 x s ∧ ∀ y, m 1 y s → ¬ m 1 y x)

def NatObj (m : Membership A) (a : A) : Prop :=
  Ord m a ∧ (Zero m a ∨ ∃ b, Succ m b a) ∧
  (∀ x, m 1 x a → Zero m x ∨ ∃ b, Succ m b x)

inductive Term (A : Type u) where
  | var : Nat → Term A
  | par : A → Term A

def Term.eval (e : Nat → A) : Term A → A
  | .var i => e i
  | .par a => a

def Term.good (P : A → Prop) : Term A → Prop
  | .var _ => True
  | .par a => P a

def put (e : Nat → A) (i : Nat) (a : A) : Nat → A :=
  fun j => if j = i then a else e j

inductive Formula (A : Type u) where
  | eq : Term A → Term A → Formula A
  | mem : Nat → Term A → Term A → Formula A
  | neg : Formula A → Formula A
  | conj : Formula A → Formula A → Formula A
  | disj : Formula A → Formula A → Formula A
  | impl : Formula A → Formula A → Formula A
  | iff : Formula A → Formula A → Formula A
  | all : Nat → Formula A → Formula A
  | ex : Nat → Formula A → Formula A

def Formula.eval (m : Membership A) (e : Nat → A) : Formula A → Prop
  | .eq a b => a.eval e = b.eval e
  | .mem i a b => m i (a.eval e) (b.eval e)
  | .neg p => ¬ p.eval m e
  | .conj p q => p.eval m e ∧ q.eval m e
  | .disj p q => p.eval m e ∨ q.eval m e
  | .impl p q => p.eval m e → q.eval m e
  | .iff p q => p.eval m e ↔ q.eval m e
  | .all i p => ∀ a, p.eval m (put e i a)
  | .ex i p => ∃ a, p.eval m (put e i a)

def Formula.belowLevel (n : Nat) : Formula A → Prop
  | .eq _ _ => True
  | .mem i _ _ => 1 ≤ i ∧ i < n
  | .neg p => p.belowLevel n
  | .conj p q => p.belowLevel n ∧ q.belowLevel n
  | .disj p q => p.belowLevel n ∧ q.belowLevel n
  | .impl p q => p.belowLevel n ∧ q.belowLevel n
  | .iff p q => p.belowLevel n ∧ q.belowLevel n
  | .all _ p => p.belowLevel n
  | .ex _ p => p.belowLevel n

def Formula.good (P : A → Prop) : Formula A → Prop
  | .eq a b => a.good P ∧ b.good P
  | .mem _ a b => a.good P ∧ b.good P
  | .neg p => p.good P
  | .conj p q => p.good P ∧ q.good P
  | .disj p q => p.good P ∧ q.good P
  | .impl p q => p.good P ∧ q.good P
  | .iff p q => p.good P ∧ q.good P
  | .all _ p => p.good P
  | .ex _ p => p.good P

def Formula.sat (m : Membership A) (p : Formula A) (a : A) : Prop :=
  p.eval m (fun _ => a)

def CompAt (m : Membership A) (n : Nat) : Prop :=
  ∀ p : Formula A, p.belowLevel n → ∃ a, Rep m n a (p.sat m)

def UniformAt (m : Membership A) (n : Nat) : Prop :=
  ∀ p : Formula A, p.belowLevel n → p.good (U m n) →
    ∀ a, Rep m n a (p.sat m) → ¬ m n a a → U m n a

def UVAt (m : Membership A) (n : Nat) : Prop :=
  ∃ v, (∀ y, m (n-1) y v) ∧ U m n v

def UPAt (m : Membership A) (n : Nat) : Prop :=
  ∀ a, U m n a → ∃ b, Rep m (n-1) b (fun x => Sub m (n-1) x a) ∧ U m n b

def UCAt (m : Membership A) (n : Nat) : Prop :=
  ∀ a, (∀ y, m n y a → U m n y) → U m n a

def IndL1 (m : Membership A) : Prop :=
  ∀ p : Formula A, p.belowLevel 2 → ∀ z, Zero m z → p.sat m z →
    (∀ a b, NatObj m a → Succ m a b → p.sat m a → p.sat m b) →
    ∀ a, NatObj m a → p.sat m a

structure AtLevel (m : Membership A) (n : Nat) : Prop where
  ext : Ext m n
  comp : CompAt m n
  uniformity : UniformAt m n
  uv : UVAt m n
  up : UPAt m n
  uc : UCAt m n

structure Theory (m : Membership A) : Prop where
  ext1 : Ext m 1
  levels : ∀ n, 2 ≤ n → AtLevel m n
  induction : IndL1 m

/-- Same nonempty carrier for every membership. This is the frozen model target. -/
def ModelExists : Prop :=
  ∃ (A : Type) (_ : Nonempty A) (m : Membership A), Theory m

end MLEST
