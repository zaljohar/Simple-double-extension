import Mathlib.Tactic
import Mathlib.Tactic.DeriveCountable

set_option autoImplicit false
set_option maxHeartbeats 0
universe u
namespace DESTUVPairing

-- Named variables, with lexical binding and standard assignment semantics.
inductive Formula where
  | eq : Nat → Nat → Formula
  | mem : Nat → Nat → Formula
  | mem2 : Nat → Nat → Formula
  | bot : Formula
  | neg : Formula → Formula
  | and : Formula → Formula → Formula
  | or : Formula → Formula → Formula
  | imp : Formula → Formula → Formula
  | iff : Formula → Formula → Formula
  | all : Nat → Formula → Formula
  | ex : Nat → Formula → Formula
  deriving Countable

def Formula.firstOnly : Formula → Prop
  | .mem2 _ _ => False
  | .neg p | .all _ p | .ex _ p => p.firstOnly
  | .and p q | .or p q | .imp p q | .iff p q => p.firstOnly ∧ q.firstOnly
  | _ => True

def upd {X : Type u} (v : Nat → X) (i : Nat) (x : X) : Nat → X :=
  fun j => if j = i then x else v j

def Formula.eval {X : Type u} (m r : X → X → Prop) : Formula → (Nat → X) → Prop
  | .eq i j, v => v i = v j
  | .mem i j, v => m (v i) (v j)
  | .mem2 i j, v => r (v i) (v j)
  | .bot, _ => False
  | .neg p, v => ¬ p.eval m r v
  | .and p q, v => p.eval m r v ∧ q.eval m r v
  | .or p q, v => p.eval m r v ∨ q.eval m r v
  | .imp p q, v => p.eval m r v → q.eval m r v
  | .iff p q, v => p.eval m r v ↔ q.eval m r v
  | .all i p, v => ∀ x, p.eval m r (upd v i x)
  | .ex i p, v => ∃ x, p.eval m r (upd v i x)

variable {X : Type u}
def Uniform (m r : X → X → Prop) (a : X) : Prop := ∀ x, m x a ↔ r x a
def Sub (m : X → X → Prop) (a b : X) : Prop := ∀ x, m x a → m x b
def Trans (m : X → X → Prop) (a : X) : Prop := ∀ x y, m x y → m y a → m x a
def Zero (m : X → X → Prop) (z : X) : Prop := ∀ x, ¬ m x z
def Succ (m : X → X → Prop) (a b : X) : Prop := ∀ x, m x b ↔ m x a ∨ x = a
def Ind (m : X → X → Prop) (z a : X) : Prop := m z a ∧ ∀ n, m n a → ∃ s, Succ m n s ∧ m s a
def NatPred (m : X → X → Prop) (z n : X) : Prop := ∀ a, Ind m z a → m n a

def HU (m r : X → X → Prop) (a : X) : Prop :=
  Uniform m r a ∧ ∃ t, Trans m t ∧ (∀ x, m x t → Uniform m r x) ∧ Sub m a t

def UP (m r : X → X → Prop) : Prop := ∀ a, Uniform m r a →
  ∃ p, Uniform m r p ∧ ∀ x, m x p ↔ Sub m x a

-- Only a sufficient fragment of DEST is used: both extensionalities, the
-- first-language comprehension scheme, relational induction (B5), and UC2.
-- No full semantic separation or external induction is assumed.
structure Core (m r : X → X → Prop) : Prop where
  ext1 : ∀ a b, (∀ x, m x a ↔ m x b) → a = b
  ext2 : ∀ a b, (∀ x, r x a ↔ r x b) → a = b
  comp : ∀ (p : Formula), p.firstOnly → ∀ v : Nat → X,
    ∃ a, ∀ x, r x a ↔ p.eval m r (upd v 0 x)
  induction5 : ∀ (p : Formula) (v : Nat → X) (z : X), Zero m z →
    p.eval m r (upd v 0 z) →
    (∀ n s, NatPred m z n → Succ m n s → p.eval m r (upd v 0 n) → p.eval m r (upd v 0 s)) →
    ∀ n, NatPred m z n → p.eval m r (upd v 0 n)
  uc2 : ∀ a, (∀ x, r x a → Uniform m r x) → Uniform m r a

-- Free occurrences, with shadowing at named quantifiers.
def Formula.free (i : Nat) : Formula → Prop
  | .eq j k | .mem j k | .mem2 j k => i = j ∨ i = k
  | .bot => False
  | .neg p => p.free i
  | .and p q | .or p q | .imp p q | .iff p q => p.free i ∨ q.free i
  | .all j p | .ex j p => i ≠ j ∧ p.free i

def UniformityScheme (m r : X → X → Prop) : Prop :=
  ∀ (p : Formula), p.firstOnly → ∀ (v : Nat → X) (a : X),
    (∀ i, p.free i → i ≠ 0 → Uniform m r (v i)) →
    (∀ x, r x a ↔ p.eval m r (upd v 0 x)) → ¬ r a a → Uniform m r a

-- The full extended theory adds corrected uniformity, U(V), and UP.
def FullExtension (m r : X → X → Prop) : Prop :=
  Core m r ∧ UniformityScheme m r ∧ (∃ v, Uniform m r v ∧ ∀ x, m x v) ∧ UP m r


-- The exact extra axiom: arbitrary first-membership pairing, not uniform pairing.
def Pairing (m : X → X → Prop) : Prop :=
  ∀ a b, ∃ c, ∀ x, m x c ↔ x = a ∨ x = b

def Target (m r : X → X → Prop) : Prop := FullExtension m r ∧ Pairing m

-- Finite fragments restrict ONLY the uniformity scheme; all other axioms
-- (including every comprehension and every relational induction instance) hold.
def RestrictedUniformity (active : Set Formula) (m r : X → X → Prop) : Prop :=
  ∀ (p : Formula), p ∈ active → p.firstOnly → ∀ (v : Nat → X) (a : X),
    (∀ i, p.free i → i ≠ 0 → Uniform m r (v i)) →
    (∀ x, r x a ↔ p.eval m r (upd v 0 x)) → ¬ r a a → Uniform m r a

def Fragment (active : Set Formula) (m r : X → X → Prop) : Prop :=
  Core m r ∧ RestrictedUniformity active m r ∧
    (∃ v, Uniform m r v ∧ ∀ x, m x v) ∧ UP m r ∧ Pairing m

def ModelExists : Prop := ∃ (X : Type) (m r : X → X → Prop), Nonempty X ∧ Target m r

def FragmentExists (active : Set Formula) : Prop :=
  ∃ (X : Type) (m r : X → X → Prop), Nonempty X ∧ Fragment active m r

end DESTUVPairing
