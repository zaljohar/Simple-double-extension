import DEST.OriginalClosedSpecification
import DEST.StrengthSpecification

/-! Independent specification of the requested extension.  Only the original
five axioms plus UV, UP and UC₂ are present.  Power is a second extension
whose defining predicate uses first membership. -/
set_option autoImplicit false
universe u
namespace DESTUC
open DESTReference DESTStrength

abbrev UV {X : Type u} (m r : X → X → Prop) : Prop :=
  ∃ a, DESTOriginal.Uniform m r a ∧ ∀ y, r y a
abbrev UP {X : Type u} (m r : X → X → Prop) : Prop :=
  ∀ a, DESTOriginal.Uniform m r a → ∃ b, DESTOriginal.Uniform m r b ∧
    ∀ y, r y b ↔ DESTOriginal.Sub m y a
abbrev UC2 {X : Type u} (m r : X → X → Prop) : Prop :=
  ∀ a, (∀ y, r y a → DESTOriginal.Uniform m r y) → DESTOriginal.Uniform m r a

structure Theory {X : Type u} (m r : X → X → Prop) : Prop where
  base : DESTOriginal.Original m r
  uv : UV m r
  up : UP m r
  uc2 : UC2 m r

def subF {n : ℕ} (a b : Fin n) : Formula n :=
  .all (.imp (.mem1 0 a.succ) (.mem1 0 b.succ))
def uvSentence : Sentence := ex (conj (uniformF 0) (.all (.mem2 0 (Fin.succ 0))))
def upSentence : Sentence := .all (.imp (uniformF 0)
  (ex (conj (uniformF 0) (.all (iffF (.mem2 0 (Fin.succ 0))
    (subF 0 (Fin.succ (Fin.succ 0))))))))
def uc2Sentence : Sentence := .all (.imp
  (.all (.imp (.mem2 0 (Fin.succ 0)) (uniformF 0))) (uniformF 0))

inductive Axiom : Sentence → Prop where
  | base {s : Sentence} : DESTOriginalClosed.Axiom s → Axiom s
  | uv : Axiom uvSentence
  | up : Axiom upSentence
  | uc2 : Axiom uc2Sentence

def Satisfies {X : Type u} (m r : X → X → Prop) : Prop :=
  ∀ s, Axiom s → s.eval m r Fin.elim0

def Consistent : Prop := ¬ Derives Axiom (.bot : Sentence)
/-- Unlike DESTStrength.NatFrame, this frame has NO well-foundedness field.
A uniform universal object necessarily violates first-membership foundation. -/
structure StandardNat {X : Type u} (m : X → X → Prop) (num : ℕ → X) (w : X) : Prop where
  zero : DESTOriginal.Zero m (num 0)
  succ : ∀ n, DESTOriginal.Succ m (num n) (num (n+1))
  omega : ∀ a, m a w ↔ ∃ n, num n = a

/-- Finite list restricts only the two first-language schemes. Induction is
retained for all full-language formulas; UV, UP and UC₂ are never restricted. -/
inductive Fragment (qs : List Unary) : Sentence → Prop where
  | ext1 : Fragment qs (extensionality false)
  | ext2 : Fragment qs (extensionality true)
  | comp (q : Unary) : q ∈ qs → q.2.firstOnly → Fragment qs (comprehension q.2)
  | unif (q : Unary) : q ∈ qs → q.2.firstOnly → Fragment qs (DESTReference.uniformity q.2)
  | natInd {n : ℕ} (p : Formula (n+1)) : Fragment qs (DESTOriginalClosed.naturalInduction p)
  | uv : Fragment qs uvSentence
  | up : Fragment qs upSentence
  | uc2 : Fragment qs uc2Sentence

def FragmentSat {X : Type u} (m r : X → X → Prop) (qs : List Unary) : Prop :=
  ∀ s, DESTUC.Fragment qs s → s.eval m r Fin.elim0

/-- The three extra properties on the reservoir are stated separately from
old HullData. They are not consequences of the old HC construction. -/
structure CollectionData {X : Type u} (m : X → X → Prop) (U : Set X) (D : Set (Set X)) : Prop where
  universal : ∃ v, v ∈ U ∧ ∀ y, m y v
  power : ∀ a, a ∈ U → ∃ p, p ∈ U ∧ ∀ y, m y p ↔ DESTOriginal.Sub m y a
  collection : ∀ B ∈ D, B ⊆ U → ∃ a, a ∈ U ∧ Trace m a = B


end DESTUC
