import DEST.ReferenceLogic

set_option autoImplicit false
universe u

/-! Independent specification for the base DEST extension P₁. No model construction
    or categorical closure assumption is imported. -/
namespace DESTPairing
open DESTReference

def Pair {X : Type u} (m : X → X → Prop) (a b c : X) : Prop :=
  ∀ x, m x c ↔ x = a ∨ x = b

def Pairing {X : Type u} (m : X → X → Prop) : Prop :=
  ∀ a b, ∃ c, Pair m a b c

def Singleton {X : Type u} (m : X → X → Prop) (a s : X) : Prop :=
  ∀ x, m x s ↔ x = a

def OrderedPair {X : Type u} (m : X → X → Prop) (a b p : X) : Prop :=
  ∃ s t, Singleton m a s ∧ Pair m a b t ∧ Pair m s t p

def GraphRel {X : Type u} (m r : X → X → Prop) (g x y : X) : Prop :=
  ∃ p, r p g ∧ OrderedPair m x y p

/-- First-membership singletons and Kuratowski codes; second-membership
    domain, codomain and graph. This is NOT a purely second-membership graph. -/
def MixedSingletonBijection {X : Type u} (m r : X → X → Prop)
    (v i g : X) : Prop :=
  (∀ x, r x v) ∧
  (∀ y, r y i ↔ ∃ x, Singleton m x y) ∧
  (∀ p, r p g ↔ ∃ x y, Singleton m x y ∧ OrderedPair m x y p) ∧
  (∀ x y, GraphRel m r g x y ↔ Singleton m x y) ∧
  (∀ x, r x v → ∃! y, r y i ∧ GraphRel m r g x y) ∧
  (∀ y, r y i → ∃! x, r x v ∧ GraphRel m r g x y)

def pairF {n : ℕ} (a b c : Fin n) : Formula n :=
  .all (iffF (.mem1 0 c.succ) (disj (.eq 0 a.succ) (.eq 0 b.succ)))

def singletonF {n : ℕ} (a s : Fin n) : Formula n := pairF a a s

def orderedPairF {n : ℕ} (a b p : Fin n) : Formula n :=
  ex (ex (conj (singletonF a.succ.succ (Fin.succ 0))
    (conj (pairF a.succ.succ b.succ.succ 0)
      (pairF (Fin.succ 0) 0 p.succ.succ))))

def pairingSentence : Sentence :=
  .all (.all (ex (pairF (Fin.succ (Fin.succ 0)) (Fin.succ 0) 0)))

def singletonCollectionF : Formula 1 := ex (singletonF 0 (Fin.succ 0))

def singletonGraphF : Formula 1 :=
  ex (ex (conj (singletonF (Fin.succ 0) 0)
    (orderedPairF (Fin.succ 0) 0 (Fin.succ (Fin.succ 0)))))

def ExtendedAxiom (s : Sentence) : Prop :=
  DESTReference.Axiom s ∨ s = pairingSentence

def ExtendedSatisfies {X : Type u} (m r : X → X → Prop) : Prop :=
  ∀ s, ExtendedAxiom s → s.eval m r Fin.elim0

def ExtendedConsistent : Prop := ¬ Derives ExtendedAxiom (.bot : Sentence)

end DESTPairing
