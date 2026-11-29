import DEST.OriginalClosedSpecification
import DEST.PairingSpecification

set_option autoImplicit false
universe u
namespace DESTUSPairing
open DESTReference

/-- First-extension subsethood of a uniform object forces uniformity. -/
def usSentence : Sentence :=
  .all (.all (.imp (uniformF (Fin.succ 0))
    (.imp (.all (.imp (.mem1 0 (Fin.succ 0))
      (.mem1 0 (Fin.succ (Fin.succ 0))))) (uniformF 0))))

/-- Exact original five axiom schemes, plus US and P₁. No Infinity or TI axiom
is added to this closed theory. -/
def Axiom (s : Sentence) : Prop :=
  DESTOriginalClosed.Axiom s ∨ s = usSentence ∨ s = DESTPairing.pairingSentence

def Satisfies {X : Type u} (m r : X → X → Prop) : Prop :=
  ∀ s, Axiom s → s.eval m r Fin.elim0

def Consistent : Prop := ¬ Derives Axiom (.bot : Sentence)

/-- One model of the exact extension, with the optional stronger TI property
and the actual internally represented mixed singleton bijection. -/
def ModelExists : Prop := ∃ (X : Type 1) (m r : X → X → Prop),
  Nonempty X ∧ Satisfies m r ∧ DESTOriginal.Original m r ∧
  DESTOriginal.SU1 m r ∧ DESTPairing.Pairing m ∧ DESTOriginal.TI1 m r ∧
  ∃ v i g, DESTPairing.MixedSingletonBijection m r v i g

end DESTUSPairing
