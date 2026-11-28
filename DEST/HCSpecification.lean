import DEST.HCSetCodes

set_option autoImplicit false

namespace DESTHC
open DESTReference

abbrev Reservoir := ↥D

def mem₂ (F : Carrier ≃ Reservoir) (x a : Carrier) : Prop := x ∈ (F a).val

/-- Original closed DEST extended by the first-membership induction scheme. -/
inductive AxiomTI : Sentence → Prop where
  | base {s : Sentence} : DESTOriginalClosed.Axiom s → AxiomTI s
  | ti {n : ℕ} (p : Formula (n+1)) : AxiomTI (setInduction p)

def SatisfiesTI (m r : Carrier → Carrier → Prop) : Prop :=
  ∀ s, AxiomTI s → s.eval m r Fin.elim0

def ConsistentTI : Prop := ¬ Derives AxiomTI (.bot : Sentence)

end DESTHC
