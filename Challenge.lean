import MLEST.Specification

/-! Frozen statement fixture, not imported by the proof modules.
The final solution must prove this exact proposition without hypotheses. -/
namespace MLEST

def ReferenceModelTarget : Prop := ModelExists

end MLEST
