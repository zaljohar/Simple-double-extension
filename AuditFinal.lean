import MLEST
import Challenge

-- Both fixed model target and the distinct syntactic endpoint must elaborate.
example : MLEST.ReferenceModelTarget := MLEST.exists_model
example : MLEST.ReferenceConsistent := MLEST.reference_consistent
#check MLEST.Reference.enlarge_stage
#check MLEST.Reference.limit_exists
#check MLEST.Reference.reference_model_iff
#check MLEST.Reference.derives_sound
#print axioms MLEST.exists_model
#print axioms MLEST.Reference.enlarge_stage
#print axioms MLEST.Reference.limit_exists
#print axioms MLEST.Reference.reference_model_iff
#print axioms MLEST.Reference.derives_sound
#print axioms MLEST.reference_consistent
