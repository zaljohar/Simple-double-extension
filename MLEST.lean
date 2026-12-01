import MLEST.Soundness

namespace MLEST

-- Retained only as a reusable intermediate lemma, not the final endpoint.
theorem model_exists_conditional_on_enlargement_limit
    (enlarge : EnlargementObligation) (limit : LimitObligation) : ModelExists :=
  model_exists_conditional Base.base_exists enlarge limit

end MLEST
