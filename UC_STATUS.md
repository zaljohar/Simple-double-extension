> **Continuation:** [RANK_FRAME_PROGRESS.md](RANK_FRAME_PROGRESS.md) describes the new formal reflection, countable hull, shift, refinement and restricted ultrapower sources. The statements below describing the original partial version are historical; `RankFramesExist` is still not discharged.

# New extension: incomplete formal development

Read `UC_MATHEMATICAL_PROOF.md` and `UC_SEMANTIC_AND_ADVERSARIAL_AUDIT.md` first. The original DEST source is retained from the supplied `DEST-Z2-Conditional-Kernel-Verified(1).zip` baseline; its earlier verification status applies only to that baseline. Historical checker logs are excluded from this new ZIP to prevent accidental reuse of old green results.

New Lean source:

- `DEST/UniversalCollectionSpecification.lean`: original five axioms + UV/UP/UC₂; exact closed theory and finite fragment.
- `DEST/UniversalCollectionMatching.lean`: countable back-and-forth with explicit F-range containment.
- `DEST/UniversalCollection.lean`: realization, standard induction, fragment model and finite support.
- `DEST/UniversalCollectionRankSpecification.lean`: rank-frame interface and `RankFramesExist` (unproved).
- `DEST/UniversalCollectionRank.lean`: cut lemmas, model of a fragment, conditional syntactic consistency.
- `DEST/UniversalCollectionCompactness.lean`: conditional full first-order model via mathlib compactness.
- `UCChallenge.lean` / `UCSolution.lean`: isolated conditional statement fixtures and solution. The fixture has intentional holes for Comparator only; it is not imported by the solution.
- `UCVerificationAudit.lean`, `uc-comparator.json`, `scripts/uc-five-lock.sh`: new targets and five-lock pipeline.

Actual local execution: `UC_LOCAL_RUN.log`. Frozen source checksums passed; the pipeline stopped at `lean --version` because `lean` is not installed. `lake` is also unavailable; a GitHub release download failed at DNS resolution. The new proof scripts have not been elaborated. None of the five checker passes or seven formal audit passes is claimed. Do not use the original project's green status as evidence for these new files.

Run `bash scripts/uc-five-lock.sh` in a trusted checkout with Lean 4.36.0, pinned mathlib, the bundled independent checkers and sandboxing. GitHub Actions has a separate conditional workflow and a full-certification job intentionally blocked until the rank-frame theorem is supplied. Even successful conditional checks do not establish the desired unconditional upper bound. The `PARTIAL_PASS.txt` marker is explicit about this.

The next substantive Lean task is the construction of the rank frames: formal finite reflection of the fixed shifted relation, a countable elementary substructure with the needed local resources, a refining ultrafilter and internal-function Łoś proof preserving omega, and verification that the resulting rank structure satisfies every field of RankFrame. A proof of `RankFramesExist` must be supplied, not declared as an axiom or treated as a standard external assumption.
