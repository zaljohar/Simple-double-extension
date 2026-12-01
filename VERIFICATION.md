# Original archive acceptance gates

See `verification/review.txt` for the corrected candidate’s build and checker results. The table below records the uploaded archive’s historical status.

The following checks are separate from the source's proposed proof statements.

| Item | Current status |
|---|---|
| Frozen Specification and Challenge hashes | Checked locally |
| Static scan for admitted-proof/axiom declarations | Checked locally |
| Lean 4.36.0 build | Not run: missing toolchain |
| Trust-zero final check | Not run |
| Transitive kernel axiom audit | Not run |
| Resolved Mathlib manifest | Not available |
| Five independent locks | Not run |
| Seven semantic audits | Not passed |

## Five locks

1. Comparator + Mathlib, with frozen theorem target and actual reference theory.
2. leanchecker-paranoid.
3. con-leche.
4. con-ron.
5. NanoDa + lean4lean.

Use the actual official checkers and the trusted comparator supplied by the verification workflow. This archive neither includes nor simulates them. The local status script returns failure rather than treating a missing checker as success.

## Seven semantic audits

S1 Language fidelity: check positive membership indices, auxiliary marker isolation, and lexical binding/capture avoidance.
S2 Axiom fidelity: compare every schema and sentence with the frozen specification, especially adjacent U and unrestricted UC.
S3 Schema completeness: check both directions of `reference_model_iff`, finite parameter recoding, and the reference syntax's coverage of all target formulas.
S4 Model integrity: check `enlarge_stage`, `advance`, and `limit_exists`, nonempty common carrier and absence of assumed existence premises.
S5 Induction fidelity: exact first-language restriction and original natural-number formula; no assumption of standardness after enlargement.
S6 Assumption/dependency audit: inspect kernel-generated axiom reports and pinned manifest, reject unapproved dependencies, admitted proofs or circular assumptions.
S7 Consistency bridge: independently check the deduction calculus, adequacy to ordinary first-order logic, and soundness from the reference model. Check syntactic non-derivability rather than only satisfiability.

All seven remain open for independent verification. Proof scripts have been added for the previously missing mathematical steps, but there is no claim of compilation or a certificate of acceptance. The formalization uses Mathlib's classical metatheory; it does not formalize ZFC's consistency predicate or its relative-consistency metatheorem inside ZFC itself.
