# Adjacent MLEST + UV + UP + UC + L1 induction


**Status: corrected Lean candidate. See `verification/review.txt` for the results of the current review.**

The corrected candidate uses Lean 4.36.0 and a resolved Mathlib manifest. Its formal specification retains the original predicates and theorem statements, with the membership-language predicate renamed from `Formula.below` to `Formula.belowLevel` to avoid Lean's generated declaration. Explicit Mathlib imports replace the umbrella import.

## Frozen target

`Challenge.lean` matches the original checksum. The specification source has the name and import changes described above. `frozen.sha256` records the original archive checksums. The target uses one nonempty carrier, membership indices 1, 2, ..., separate extensionality, comprehension beginning at level 2 in the full preceding language, adjacent parameter-protected uniformity, UV, UP, unrestricted UC, and induction for the entire first-membership language with parameters. There is no new axiom or cardinality guard on UC. The natural-number formula and induction scheme are unchanged.

## New proof files

| File | Content |
|---|---|
| `MLEST/Reference.lean` | Translation into Mathlib first-order syntax and semantic correspondence for the schemas |
| `MLEST/Transfer.lean` | Reified finite-stage invariants and preservation under elementary embeddings |
| `MLEST/Countability.lean` | Countability of the formulas and definable subsets |
| `MLEST/Ultrapower.lean` | Łoś theorem interface and explicit countable avoidance in an ultrapower |
| `MLEST/Elementary.lean` | Elementary-copy and finite-representative lemmas |
| `MLEST/Enlargement.lean` | Attempts unconditional construction of the required enlargement data |
| `MLEST/Limit.lean` | Attempts all finite models and final ultraproduct |
| `MLEST/Soundness.lean` | Reference axiom codes, finite parameter recoding, model equivalence, classical deduction and soundness |
| `AuditFinal.lean` | Fixed-target type checks and transitive axiom reports |

The existing `Base`, `Matching`, `Frame`, `Step`, `Pool`, and `Assembly` files provide the other steps. Conditional intermediate lemmas remain reusable, but the proposed final endpoints have no enlargement or limit hypothesis:

```lean
theorem MLEST.exists_model : MLEST.ModelExists
theorem MLEST.reference_consistent : MLEST.ReferenceConsistent
```

`ReferenceConsistent` is defined as non-derivability of falsity in the included classical first-order deduction calculus, not model existence. The reference calculus and adequacy to the intended conventional first-order syntax require independent audit. The reference language has an auxiliary unused symbol at index 0 for the enlargement marker; target axiom codes never use it. This is a conservative language enlargement, not an object-theory axiom.

## Build and verification

Use Lean and Mathlib v4.36.0 and the included `lake-manifest.json`. From this directory run:

```sh
lake exe cache get Mathlib.ModelTheory.Satisfiability Mathlib.ModelTheory.Encoding \
  Mathlib.ModelTheory.Ultraproducts Mathlib.Order.Filter.Ultrafilter.Basic \
  Mathlib.Data.Set.Countable Mathlib.Data.Finset.Sort Mathlib.Tactic.DeriveCountable
lake build Challenge MLEST
lake env lean --trust=0 AuditPartial.lean
lake env lean --trust=0 AuditFinal.lean
```

The original verification scripts still apply the original frozen-file checksum. The local comparator run and reconstructed policy are documented below. The original lock script remains a status placeholder. The local semantic audit now has a separate runnable gate.

## Mathematical approach

See `MathematicalProof.md` and `CompletionNotes.md`. The new enlargement uses a marked ultrapower followed by a countable elementary hull; the limit uses an ultraproduct over increasing finite depths. This avoids any assumed coherent elementary chain of the expanded structures. The ambient mathematics is ordinary classical set-theoretic model theory. The formal theorem is a Lean/Mathlib model existence assertion, not a formalized metatheorem inside an axiomatization of ZFC itself.

No PASS marker is included. Static checks cannot establish elaboration, absence of kernel dependencies, or the correctness of the external verification workflow.

## Local semantic audits

Run `bash scripts/semantic-audit.sh` after resolving the dependencies.
The script reruns the build and Lean audits, validates the dependency and
source fingerprints, and writes `verification/semantic-verdict.tsv`.
See `verification/semantic-review.txt` for the rule-by-rule evidence and
`verification/semantic-logs/` for the machine output.

## Comparator record

See `verification/comparator/record.txt` for the comparison of
`MLEST.exists_model` against the separately built normalized reference.
The directory includes the policy, pinned export inputs, sandboxed attempt
and recorded fallback verdict.
