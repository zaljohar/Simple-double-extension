# DEST + UV + UP + UC₂ rank-frame verification

The repaired V3 source passed a clean build in Lean 4.36.0 with `--trust=0` on 28 November 2026. All five locks and seven formal semantic audits passed. Comparator matched all 12 theorems against the uploaded statement fixtures. The 70 declaration audits found only `propext`, `Classical.choice`, and `Quot.sound` as transitive axiom dependencies.

## Theorems

- `DESTUC.rankFramesExist` constructs a countable rank frame for every finite list of unary formulas.
- `DESTUC.model_UV_UP_UC2` gives a single nonempty carrier with two membership relations satisfying the original DEST axioms and UV, UP, and UC₂ simultaneously.
- `DESTUC.consistent_UV_UP_UC2` proves that falsity is underivable from the closed axioms in the reference calculus.

The model and consistency theorems use the proved rank-frame existence theorem without a rank-frame hypothesis. These are results in Lean's classical foundations. Standard omega is proved for the fragment models used in the compactness argument. An arithmetized relative-consistency implication over ZF and an exact consistency-strength classification fall outside these endpoints.

## Semantic review

| Audit | Result | Source review |
|---|---|---|
| S1. Fixed specification | PASS | The original and UC specifications and the 12-target fixtures match the uploaded bytes. Uniformity compares the two relations. UP defines its second extension using first-membership subsethood. UC₂ applies to an arbitrary object via its second extension. |
| S2. Ordinary base and reflection | PASS | The ordinary carrier is a rank segment with shifted first membership. Its limit cap and lower stages reflect the finite counterwitness queries for the representation formulas and their existential closures, using the same ambient relation. |
| S3. Closure and support refinement | PASS | The countable hull closes the seed under the declared finitary operations. Each step stabilizes one natural-valued test on an uncountable fiber and refines to a successor image with strict descent. The ultrafilter extends the proper filter of nested nonempty supports. |
| S4. Quotient and Łoś transfer | PASS | Both carriers are quotients of natural-number codes by equality modulo that ultrafilter. The transfer induction handles both relations and quantification, including the selected counterwitness needed when pointwise universal truth fails. A finite intersection places all parameter rank tests on the same large set. |
| S5. Frame and reservoir | PASS | All rank-frame fields hold on the same quotient. The range of selected extension traces supplies the countable reservoir. Selected witnesses transfer the rank bounds and representation properties. The rank cut supplies uniformity, and the matching step realizes the fragment axioms on the same carrier. |
| S6. Standard omega and induction | PASS | A quotient member of omega has a stabilized numeral index on a large support and equals the corresponding constant numeral. Zero and successor transfer, and standard induction applies to predicates arising from full-language formulas with arbitrary parameters. |
| S7. Model and consistency endpoints | PASS | Fragment models satisfy the directed finite-list system used in compactness. For syntactic consistency, every purported derivation of falsity uses finitely many schemes and is excluded by soundness for the corresponding fragment model. The two original endpoint types match Comparator. |

## Repairs and reproduction

The uploaded ZIP failed its first native build. The repairs concern evaluation of a bound variable in UP, dependent syntax encodings and operation arities, explicit order and quotient instances, and the proof scripts for selected witnesses and omega. The fixed specification files and both statement fixtures are covered by the source integrity checks. The original upload checksum and failed build log accompany the successful replay evidence.

```sh
lake exe cache get
lake build UCFullSolution UCFullChallenge
bash scripts/uc-full-five-lock.sh
```

The V3 workflow uses the pinned Lean and Mathlib revisions and the bundled checkers. The evidence includes the native build, both theorem exports, the six Comparator kernel verdicts, the four direct replay stages, and the seven formal audit receipts. The default Bubblewrap invocation failed on this runner's loopback setup. Comparator passed in Bubblewrap inside a fresh outer network namespace. Earlier version reports describe the source snapshots identified in those reports.
