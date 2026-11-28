# Rank-frame continuation — partial, uncompiled

This is an incremental continuation of `DEST_UV_UP_UC2_PARTIAL_UNVERIFIED.zip`. The eight-axiom theory and the `RankFrame` interface are unchanged, as are the old challenge and Comparator configuration. The final theorem is still conditional on `RankFramesExist`. The new proofs are source-level Lean scripts, not elaborated or kernel-verified declarations.

## New modules

| File | Construction and principal theorem targets |
|---|---|
| `DEST/UniversalCollectionCountableHull.lean` | Countable coding of the reference syntax, construction of a countable witness hull over a countable seed, and the Tarski–Vaught proof `exists_countable_elementary`. The two ambient relations are arbitrary. |
| `DEST/UniversalCollectionReflection.lean` | Finite witness reflection for one fixed relation on `ZFSet`; actual limit rank stages above any starting rank (`arbitrarily_high`); well-ordered reflecting stage sequence and cap; `representative_in_smaller_rank`, the precise protected-representative reflection lemma. The finite query list includes the representative formula and its existential closure. |
| `DEST/UniversalCollectionShift.lean` | The original markers omega+n+1, low rank bound, shifted membership, explicit inverse for the first-extension map, extensionality, bounded representation, subset rank bounds, standard numeral structure, and an ordinary reflecting sequence for this fixed shifted relation (`reflecting_shifted_stages`). |
| `DEST/UniversalCollectionRefinement.lean` | Proper filter from nested nonempty supports; simultaneous Boolean decisions, natural-valued fiber decisions, and strict descent modulo the filter. `thin_descending` proves the reindexing inequality from an increasing enumeration of the support and its successor-index inverse. |
| `DEST/UniversalCollectionUltrapower.lean` | Quotient of selected internal functions by eventual equality; relation well-definedness; restricted Łoś induction for all reference formulas; elementary constant embedding; standard omega via normalization and constancy; descending stages in the same quotient; transfer of formulas at those stages. The combined local-resource theorem is `elementary_omega_descending`. |

The new files are imported by `UCSolution.lean`. The axiom-audit source now lists their principal lemmas. Existing Comparator targets are not changed: they are the older conditional targets, not the new rank construction in isolation.

## Exact remaining bridge

The new source separates actual constructions from inputs. In particular, `RefinementBasis` and `CounterSelection` are not theorems asserting the existence of the required internal function system. They remain local-resource inputs to the generic lemmas. The following work is still necessary.

1. Select a small ordinary ambient structure (the H_chi of the mathematical argument) containing the shifted hierarchy, cap, reflecting stage sequence of length omega_1, and all required local sets and maps. Use the new countable-hull theorem to obtain the countable elementary substructure M. Formalize the relevant set-theoretic resource assertions in its actual ambient language.
2. Realize `RefinementBasis` on M's ordinal indices below its internal omega_1. The admissible supports must be traces of **internally unbounded** sets. Prove the split, fiber and increasing-enumeration/reindexing fields using internal regularity of omega_1 and internal choice. Do not replace this by regularity of the externally countable index type. Its ordinary order is externally well-founded before the ultrapower, which is what the thinning proof uses.
3. Form the actual countable family F of traces of internal functions on those indices. Prove constant functions, countability, truth-set coding and enumeration, counterexample selection, normalization into the standard natural numbers, and closure under composition with the reflecting-stage map. This connects the generic quotient and Łoś proofs to the intended M. No externally arbitrary functions or subsets can silently be admitted to F or its Boolean algebra.
4. In the same quotient, extract X, its internal subset-code reservoir D, the ordinal order, cap, rank function, and shifted first membership. Express and transfer the finite local rank assertions. Verify every field of the unchanged `DESTUC.RankFrame` structure, including reservoir countability, bounded representation, reflection, natural-number structure, and the exact power-subset rank bound. This is the final missing assembly needed to prove `RankFramesExist`.
5. Only then derive `DESTUC.Consistent` without a rank-frame hypothesis. The arithmetized relative-consistency statement over ZF is a further formal metatheoretic endpoint; an ambient Lean model-existence theorem is not automatically that statement.

## Source-level checks and adversarial boundaries

* Frozen specification and baseline SHA-256 checks pass. No modification has been made to the eight axioms, the full-language induction scheme, or the requested UC2 and UP formulations.
* The original marker sequence has been preserved. The rank low bound is explicitly computed from the set of markers and omega; the proof requires only that the stages are above this bound.
* The filter is not declared countably complete. It decides only its enumerated internal events. Each support remains nonempty and refinements preserve all earlier requirements.
* The natural-number constancy lemma applies to the normalized selected functions, not every external map on the countable domain. Standard omega and ordinal descent are constructed in the same ambient quotient, not in two unrelated quotients.
* The reflection proof includes counterformulas under quantifiers, and proves reflection of the existential representative assertion as well as the representative assertion. The shifted relation is fixed before choosing the stages.
* The old cut and matching theorems still require the unchanged `RankFrame`; no hypothesis is hidden by renaming it or replacing its proof with a custom axiom.
* The new proof-source scan found no forbidden placeholder or custom axiom declaration. This is a lexical check only, not an axiom-dependency or elaboration result.

## Actual execution

See `RANK_FRAME_LOCAL_RUN.log`. The fresh pipeline terminated at `lean --version` (exit 127). Lean and Lake are not installed in this environment; the network probe of GitHub also failed DNS resolution (exit 6). No native compilation, new kernel pass, five-lock pass, seven-audit certification, or independent adversarial clearance is claimed. Uncompiled scripts may still require Lean elaboration/API repairs. The full-certification workflow remains intentionally blocked.

The repository is a research development, not a completed consistency certificate. Run the existing conditional pipeline with the pinned Lean/mathlib version after obtaining a working toolchain. The new lemmas need dedicated independent Comparator fixtures before they can be advertised as separately five-lock checked.
