# Completion attempt: mathematical obligations and source changes

The original draft used `EnlargementObligation` and `LimitObligation` as hypotheses. The new source attempts proofs of both. Neither is declared as an axiom. The third obligation, syntactic consistency, has a separate proposed proof.

## Elementary enlargement

For a countably infinite finite-stage structure A, take its ultrapower B over a nonprincipal ultrafilter on the natural numbers. The diagonal copy of A is elementary. For any unary formula with parameters from B having infinitely many realizations, and any sequence c_j of points of B, pick points z_k realizing the formula and avoiding c_0,...,c_{k-1}. For each coordinate i let G(k,i) be the assertion that representatives satisfy the formula and the k inequalities at that coordinate. For each fixed k, G(k,i) holds on an ultrafilter-large set by Łoś. At coordinate i use the representative of z_k for the largest k <= i satisfying G(k,i), with an arbitrary default if none exists. The resulting ultrapower point realizes the formula and differs from every c_j, since each fixed k is eventually eligible. This proves the avoidance lemma without a saturation hypothesis.

Mark the diagonal by an auxiliary predicate (binary symbol 0, used on the diagonal). Choose a countable elementary substructure C of the marked B containing the diagonal. If an infinite subset of C is definable with any parameters from C in the original language, then for any finite list of points to avoid, its extension in B still has infinitely many points. By the avoidance lemma it has a realization outside the entire diagonal and the given finite list. This existential assertion uses the marker and therefore reflects into C. The elementary copy of A in C is the small set used in `EnlargementData`.

Finite definable sets with parameters in the diagonal lie in the diagonal: pull the defining formula back to A, enumerate its finitely many realizations there, and transfer the assertion that these exhaust the extension. Every finite subset of the diagonal has a preceding-level representative in the diagonal, by elementarity and the finite-set invariant. The common universal object lies there. These facts verify the `EnlargementData` fields used by the already written matching construction. The uniform pool consists of diagonal objects with externally finite or universal preceding extensions; unrestricted UC itself contains no finiteness condition.

## All-level model

Inductively construct finite-depth models using the enlargement and matching steps. Take their nonprincipal ultraproduct, indexing the model of depth i+1 by i. For each fixed axiom instance, all sufficiently large depths satisfy it. Łoś's theorem gives that instance in the ultraproduct. This argument applies to all comprehension and uniformity schemas, and to all first-language induction instances. The models need not form a nested tower.

## Syntactic consistency

The new reference translation uses the finite syntax of Mathlib first-order formulas and finite parameter labels. `reference_model_iff` attempts both directions of the semantic correspondence, including recoding finite lists of object parameters into natural-number labels. `Derives` is a separate finite-rule deduction relation with hypotheses, theory axioms, classical implication and falsity rules, fresh-variable universal introduction/elimination, and equality reflexivity/substitution. The soundness argument is an induction on derivations. The two final proposed theorems are unconditional in their statements. Independent validation that the reference calculus and syntax meet the user's intended verification standard remains required.

## Limitations

No Lean elaboration, kernel check, independent checker or verified axiom dependency report was possible here. The source candidate may contain API mismatches, missing imports, tactic failures, universe problems, or mathematical/formalization errors. The original mathematical proof has been supplemented rather than replaced. The exact official five-lock harness is not included; the provided scripts fail closed for unperformed audits. A source file with a theorem header and proof script is not evidence that Lean accepts that theorem.
