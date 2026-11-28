# Double Extension Set Theory: the hereditarily countable model

**Verification status.** The corrected sources passed the Lean 4.36.0 build at trust level zero, all five verification locks, and semantic audits S1–S7. The solution exports depend on the Lean axioms `propext`, `Classical.choice`, and `Quot.sound`.

This standalone project implements the direct ZFC construction of a model of original DEST + TI₁, with every variable ranging over the hereditarily countable sets. It contains the theory itself, both the first-order syntax and the semantic and closed-sentence specifications, plus an explicit classical proof calculus and soundness. It does not import the old DEST model construction, its elementary hulls, the finite-reflection proof, or its consistency-strength endpoints. The inherited theory/logic files are copied from the supplied DEST-Z2-Conditional-Kernel-Verified archive; the five `HC*.lean` files are new.

## 1. The theory

The language has equality and two binary relations, ∈₁ and ∈₂. Write

- `U(a)` for ∀x (x ∈₁ a ↔ x ∈₂ a).
- `Z(z)` for ∀x ¬(x ∈₁ z).
- `S(a,b)` for ∀x (x ∈₁ b ↔ (x=a ∨ x ∈₁ a)).
- `Ind(z,t)` for z ∈₁ t ∧ ∀a ∈₁ t ∃b ∈₁ t S(a,b).
- `N_z(a)` for ∀t (Ind(z,t) → a ∈₁ t).

The original axioms are:

1. **First Extensionality:** ∀a,b ((∀x (x ∈₁ a ↔ x ∈₁ b)) → a=b).
2. **Second Extensionality:** the analogous axiom for ∈₂.
3. **Comprehension scheme:** for each first-language formula φ(x,p), with finitely many arbitrary free parameters p, ∀p ∃a ∀x (x ∈₂ a ↔ φ(x,p)). Uniqueness follows from second extensionality.
4. **Uniformity scheme:** for each such φ, if all parameters p are uniform, a has second extension φ, and a is not a second-member of itself, then U(a).
5. **Natural-number induction scheme:** for each full-language formula ψ(a,p), with arbitrary parameters, if Z(z), ψ(z,p), and ∀a,b ((N_z(a) ∧ S(a,b) ∧ ψ(a,p)) → ψ(b,p)), then ∀a (N_z(a) → ψ(a,p)).

There is no Infinity axiom, no uniform subsethood axiom, and no universal-uniformity axiom. The strengthened theory also has:

6. **TI₁ (first-membership set induction):** for every full-language formula ψ(a,p), if ∀a ((∀y ∈₁ a ψ(y,p)) → ψ(a,p)), then ∀a ψ(a,p).

The formal specification is `DEST/OriginalSpecification.lean` (`DESTOriginal.Original`, `DESTOriginal.TI1`), and the original closed axioms are in `DEST/OriginalClosedSpecification.lean` (`DESTOriginalClosed.Axiom`). `DESTHC.AxiomTI` adds only TI₁ to those original closed axioms.

## 2. Mathematical proof

In ZFC take H = H_{ω₁}. Each countable subset of H is an element of H. The domain H itself is uncountable: otherwise it would contain itself. Define U₀ = ω ∪ {ω}, U_{n+1} = dcl^H(U_n), and U = ⋃ₙ Uₙ. The hull is countable, contains the numerals and ω, and is closed under unique first-language definability with its own parameters. It is itself an HC set.

Let D be all first-language definable subsets of H with arbitrary finite parameters from H. This is a set, by the definable satisfaction relation for the set-sized structure H and Separation (or Replacement on formula/parameter codes). Its cardinality equals |H|: the code family has size |H|, and a ↦ {x ∈ H : x ∈ a} is injective into D by transitivity. Protected extensions (those definable from U) form a countable family.

For a protected E that has a first representative a, the formula ∀x(x ∈ a ↔ φ(x,p)) uniquely defines a from the same parameters, so a ∈ U. If E has no first representative, it is uncountable, by closure of H under countable subsets. Select distinct representatives r(E) ∈ E\U for those protected extensions, by countable recursion. Thus all protected extensions are assigned injectively to a countable domain block B, containing U.

Complete the assignment on the remaining objects and extensions, whose cardinalities are still |H|. This implementation uses the following equivalent method instead of the original prose's fixed-point permutation. The injection from the unassigned objects to the unassigned extensions is a ↦ {a}; these singletons are unprotected, and {a} cannot be a's first extension by Foundation. In the reverse direction use the equality of cardinals and |X×X|=|X| for the remaining object set X. For each remaining extension choose between two disjoint candidates in X; at most one is forbidden by first extensionality. Restricted Cantor–Bernstein produces a bijection using only these allowed edges. Thus the completed F has F(a)=a (as extensions) exactly on U, and every protected extension whose representative is outside U contains its representative.

Define x ∈₁ a iff x ∈ a, and x ∈₂ a iff x ∈ F(a). First extensionality follows from transitivity, second from injectivity of F, comprehension from its surjectivity. For uniformity, a protected extension either has a uniform first representative or its chosen representative is a second-member of itself. Ordinary natural numbers and ω supply relational natural-number induction, for both-language formulas. First membership is well-founded, proving TI₁.

Since the construction is a ZFC theorem, carrying it out inside the constructible universe L gives the ordinary external relative consistency implication Con(ZF) ⇒ Con(DEST + TI₁). The Lean endpoint proves model existence and no derivation of falsity in the declared DEST calculus in Lean's classical metatheory. It does not separately formalize an arithmetized proof-theoretic reduction from ZF, or a formal construction of L inside an arbitrary model of ZF. No exact Z₂ consistency-strength claim is made in this project.

## 3. Source map and endpoints

| File | Role |
|---|---|
| `DEST/ReferenceTheory.lean` | Actual indexed formula syntax, evaluation, closed formulas. |
| `DEST/ReferenceLogic.lean` | Classical first-order proof calculus with equality and soundness. |
| `DEST/OriginalSpecification.lean` | Exact semantic DEST and TI₁ schemes. |
| `DEST/OriginalClosedSpecification.lean` | Exact original closed-sentence axioms. |
| `DEST/HCDomain.lean` | HC domain, transitivity, countable extension closure, uncountability, natural numbers. |
| `DEST/HCDefinitions.lean` | U stages, unique definability closure, D, protected countability and cardinality. |
| `DEST/HCSetCodes.lean` | Pointed countable membership graph coding, smallness, actual ambient ZFSet representatives Hset, Uset and Dset. |
| `DEST/HCMatching.lean` | Countable protected assignment, cardinal complements and restricted Cantor–Bernstein. |
| `DEST/HCSpecification.lean` | Second membership and the closed theory with first-membership induction. |
| `DEST/HCModel.lean` | F, both memberships, all axioms and syntactic consistency. |
| `VerificationAudit.lean` | One model satisfying both presentations of the theory, actual set codes, and axiom reports. |

Main endpoints (namespace `DESTHC`):

- `countable_ext`, `H_uncountable`, `U_countable`, `U_unique`, `D_card`.
- `Hset`, `mem_Hset`, `Uset_H`, `Dset`, `mem_Dset` (actual ambient set codes).
- `extension_assignment` (a genuine equivalence `Carrier ≃ Reservoir`, including fixed-point and protected self-membership rules).
- `HC_model` (a model of original DEST + TI₁ on this exact carrier).
- `HC_satisfiesTI` (closed-sentence satisfaction).
- `HC_consistentTI` (no derivation of falsity in the declared calculus).

`HCDefinitions` uses the existing countable raw first-language syntax with a false totalization of out-of-range atoms. Each such finite code is equivalent to a well-scoped first-order formula (replace out-of-scope atoms by falsity); every actual indexed formula is covered by the supplied syntax translation. `repCode` explicitly constructs the unique first-representative formula using capture-avoiding renaming. No arbitrary Lean predicate is substituted for first-language comprehension. The ordinary well-foundedness and natural induction arguments are stronger than their schema instances.

## 4. Build and audit

The project pins Lean 4.36.0 and mathlib commit `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. On Linux with the pinned toolchain, Git, Python 3, and Bubblewrap, run

```bash
lake exe cache get
bash scripts/five-lock.sh
```

The full run records its verdicts, axiom audit, and proof exports in `five-lock-evidence/`. The GitHub Actions workflow runs the native build and endpoint check using `scripts/verify.sh`.

The Comparator fixture `Challenge.lean` contains expected statements with placeholder bodies. The proof target `Solution.lean` imports only the audited Lean development. Comparator compares ten theorem statements from the uploaded HC proof and two audit statements covering the common model and its ambient set codes. The specification hashes also freeze the first-order language and axioms.

The run retried Bubblewrap inside a separately created private network namespace because the workspace blocked its loopback setup. The replay kept Comparator's filesystem and process isolation. Each direct replay then checked the same solution export.

The uploaded proof needed Lean elaboration repairs in cardinal monotonicity, the well-founded induction motive, the subtype projection, and the dependent conditional in the assignment. The main conclusions are a model of original DEST with first-membership induction on the full hereditarily countable carrier and syntactic consistency in the declared calculus.
