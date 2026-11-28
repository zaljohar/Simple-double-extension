# Semantic and adversarial audit — extension UC₂

This is a mathematical/source-level self-audit. It is not a kernel result and is not an independent audit by a second party. The old DEST proof's verification evidence does not transfer to these new declarations.

| Audit | Finding | Full verification status |
|---|---|---|
| S1: exact syntax and eight axioms | Original specification reused; added UV, UP and UC₂ with explicit closed formulas and realization lemmas. UP uses first-subsethood and second extension. No Infinity/TI/SU axioms added. | Source inspected; new realization lemmas uncompiled. |
| S2: no circularity / hypotheses | Countable matching retains all F-values in D; new rank-frame interface has explicit assumptions. RankFramesExist is not proved in Lean. | OPEN — substantive obligation. |
| S3: reflection and omega-standard ultrapower | Relation R fixed before stages; both existence and representative formulas reflected; internal functions/witness collection discussed in mathematical proof. | Mathematical argument supplied; OPEN in Lean. |
| S4: external cut | Descending cut collection, bounded rank representation, finite freshness, low-rank shift and universal exception specified. | Proof scripts supplied conditional on frame; uncompiled. |
| S5: matching and Uniformity | Alternation avoids exhausting eligible outside objects; range containment added. | Proof scripts supplied conditional on frame; uncompiled. |
| S6: induction, UP, UC₂ | All full-language induction instances retained; no well-foundedness assumption; UP handles v separately; UC₂ uses all internally coded subsets, not just protected extensions. | Proof scripts supplied; uncompiled. |
| S7: endpoint | Finite proof support and compactness scripts state conditional model and consistency. The arithmetized ZF-relative upper bound is not certified. | OPEN. |

Seven formal audits passed: **0/7 certified**. This does not mean seven mathematical failures; it means no formal pass evidence was generated.

## Adversarial cases tested by reasoning

1. **Could the universal object contradict Foundation?** Yes if Foundation or TI₁ were assumed. They are absent. The old NatFrame required WellFounded m and cannot be used. The new StandardNat does not require it.
2. **Does uniform V force uniformity of all its members?** No: UC₂ has the reverse direction. UP is not uniform subsethood; the powerset of V is V itself.
3. **Russell extension with no parameters.** The first-language Russell extension is protected. In the concrete shifted model all a except v are first-non-self-members. The extension H\{v} is unbounded in rank; it is not represented by G. Assigning it to one of its nonuniform members makes that representative second-self-membered, so the original Uniformity implication is not triggered.
4. **Unrestricted parameters for UC₂.** A collection with only uniform second-members may use arbitrary parameters. Therefore protection alone is insufficient. All F-values must be internally coded subsets of H and bounded collection in the cut must be established for all such values. The construction now explicitly addresses this.
5. **Is U itself in D?** If so the collection lemma would give its representative a∈U, hence a∈₁a; only v can self-belong, and v's trace is all H, not U. Thus U is external and cannot be admitted as a coded extension. Taking the entire external powerset of X would break this argument.
6. **Fresh choices could be exhausted by assigning infinitely many protected extensions first.** The actual construction starts with G[U] fixed and uses only finite partial matchings on the remaining domain and reservoir, alternating both directions. Never preassign infinitely many protected extensions outside U.
7. **Does reflection apply to the universal relation?** Not if membership is changed after reflecting ordinary formulas. Translate to a single class relation R defined first, then include both θ and ∃yθ in the finite reflection list. This fixes the omission in the earlier exposition.
8. **Countable compactness does not ensure standard omega.** The internal-function ultrapower needs an explicit proof that every internal natural-valued function is constant modulo the ultrafilter. The proof uses unbounded fibers in an internally regular ω₁. It does not assert an externally countably complete ultrafilter. The final compactness model need not be omega-standard.
9. **Łoś for restricted internal functions.** Ordinary unrestricted ultrapower wording is not sufficient. Verify coded truth sets and witness selections via H_χ's local Separation/Collection/Choice and elementarity. A full mechanization remains missing.
10. **Finite proof support versus uniform reflection.** No truth predicate for the whole set-theoretic universe is assumed. For a proposed standard finite derivation, use its particular finite formula list. An arithmetized uniform relative-consistency theorem would need its own precise metatheoretic formalization.
11. **Comparator can accept a theorem with an unproved premise.** The conditional endpoint is exactly `RankFramesExist → Consistent`; its proof may have only permitted Lean axioms yet not establish RankFramesExist. Conditional green results cannot be rebranded as a complete proof. The CI has a separate deliberately failing full-certification job until this boundary is discharged.

## Verdict

The mathematical construction has been expanded to address these objections, and no contradiction was found by the present source-level review. The main remaining work is genuine, not a cosmetic compiler repair: prove `DESTUC.RankFramesExist` (or an equivalent sufficient theorem) in Lean and audit its metatheory. Then compile every new module, run all five checkers, verify all seven semantic obligations, and obtain an independent adversarial review. Exact consistency strength is not addressed by this upper-bound construction.
