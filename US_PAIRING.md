# DEST + US + unrestricted first-membership Pairing

The previous P1 archive is the base of this combined repository. All existing proof modules and seven Comparator statements are retained. The actual `RankCut`, `RankModel`, `Original`, `OriginalSpecification`, and `OriginalClosedSpecification` modules were imported unchanged from `DEST_Rank_Frames_V3_Verified(1).zip`. The relevant part of `OriginalClosed.lean` was copied into `USOriginalClosed.lean`, with its import narrowed to `DEST.Original`; unrelated arithmetic bridges are not included. The two models need not be the same model: the new US and P1 obligations must hold together on the rank carrier.

## Axioms and endpoint

`DESTUSPairing.Axiom` consists of the original five closed axiom schemes (two Extensionalities, first-language Comprehension, corrected Uniformity, relational natural induction), plus the closed US and first-membership Pairing sentences. Infinity is not an added axiom. TI is not an added axiom either, although the constructed model satisfies it. `DESTUSPairing.ModelExists` includes both the closed and semantic axiom formulations, nonemptiness, TI, and the mixed singleton bijection, all in one model.

## 1. Pairing in the existing rank hull

Use the original `DESTRank.M = DEST.hull DESTRank.Cut DEST.seed` and `DESTRank.U = DESTRank.Cut ∩ DESTRank.M`. Fix arbitrary `a,b : DESTRank.Carrier`; no uniformity assumption is made on either. In the ambient ZFSet structure the object `insert a.val (insert b.val ∅)` represents the first-language formula `y=a ∨ y=b`. In the existing hull, the `.rep` witness query realizes that extension on the same carrier. This is `DESTRank.rank_model_pairing`. No seed, cut, matching, or membership definition is changed.

## 2. Uniform subsethood in that same model

Use `DESTRank.exists_rank_model`. Its witness `r` has uniformity exactly on `DESTRank.U`. If a is uniform and b is a first-subset of a, the existing `subset_reflect` theorem shows ambient subsethood. Rank monotonicity (`cut_subset_closed`) places b in the cut, and b already lies in M. Hence b is uniform. `DESTRank.rank_original_SU_TI` repeats the final proof of the existing `exists_SU_TI_model`, retaining the exact carrier instead of existentially forgetting it. The first relation is inherited and externally well-founded, and the existing relational natural induction argument uses the standard omega of this particular model.

## 3. Mixed singleton bijection (internal)

With first-membership Pairing, every x has a unique first-membership singleton, and each pair x,y has a unique first-membership Kuratowski pair. Uniqueness uses first extensionality. Decoding follows by examining the first members of the Kuratowski code. The following are legitimate second-comprehension instances:

- V = {x : ⊥ → ⊥}_2.
- I = {s : ∃x ∀z (z ∈₁ s ↔ z=x)}_2.
- G = {p : ∃x,y (Singleton₁(x,y) ∧ OrderedPair₁(x,y,p))}_2.

These are actual scoped first-language formulas in `PairingSpecification.lean`, not comprehension for arbitrary Lean predicates. The graph relation is membership in G via the first-membership pair code. Its value at x is exactly the singleton of x. Totality and uniqueness follow from Pairing and first extensionality; injectivity follows from the singleton definition; surjectivity follows from the defining condition of I. `mixed_cantorian_original` establishes this in every model of the original DEST axioms plus P1, not only the constructed rank model. It does not establish pure second-membership strong Cantorianity.

## 4. Closed axiom satisfaction and consistency

`us_correct` interprets the closed US sentence. `satisfies_correct` bridges exactly the original closed theory plus US and P1 to its semantic axioms. `exists_US_pairing_model` combines them on the same rank carrier. `consistent_US_pairing` applies the existing proved first-order soundness theorem to rule out derivations of falsity in the declared calculus.

## 5. External ZF-relative argument

The finite-reflection proof for US in the supplied V3 `FOCUSED_PROOF.md` applies unchanged after adding P1: choose reflecting limit ordinals omega < alpha < beta, and a countable elementary substructure of `(V_beta, ∈, V_alpha)` containing omega and its numerals. V_beta satisfies unrestricted Pairing since beta is a limit ordinal. Elementarity transfers P1 to the carrier, regardless of which objects are uniform. The matching changes only second membership and thus preserves P1. The rest of the original finite-fragment US proof is unchanged. Compactness yields the external relative consistency implication over ZFC; for ZF use the same fixed-fragment argument in L, as in the original proof. This is a mathematical argument, not an arithmetized Con(ZF) implication in Lean.

## 6. Verification boundary

The package includes ten Comparator targets (seven old, three new) and the updated mandatory axiom audit and seven formal semantic receipts. The old proof modules and four original frozen specification modules are unchanged, as is PairingSpecification. Challenge and comparator configuration were extended, and their new checksums recorded; new original and US specifications are also frozen. The solution passes the axiom audit using the three permitted Lean axioms. The separate evidence ZIP contains the build and checker logs, verdicts, and proof exports. Categorical closure/topos/NNO proofs are outside this particular package. This package also does not add UV, UP, or UC2.
