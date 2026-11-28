# Direct selected-function rank frames

## Scope

The three V3 modules prove `DESTUC.rankFramesExist : RankFramesExist` using a restricted ultrapower of a reflecting rank hierarchy. This note describes the argument formalized in the V3 source. The verification results and exact scope are recorded in [RANK_FRAME_V3_STATUS.md](RANK_FRAME_V3_STATUS.md).

## 1. Ordinary base

For a finite list of unary first-language formulas, use finite reflection for their translations into the definable shifted relation R. Include the first-extension representative formulas and their existential closures. Choose a strictly increasing sequence of reflecting rank stages indexed by a well-order of I = P(N), and a limit cap above them that reflects the same formulas. All stages are above the low bound for the markers. The base object carrier is the rank segment below the cap. First membership is ordinary membership except for the marker shift, with the first marker universal. Every subset of the carrier bounded below the cap is represented by a first extension, with representative rank bounded by the maximum of the bound and the low marker bound. Every powerset extension of a nonuniversal object has the same sort of bound. The universal object and standard natural numbers have the expected extensions. The ordinary base also has full external powerset as its extension sort; no assertion that the entire powerset is contained in the object carrier is made.

## 2. Countable selected functions

Use a workspace consisting of an object-valued map, rank-valued map, extension-valued map, support subset of I, and index-valued map. Close countably many seed workspaces under a countable family of finitary operations. The closure is the union of its finite stages, hence countable, and is closed under all the operations on finite tuples. Enumerate this closure by natural-number codes. Include pointwise rank, trace, singleton, powerset, rank and cap witnesses, bounded representative witnesses, counterexamples to false bounds, false extensionality and false subsethood, extension formation, and counterwitnesses for first-language formulas. Include two support-thinning operations and lifting of index-valued maps through the reflecting sequence. Thus every witness or refinement used below is a selected map, rather than an arbitrary new function.

## 3. Supports and the filter

Start with I and the identity index map. At step n, refine the current uncountable support to an uncountable fiber of the natural-number test of object-map code n. The test returns the corresponding numeral index whenever the object is a numeral, and 0 otherwise. This refinement exists because a countable union of countable sets is countable. Then thin once more to produce a strictly smaller index map on the new uncountable support, which remains strictly increasing there. Explicitly, for each nonmaximal point x of the current well-ordered support S, take the next point t(x) of S and define g(t(x)) = f(x), where f was the previous strictly increasing index map. The image of t is uncountable, t is injective and increasing, and g(t(x)) < f(t(x)). This avoids reliance on a regularity assumption about an internal ordinal. The operations selecting these refinements were included in the workspace closure in advance. The nested nonempty supports generate a proper filter; extend it to an ultrafilter W. No countable completeness of W is asserted. Only the selected countable family is used.

## 4. Quotient and transfer

Quotient the natural-number codes for object and rank maps by W-almost-everywhere equality. Both quotient carriers are countable. Relations and rank order are induced by pointwise tests modulo W. For each selected extension map, take its trace on the quotient object carrier by W-almost-everywhere membership; the reservoir is the range of these traces, hence countable. Equality of extensions is external equality of these traces.

The restricted Los argument for the reference formulas is induction on formulas. Atomic cases use quotient definitions; implication uses the ultrafilter. For universal quantification, if pointwise universal truth fails on a W-large set, the selected counterwitness map yields a quotient counterexample. Conversely, pointwise universal truth transfers to every selected map. No closure under *all* maps is necessary.

Other transfer properties use selected pointwise witnesses. If a rank bound or first extensionality fails on a large set, a selected witness gives a quotient counterexample. Thus a quotient reservoir extension bounded by a rank below the cap has a representative of the required bounded rank. For reflection, apply restricted Łoś to the formula expressing equality of a first extension with the formula-defined extension and intersect the finitely many parameter rank tests with this large set. Ordinary base reflection then bounds the representative's rank below the relevant stage. The selected operations give reservoir membership for singletons, traces, query extensions and powerset extensions. The proof transfers powerset rank bounds via the subsethood formula and transfers the cap limit and rank cofinality with pointwise witnesses. The reflecting-stage maps at successive support states give the descending sequence, with strict descent on the next support. Every stage remains above the low bound and below the cap.

For standard omega, if a selected object code represents a member of omega in the quotient, its natural-number test was stabilized on a large support at the step for that code. On the intersection with the large set where it is a numeral, the object map is equal to the corresponding constant numeral map. Thus it represents a standard numeral. Conversely all constant numeral maps belong to omega. The other numeral extension properties transfer from the ordinary base. This argument does not assert that the full unrestricted ultrapower is omega-standard.

These properties supply the fields of `RankFrame`. The rank cut and matching construction give models of the fragments, and compactness gives a model of the whole theory. Soundness on fragments rules out any finite derivation of falsity from the whole axiom system.

## 5. Limits of the claim

The formal endpoints are model existence and syntactic consistency in Lean's classical foundations. The standard-omega property is established for the fragment models. Arithmetized relative consistency over ZF and exact consistency strength are separate questions.
