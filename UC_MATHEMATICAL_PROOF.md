# DEST + U(V) + UP + UC₂: mathematical construction and formal boundary

**Status:** detailed mathematical candidate proof of the relative-consistency upper bound in ZF. The source in this repository formalizes the downstream construction conditional on `DESTUC.RankFramesExist`. It does not yet prove that existence assertion in Lean. No new kernel/checker execution has succeeded. The exact consistency strength is not asserted.

## 1. Exact theory

Use the original first-order language (equality, ∈₁, ∈₂). Write U(a) for ∀x(x∈₁a ↔ x∈₂a). The axioms are:

1. First extensionality.
2. Second extensionality.
3. For every first-language formula φ(x,p), with arbitrary finite parameters p, there exists a with ∀x(x∈₂a ↔ φ(x,p)).
4. For every such φ, if the parameters p are uniform, a represents φ under ∈₂ and a∉₂a, then U(a).
5. Relational natural-number induction for each full-language formula ψ(x,p). With Z(z) = ∀x ¬(x∈₁z), S(a,b) = ∀x(x∈₁b ↔ x=a or x∈₁a), Ind(z,t) = z∈₁t and ∀a∈₁t ∃b∈₁t S(a,b), and N_z(a) = ∀t(Ind(z,t) → a∈₁t), the axiom is: if Z(z), ψ(z,p), and ∀a,b(N_z(a) ∧ S(a,b) ∧ ψ(a,p) → ψ(b,p)), then ∀a(N_z(a) → ψ(a,p)).
6. UV: the second-universal object V is uniform, i.e. ∃v(U(v) ∧ ∀x x∈₂v).
7. UP: for each uniform a, its second-extension powerset p is uniform, i.e. U(a) → ∃p[U(p) ∧ ∀b(b∈₂p ↔ ∀x(x∈₁b → x∈₁a))].
8. UC₂: ∀a[(∀x(x∈₂a → U(x))) → U(a)].

All set constructions are stated via second extensions with first-language defining predicates. Infinity, first-membership well-foundedness, uniform subsethood and choice are not extra axioms. In particular, the original `DESTStrength.NatFrame` (which requires WellFounded m) must not be reused for this theory.

## 2. Work in ZFC, fixing a finite list of formulas

Fix any finite list Q of unary formulas with their finite parameter contexts, containing all comprehension and uniformity formulas from a proposed finite proof of contradiction. Retain both extensionalities, all induction instances and all three extra axioms. The formulas in the list may be evaluated with both relation slots interpreted as first membership; only first-language members of Q are used to verify the two axiom schemes.

Let a_n = ω+n+1 and v=a_0. Over the entire ordinary set universe define a class relation R(x,a):

* R(x,v) always;
* R(x,a_{n+1}) iff x∈a_n;
* otherwise R(x,a) iff x∈a.

This is one fixed first-order definable relation, independent of the chosen rank bound. For any limit α>ω+ω, H=V_α has first extension map G(a)=H if a=v, G(a_{n+1})=a_n, and G(a)=a otherwise. G is a bijection from H onto H∪{H}. Every rank below α occurs as the rank of some member of H (use the ordinal itself), and α is limit. The first relations on smaller stages V_β are restrictions of this same R, not ordinary unmodified membership.

For every q in Q, translate its atoms to R and include the following formulas in the finite reflection list (with parameters p):

* θ_q(y,p) := ∀x(R(x,y) ↔ q^R(x,p));
* ∃y θ_q(y,p).

Include the subformulas needed for Lévy reflection. The finite reflection theorem gives arbitrarily large reflecting ordinals, and we can choose an increasing sequence (β_ξ : ξ<κ), κ=ω₁, of limit reflecting ordinals above ω+ω, and a larger limit reflecting α. The list is fixed before reflection. In particular, if p is in V_βξ and a is the unique first-extension representative in V_α of q with these parameters, the representative belongs to V_βξ. This follows by reflecting existence downward and θ upward, then using first extensionality in V_α.

For the ambient structure take H_χ for a sufficiently large regular cardinal χ. Choose χ so that V_α, its powerset, the rank function on V_α, the sequence of reflecting stages, κ and the relevant finite satisfaction and first-extension data are elements of H_χ. The finite elementarity assertions between (V_βξ,R) and (V_α,R) are set-structure assertions and hold in H_χ. One may name the stage sequence and its rank-level sets as parameters, avoiding any need to assert that H_χ itself reflects the entire universe. Choose a countable elementary substructure M≺H_χ containing this data. Its internal natural numbers are standard, since H_χ is transitive and every finite ordinal is parameter-free definable. Its internal κ is regular uncountable.

## 3. An omega-standard, ordinal-ill-founded internal-function ultrapower

The following construction is included because ordinary countable compactness by itself does not preserve standard natural numbers.

Let I be the external set of M-elements which M regards as members of κ. A subset of κ or a function with domain κ coded by an element of M has an external trace on I. The set of such codes is externally countable. Start with the internal unbounded set S=κ and the identity f_0:κ→κ. Recursively refine S, always to an internally unbounded subset. Arrange the following requirements in a single external countable schedule:

* For every internal A⊆κ, choose an unbounded side of the partition by A and its complement. This is possible since a union of two bounded sets is bounded.
* For every internal f:κ→ω, choose an internally unbounded fiber of f restricted to S. Otherwise countably many bounded fibers cover S, contrary to internal regularity of κ.
* Infinitely often, introduce a new descending ordinal-valued function. Maintain the invariant that the most recently introduced f_i is strictly increasing on the current S. Let t:κ→S be its increasing enumeration. It exists internally because S is unbounded in the regular initial ordinal κ. Replace S by S'={t(ξ+1):ξ<κ}. This is again internally unbounded. Define f_{i+1}(t(ξ+1))=ξ, arbitrarily (e.g. 0) off S'. Then f_{i+1} is strictly increasing on S', and f_i(t(ξ+1))≥ξ+1>ξ by monotonicity of f_i∘t. Thus f_{i+1}<f_i on S'. The invariant survives further refinements.

These refinement operations are available in M by elementarity from H_χ. A chosen sequence of externally finitely intersecting traces generates a proper filter on the internal Boolean algebra. The decision requirements make this an ultrafilter W on that algebra. Equivalently one can extend the filter on I to an external ultrafilter on P(I); no countable completeness on P(I) is required. The distinction matters: an external countable descending sequence of W-large sets is allowed, because it need not be coded in M.

Form N=Ult(M,W) using only M-coded functions with domain κ and equivalence modulo W. For each fixed first-order formula and finitely many such functions, its truth set on I is internally coded: H_χ admits Separation for all formulas and Collection over domains of size <χ. For existential Łoś, if witnesses exist pointwise on a coded set, use Choice to select witnesses in H_χ. The chosen graph is in H_χ, since κ<χ, all witness values are hereditarily of size <χ, and χ is regular. This witness-selection statement transfers to M. These facts give the usual induction proof of Łoś with restricted internal functions. The constant embedding j:M→N is elementary.

The structure N is externally countable (its functions form a subset of M). Every element of its ω is represented by a function whose values are natural numbers on a W-large set. Modify the function to be 0 elsewhere, internally. By the fiber requirements it is W-equivalent to a constant at an ordinary natural number. Hence ω^N has precisely its standard numerals. Conversely all constants are distinct by Łoś.

The classes [f_i] are strictly descending internal ordinals below j(κ). Put γ_i=j(β)([f_i]). Since β is increasing, γ_{i+1}<γ_i<j(α) and each γ_i exceeds ω+ω internally. By Łoś and the fixed finite elementarity assertions, all these stages reflect the required first-language representative formulas relative to H=(V_α)^N. In the remaining argument α, G, H, R and ranks denote their internal interpretations in N; external extensions always mean traces on the actual countable domain.

**No assumption of a measurable cardinal, transitive model of ZFC, or omega-standard model of all ZFC is being made.** H_χ is a set structure in the ambient ZFC, not a model of all ZFC. Only its stated local resources are used.

## 4. The cut and the reservoir

Let X be the external domain of H. For a∈X write r(a) for its internal rank. Let D be the external collection of traces of all internally existing subsets of H in N. By internal extensionality distinct subset codes have distinct traces. D is externally countable, contains every G(a) trace, every singleton of a∈X, and all extensions of first-language formulas over H with parameters (by internal Separation). In particular the set of first-subsets of any object belongs to D. We use D, not the external powerset P(X), which is uncountable.

Define U externally by

    a∈U iff for every standard i∈ω, r(a)<γ_i.

All comparisons are internal ordinal comparisons. This is an initial cut in the rank order. Every ordinal in the shift sequence and ω and its numerals is in U. The following lemmas establish the concrete `RankFrame` fields, and their consequences are represented in the Lean rank-cut code.

**Bounded representation.** If E∈D and all its elements have rank <δ<α, then its internal subset code has rank ≤δ, so is an element of H. It therefore has a first representative a under G. Inverting G affects only the low-rank sequence; in all cases r(a)≤max(δ,ω+ω). All assertions here are internal statements about the actual external traces: a universal quantification over all N-elements in a coded set really is a universal quantification in N.

**Collection in the cut.** If E∈D and E⊆U, apply bounded representation with δ=γ_{i+1} for each i. The representative is unique by first extensionality, so the same a satisfies r(a)≤max(γ_{i+1},ω+ω)<γ_i for every i. Thus a∈U and G(a) represents E. It is essential to use the descending stages, not a single successor cut.

**No internal U.** If U itself had an internal subset code, the collection lemma would give a∈U with G(a)=U as an external trace. Then a∈G(a). Only v has a first self-membership in the shifted structure (the unshifted part uses internal Foundation, and a_{n+1}∉a_n). But G(v)=X, whereas U is proper. Contradiction. This avoids treating an external cut as an internal object. Properness follows because all ordinals γ_0+n (for standard n) are in X and outside U, since α is internally limit.

**Protected representatives.** A member E of D is protected if it is defined by some q∈Q with all parameters in U. If G(a) represents E, the finite reflection statement gives r(a)<γ_i for every i. Indeed all parameters are in every reflecting stage. So a∈U. This argument also applies when the representative is the universal object v.

**Freshness.** If a protected E has no representative in U, then E has no first representative anywhere. Given any externally finite list l of forbidden elements, suppose E⊆U∪l. Choose an internal δ<α strictly above γ_0 and all ranks of elements of l, using that α is internally limit. All ranks in E are <δ. Bounded representation produces a first representative, a contradiction. Thus there is a fresh member of E outside U and l. The same ordinal argument shows that X\U has infinitely many elements available for arbitrary finite avoidance.

**Singletons outside U.** If b∉U, {b}∈D has a first representative by bounded representation. No such representative can be in U: a∈U other than v has all first-members in U (r(x)≤max(r(a),ω+ω) for x∈G(a)), and v has all of X as first-members including v. Hence {b} is not protected (otherwise reflection would force its representative into U) and is not a fixed extension.

**Power collections.** For any a∈X the internal extension E_a={b∈X: G(b)⊆G(a)} belongs to D. If a=v, E_a=X=G(v). If a≠v, b=v cannot satisfy the defining predicate, because G(a) is a bounded-rank set and is not all of X. For b∈E_a, ordinary subset rank monotonicity and the low-rank shifts give r(b)≤max(r(a),ω+ω). In particular for a∈U, E_a⊆U. The collection lemma provides a uniform-region representative p with G(p)=E_a. This is a statement about the first-subset predicate, not a claim that all second-subsets are uniform.

**Natural-number frame.** G fixes all standard numerals and ω, and ω^N is standard. Therefore ∅ is a first-empty object, n+1 has first extension n∪{n}, and the first-members of ω are precisely the standard numerals. No well-foundedness of the whole first relation is asserted.

## 5. Countable back-and-forth

Fix F(a)=G(a) for all a∈U (write G(a) for its external trace). Let A=X\U and B=D\G[U]. They are externally countably infinite. On A×B, permit an edge (a,E) iff E≠G(a) and, when E is protected, a∈E.

For each E∈B that is protected, the freshness lemma yields infinitely many eligible elements; none can satisfy G(a)=E since a would then belong to U. For an unprotected E, any outside element works except at most one with G(a)=E, by injectivity. For each a∈A, there are infinitely many unused unprotected singletons {b}, b∉U, and at most one equals G(a). Thus either side of a finite partial matching can be extended to cover its next enumerated element. Alternate the two directions and take the union. This is a bijection A→B satisfying the edge condition, not an assignment of all protected extensions first (which could exhaust the remaining candidates). Combine it with the fixed assignment on U to obtain F:X→D, an actual bijection onto D with the following three properties:

    F(a)=G(a) iff a∈U;
    E protected and F(a)=E with a∉U imply a∈E;
    every F(a) belongs to D.

The last property is needed for UC₂. An injective map that merely covers D, possibly also producing extensions outside D, would not suffice. The new Lean matching theorem explicitly includes range containment.

## 6. Verification

Define x∈₁a iff x∈G(a), x∈₂a iff x∈F(a). All x,a range over X. Both extensionalities follow from injectivity. Each requested first-language formula has its extension in D and F is onto. The uniformity scheme holds since any nonuniform representative of a protected extension is a second-member of itself. Uniformity holds exactly on U, not merely on a subset of U.

For induction, the first-empty object is the numeral 0 by first extensionality. Every first-inductive object contains every standard numeral, by external ordinary induction and uniqueness of the successor. The object ω is first-inductive and has exactly those numerals as first-members. Thus the intersection of all first-inductive objects has exactly these numerals. The induction premise for any full-language formula with any parameters propagates along the standard numerals, regardless of whether F is coded in N. All instances hold in the constructed fragment model.

For UV, v∈U and F(v)=G(v)=X. For UP, the preceding power lemma gives p∈U with G(p)=E_a for every a∈U, hence F(p)=E_a; p is the required second powerset. For UC₂, if all second-members of a are uniform, F(a)⊆U. As F(a)∈D, the collection lemma gives b∈U with G(b)=F(a). Since F(b)=G(b), injectivity of F gives a=b and hence a∈U. This works for arbitrary a, not just those represented by protected formulas.

## 7. Relative consistency

For every fixed finite fragment the above construction uses only ZFC, not a transitive ZFC model. If a standard finite derivation of contradiction from the full theory existed, take its finite list Q. The finite model construction and first-order soundness, provable in ZFC for that list, would contradict consistency of ZFC. Equivalently use ordinary external compactness in the metatheory to assemble a full model. The latter need not retain omega-standardness; it retains every stated induction instance. ZF and ZFC are equiconsistent by the constructible universe interpretation. Hence the intended metatheoretic upper bound is Con(ZF) → Con(DEST+UV+UP+UC₂). We do not assert that one has formalized the arithmetized ZF-relative proof in Lean, or an exact strength theorem.

## 8. Formal boundary

The new Lean files state the exact eight-axiom theory and the abstract rank-frame properties, then supply proof scripts for the rank-cut lemmas, countable matching with range containment, fragment model, full model via compactness and syntactic consistency. The theorem `DESTUC.consistent_of_rank_frames` has the explicit premise `DESTUC.RankFramesExist`. The construction in sections 2–4, including the ω-standard ultrapower and finite reflection, is **not yet mechanized as a theorem discharging that premise**. This is the central remaining formal task. The mathematical presentation is not independent external review and not a replacement for kernel checks.
