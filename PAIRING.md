# DEST + unrestricted first-membership Pairing (P₁)

The base
model, hull, matching, syntax and reference theory source files are unchanged
from the supplied 28-file repository. No new admitted proof or custom axiom is
intended in the solution. Challenge.lean alone contains statement fixtures.

## Mathematical result

Write m(x,a) for first membership and r(x,a) for second membership. Add the
closed sentence ∀ a b ∃ c ∀ x (m(x,c) ↔ x=a ∨ x=b). The existing model of DEST
is already closed under first pairing: for a,b in M, the ambient ZFSet object
insert a (insert b ∅) represents the first-language formula x=a ∨ x=b. The
original representation-witness closure of M supplies a representative in M,
so pairing holds there. This is a direct proof using the already established
hull_witness lemma, not a new assumption about the original carrier. The
existing second relation and its axioms, including induction, are untouched.

For every x, pairing with itself gives a first singleton {x}. Extensionality
makes it unique. Three applications of singleton/pairing give the first
Kuratowski pair <x,y> = {{x},{x,y}}. First extensionality proves uniqueness of
its code. The intersection of its members has exactly x as a member, and the
union has exactly x and y; these are membership predicates, not applications of
a Union axiom. Thus the code has unique ordered coordinates, including x=y.

Comprehension in the first language yields the following SECOND extensions:

* V = {x : ⊥ → ⊥}_2.
* I = {y : ∃ x ∀ z (z ∈₁ y ↔ z=x)}_2.
* G = {p : ∃ x y (Singleton₁(x,y) ∧ OrderedPair₁(x,y,p))}_2.

These are genuine first-order formula instances. The graph relation means
∃ p (p ∈₂ G ∧ OrderedPair₁(x,y,p)). It holds exactly when y is the first
singleton of x, by unique decoding and existence of the pair code. Every x has
exactly one such y; every y ∈₂ I has exactly one preimage x ∈₂ V. This is an
internal bijection with first-membership pair codes and second-membership
collection and graph membership. It is NOT an assertion that a graph made of
second-membership ordered pairs maps x to its second-membership singleton.

## Frozen targets

`DESTPairing.mixed_cantorian`: any model of the reference theory and P₁ has the
three internal witnesses and the complete mixed bijection property.

`DESTPairing.exists_model_with_pairing`: the original model specification,
closed reference theory extended by P₁, P₁ itself, and the bijection witnesses
hold in the same model. No extra model-existence hypothesis.

`DESTPairing.extended_consistent`: no derivation of falsity from the extended
closed theory in the original declared Hilbert calculus. This is derived using
its existing soundness theorem. The ordinary ZFC relative consistency argument
is mathematical, as in the original PROOF.md; no arithmetized ZFC calculus is
claimed. No claim is made here about U(V)+UP+UC₂ or pure ∈₂ Cantorianity.

## Audit scope

The four original comparator targets remain, with three new targets appended.
The original four frozen syntax/specification/logic files remain byte-identical.
Challenge.lean and comparator.json have been intentionally extended and their
checksums refreshed; PairingSpecification.lean has been added to the manifest.
The new definitions are independent of the model and proof implementation.

S1 checks the original language translations and the two new firstOnly proofs.
S2 checks the literal closed pairing sentence and extended theory semantics.
S3 checks the two formula interpretations and actual unary comprehension.
S4 checks pairing in the original carrier and the combined existential model.
S5 retains original induction checks and checks unique decoding and the mixed
bijection. S6 checks source placeholders, frozen hashes and permitted axiom
reports. S7 checks the extended calculus consistency bridge. These are formal
obligations; semantic report generation checks evidence presence, not informal
mathematical fidelity. All seven comparator roots enter the same proof export
and all five locks. The added lemmas are also explicitly audited for axioms.

## Run

Extract into a clean directory or repository root. Run the existing workflow,
or use `bash scripts/five-lock.sh` after installing pinned Lean 4.36.0 and
fetching the mathlib cache. Preserve the statements and do not introduce proof
holes or custom axioms. Compilation and the five locks and seven semantic
checks must succeed before marking this extension verified. Existing evidence
for base DEST does not establish the new targets.
