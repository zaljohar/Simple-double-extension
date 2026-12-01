# Relative consistency of adjacent MLEST + UV + UP + UC + L1 induction

## Status and theorem

This is a mathematical proof in classical ZFC model theory. Sections 2 and 6 use compactness and elementary chains. The accompanying Lean candidate takes a different route at those steps, outlined in Section 7.

Let T be the first-order theory in equality and binary relations ∈_i, i ≥ 1. Define the adjacent uniformity predicate U_n(a) by ∀x (x ∈_{n−1} a ↔ x ∈_n a), for n ≥ 2. Its axioms are:

* extensionality separately at every positive membership level;
* comprehension at n ≥ 2 for every formula in the language L_{n−1} with arbitrary finite parameters;
* adjacent uniformity: if a represents φ at level n, all parameters of φ are U_n, and a is not its own nth member, then U_n(a);
* UV_n: the preceding universal object is U_n;
* UP_n: for every U_n object a, there is a U_n object p whose preceding extension is exactly {x : E_{n−1}(x) ⊆ E_{n−1}(a)};
* UC_n: if every nth member of a is U_n, then U_n(a), with no restriction on a or its extension;
* natural induction for all L1 formulas with arbitrary finite parameters, using first-membership finite von Neumann ordinals as the natural objects.

The following construction proves in ZFC that T has a countable model. In particular Con(ZFC) implies Con(T). No level-one comprehension, full-language induction, or cumulative uniformity is asserted. The model happens also to possess a first-membership object containing precisely its natural objects. This last feature is stronger than needed for the stated induction scheme.

Notation: E_i(a) = {x : x ∈_i a} denotes an external extension. All cardinality statements below are metatheoretic. At a finite stage the structure is a countably infinite set with finitely many binary relations.

## 1. Initial model

Take H = ℕ ⊔ ℕ. Designate numeral objects a_k = inl(k), v = inr(0), and w = inr(1). Let S_k = {a_j : j < k}, and let N = {a_j : j ∈ ℕ}. Prescribe E_1(a_k) = S_k, E_1(v) = H, and E_1(w) = N.

Map the remaining objects bijectively onto the finite subsets of H other than the S_k. The remaining objects and remaining finite subsets are both countably infinite; singletons of inr(k+2) already supply infinitely many of the latter. The resulting E_1 is injective and its range is exactly the finite subsets of H together with H and N. Put x ∈_1 a iff x ∈ E_1(a).

Extensionality and existence of every externally finite subset are immediate. The object v is universal. Each a_k satisfies the frozen natural-object formula. Its members are exactly the earlier numerals, ordered by their external indices. Transitivity, comparability and irreflexivity follow from the usual order on those indices, and every represented nonempty subset has a least index. The numeral a_0 is empty and a_{j+1} has extension E_1(a_j) ∪ {a_j}, so the zero-or-successor clause holds for a_k and every member. Conversely, any object satisfying the frozen first-membership natural-object formula is a numeral. Indeed, v is not an ordinal because it is its own member. The object w is not a finite ordinal, because it is nonempty and cannot be a successor: a predecessor would have to be a_k for some k, and no such predecessor has successor extension N. Every other object has a finite extension. If such an object is a nonzero natural object under the frozen formula, it has a predecessor b. To verify the predecessor claim from the frozen definitions, suppose E_1(a) = E_1(b) ∪ {b}. Then b is a member of a, and b is transitive and irreflexive by the ordinal conditions on a. Every member of b is a member of a. The transitivity of these members, their irreflexivity, and their pairwise comparability therefore follow from the corresponding conditions on a. Any represented nonempty subset of E_1(b) is also a represented nonempty subset of E_1(a), so the minimum condition is inherited. Finally, b and each of its members satisfy the zero-or-successor condition because they are members of a. Thus b satisfies the frozen natural-object formula, and b ∉_1 b gives |E_1(b)| < |E_1(a)|. External induction on this cardinality gives b = a_k; extensionality identifies its successor as a_{k+1}. The empty object is a_0. In this model the natural objects are therefore exactly the numerals, and the zero object is unique by extensionality. Given an induction instance with arbitrary parameters, its zero premise gives the predicate at a_0. For each k its step premise applies to the pair a_k, a_{k+1}. External induction now gives the predicate at every natural object. In fact induction holds for any external predicate at this initial stage, but we will preserve only the first-language first-order schema.

## 2. Countable elementary enlargement lemma

**Lemma.** For every countably infinite structure M in a finite or countable language, there is a countable elementary extension M ≺ N such that every externally infinite parametrically definable unary subset S of N contains infinitely many points outside M. Here S may use arbitrary parameters from N, not only parameters from M.

**Proof.** Let M_0 = M. Given countable M_j, enumerate all unary subsets of M_j that are definable with finite parameters and are externally infinite. This family is countable since the language and domain are countable. For each such set S, choose one defining formula φ_S(x,p_S). Expand the elementary diagram of M_j by new constants c_{S,k} for k ∈ ℕ, and add sentences

  φ_S(c_{S,k},p_S),
  c_{S,k} ≠ a for every named element a ∈ M_j,
  c_{S,k} ≠ c_{S,l} whenever k ≠ l.

Every finite subtheory is satisfiable in M_j: there are only finitely many exclusions for each of the finitely many mentioned infinite sets S, and enough distinct elements can be chosen. The full elementary diagram is satisfied by M_j with its original constants. By first-order compactness and downward Löwenheim–Skolem, there is a countable model of this expanded theory. The interpretations of the old constants give an elementary embedding of M_j; relabel the domain to obtain M_j ≺ M_{j+1}. Thus each infinite unary definable subset of M_j acquires infinitely many distinct witnesses outside M_j.

Take N = ⋃_{j<ω} M_j. The elementary chain theorem gives M_j ≺ N for every j. If S is an infinite unary subset of N defined by φ(x,p), choose j containing the finite tuple p. Elementarity, applied to each sentence asserting at least k distinct solutions, implies that φ(x,p) has infinitely many solutions in M_j. Therefore the witnesses introduced in M_{j+1} belong to S in N and lie outside M_j, hence outside M. They are distinct. QED.

The key quantifier in this lemma is “parameters from N”. Merely finding many new elements for sets definable over the initial M would not suffice for UC.

## 3. Uniformity pool inside the enlargement

Assume we have a countably infinite model M through level d ≥ 1, with all the required axioms whose membership indices are at most d, a universal object at level 1, L1 induction, and representatives of every externally finite subset at every positive level ≤ d. For d = 1 these conditions hold by Section 1. For d ≥ 2 the finite subset representation follows from equality-only comprehension at that level. The universal object is common to the levels already present, by UV and extensionality.

Apply the lemma to the whole finite language L_d, obtaining M ≺ N. All already-established first-order axiom instances remain true in N. In particular, finite-set representation in N follows from each first-order sentence saying that every k objects have a representative for their set at that level (including k = 0); it does not assert that every infinite subset is represented.

Fix n = d+1. Let H be the domain of N, E(a) its preceding (dth) extension, and let D be the set of all unary subsets of H definable in L_d with arbitrary finite parameters. D is countable. E(a) ∈ D for every a. Set

    U = { a ∈ M : E(a) is externally finite, or E(a) = H }.

Here M means its image in N. This is an external set; it need not be definable in N. The following facts are consequences of elementarity and the enlargement lemma.

### 3.1 Finite definable extensions over M

If S ∈ D is finite and definable using parameters from M, then S ⊆ M. To see this, suppose S has exactly k elements in N. The same first-order formula has exactly k distinct solutions in M, by elementarity. Each of those solutions still satisfies it in N, so they exhaust S. This includes the empty case.

If S ⊆ M is finite, the preceding-level representative of S belongs to M: express the finite-set representation with the finitely many members as parameters and use elementarity. Extensionality in N guarantees uniqueness. Its extension is S in N, so the representative lies in U. In particular, if S is a finite definable extension with parameters from U, it already has a representative in U. For any a ∈ M with finite preceding extension E(a), its members all lie in M, by applying the first observation to the membership formula with parameter a.

### 3.2 Universal and powerset representatives

The common universal object v belongs to M and E(v)=H in N by elementarity. Therefore v ∈ U.

For a ∈ U, if E(a)=H, the preceding powerset extension is H itself, and v (indeed a) is its representative. Otherwise E(a) is finite. Then the extension

    P_a = {b ∈ H : E(b) ⊆ E(a)}

is finite: extensionality injects its elements into the finite external powerset of E(a). Its definition uses only a as parameter, so 3.1 gives P_a ⊆ M. It consequently has a preceding representative in U. Notice that no prior general powerset axiom on arbitrary nonuniform objects has been assumed.

### 3.3 All definable subsets of U are already represented uniformly

If S ∈ D and S ⊆ U, then S is finite. Otherwise the enlargement lemma would give infinitely many members outside M, impossible since U ⊆ M. Hence S has a preceding representative in U by 3.1. This is exactly the property needed for the *unrestricted* UC axiom. There is no size hypothesis in the object-theory axiom: external finiteness is a consequence of this particular construction.

### 3.4 Matching reservoirs

Call S protected if it is definable in L_d with parameters from U. If a protected S has not already been represented by an element of U, it must be infinite by 3.1. Thus it has infinitely many members outside M, hence outside U. Also H\M is infinite, by applying the enlargement lemma to the whole universe. For each b ∈ H\M, the singleton {b} is an unprotected element of D: a finite extension definable from parameters in U would be contained in M. It is not the preceding extension of any object in U, for the same reason using the preceding-membership formula with that object as parameter. These singletons form an infinite reservoir of unprotected, unassigned extensions.

## 4. Matching the next extension map

Prescribe E_n(a)=E(a) for every a ∈ U. The prescribed map is injective. Write

    X = H\U,
    Y = D\{E(a): a ∈ U}.

Both are countable. On X×Y allow a match (a,S) precisely when E(a) ≠ S, and, if S is protected, a ∈ S.

Every a ∈ X has infinitely many allowed partners S ∈ Y: the singleton reservoir from 3.4 is infinite and unprotected, and at most one of its extensions is E(a). Every S ∈ Y has infinitely many allowed representatives a ∈ X: for protected S use the infinitely many outside-M elements of S from 3.4; otherwise use the infinite outside-M reservoir. In either case extensionality of E excludes at most one representative with E(a)=S.

Enumerate X and Y, and extend the finite partial matching at each step to include the next element on the left and the next element on the right whenever they are not already included. The infinite-neighbor property allows the choice of a fresh partner avoiding the finite partial matching. The union is a bijection X→Y with allowed pairs. Combine it with the prescribed assignments on U. We obtain a bijection E_n : H→D with

    E_n(a)=E(a)  iff  a∈U,
    S=E_n(a) protected and a∉S  implies  a∈U.

Define x ∈_n a iff x ∈ E_n(a). The previous membership relations are left unchanged on H.

## 5. Verification at level n

Extensionality: injectivity of E_n.

Comprehension: surjectivity onto D, which is exactly the family of unary extensions of all lower-language formulas with arbitrary finite parameters.

Original adjacent uniformity: U_n(a) iff a∈U. If a represents a formula with uniform parameters, the extension is protected. If a is not its own nth member, the allowed-matching rule forces a∈U.

UV: the common v belongs to U, so its new extension equals H.

UP: for each a∈U, 3.2 supplies a preceding powerset representative p∈U; hence E_n(p)=E(p). This is the exact UP statement, not an assumption that all higher powerset operations agree on arbitrary uniform carriers.

UC: suppose every nth member of a is U_n. Thus E_n(a)⊆U. Section 3.3 supplies b∈U with E(b)=E_n(a). The prescribed assignment gives E_n(b)=E(b)=E_n(a); extensionality implies a=b∈U. This proves UC for every a, without any size or parameter restriction.

L1 induction: every already-established L1 induction instance is preserved by M≺N and is unaffected by adding the new relation. No induction formula mentioning the new relation is required.

Finite-set representation for the next step: every finite subset of H is defined by a finite disjunction of equalities, including a contradiction for the empty subset. It therefore belongs to D and has an nth representative. This supplies the invariant for subsequent stages.

## 6. All levels on one carrier

Repeat Sections 2–5 for d=1,2,3,... . This gives countable models M_d of the finite-language axioms through level d. Each step is an elementary extension in the preceding language followed by the addition of the next binary predicate. In particular, for every fixed k, the reducts of M_d to L_k, d≥k, form an elementary chain. Relabel the domains at each step so the embeddings are inclusions. Define H∞ as the union of the domains and interpret ∈_k as the union of its interpretations in stages d≥k. These interpretations agree on earlier pairs. The elementary chain theorem in L_k shows that every stage reduct embeds elementarily in the L_k reduct of this single limit structure.

Every axiom instance of T belongs to some finite L_k and holds in its stage model. It therefore holds in H∞. This yields a countable model of the entire theory, with one carrier for all memberships. Alternatively, the finite-depth model theorem and first-order compactness give the same conclusion. The standard first-order soundness theorem then implies syntactic consistency. All the mathematical constructions above use ordinary countable set theory, compactness, Löwenheim–Skolem, and elementary chains, available in ZFC. The argument does not require a transitive model of ZFC or inaccessible cardinal. It does not establish the exact lower consistency strength.

## 7. Relationship to the Lean candidate

The Lean candidate implements the initial structure, uniformity pool and matching in `Base`, `Pool`, `Matching`, `Frame` and `Step`. For enlargement it proposes an ultrapower with a predicate marking the elementary copy, followed by a countable elementary substructure containing that copy. For the final model it proposes a nonprincipal ultraproduct of the finite-depth models. Each fixed axiom instance holds at every sufficiently large depth, so Łoś's theorem yields the instance in the ultraproduct. These are alternative arguments for Sections 2 and 6.

The source also proposes a reference-theory translation and a soundness theorem for its deduction calculus. The verification of those Lean declarations and the independent acceptance checks require separate evidence. The ZFC relative consistency conclusion above follows by ordinary first-order soundness applied to the mathematical model construction.
