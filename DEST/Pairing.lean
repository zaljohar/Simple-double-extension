import DEST.PairingSpecification
import DEST.SemanticAudit
import DEST.Model

set_option autoImplicit false
set_option maxHeartbeats 0
universe u

namespace DESTPairing
open DESTReference

section Semantics
variable {X : Type u} (m r : X → X → Prop)

@[simp] theorem pairF_correct {n : ℕ} (a b c : Fin n) (v : Fin n → X) :
    (pairF a b c).eval m r v ↔ Pair m (v a) (v b) (v c) := by
  simp only [pairF, Pair, Formula.eval, eval_iffF, eval_disj, push_zero, push_succ]

@[simp] theorem singletonF_correct {n : ℕ} (a s : Fin n) (v : Fin n → X) :
    (singletonF a s).eval m r v ↔ Singleton m (v a) (v s) := by
  simp [singletonF, pairF_correct, Pair, Singleton]

@[simp] theorem orderedPairF_correct {n : ℕ} (a b p : Fin n) (v : Fin n → X) :
    (orderedPairF a b p).eval m r v ↔ OrderedPair m (v a) (v b) (v p) := by
  simp only [orderedPairF, OrderedPair, eval_ex, eval_conj, singletonF_correct,
    pairF_correct, push_zero, push_succ]

theorem pairing_correct : pairingSentence.eval m r Fin.elim0 ↔ Pairing m := by
  simp only [pairingSentence, Pairing, Formula.eval, eval_ex, pairF_correct,
    push_zero, push_succ]

theorem singletonCollection_correct (y : X) :
    singletonCollectionF.eval m r (push y Fin.elim0) ↔ ∃ x, Singleton m x y := by
  simp only [singletonCollectionF, eval_ex, singletonF_correct, push_zero, push_succ]

theorem singletonGraph_correct (p : X) :
    singletonGraphF.eval m r (push p Fin.elim0) ↔
      ∃ x y, Singleton m x y ∧ OrderedPair m x y p := by
  simp only [singletonGraphF, eval_ex, eval_conj, singletonF_correct,
    orderedPairF_correct, push_zero, push_succ]

theorem extended_correct : ExtendedSatisfies m r ↔ Satisfies m r ∧ Pairing m := by
  constructor
  · intro h
    exact ⟨fun s hs => h s (Or.inl hs), (pairing_correct m r).mp (h _ (Or.inr rfl))⟩
  · rintro ⟨h, hp⟩ s (hs | hs)
    · exact h s hs
    · subst s
      exact (pairing_correct m r).mpr hp
end Semantics

theorem singletonCollection_firstOnly : singletonCollectionF.firstOnly := by
  simp [singletonCollectionF, singletonF, pairF, ex, iffF, conj, disj, neg, Formula.firstOnly]

theorem singletonGraph_firstOnly : singletonGraphF.firstOnly := by
  simp [singletonGraphF, orderedPairF, singletonF, pairF, ex, iffF, conj, disj, neg,
    Formula.firstOnly]

section PairProperties
variable {X : Type u} {m : X → X → Prop}

theorem singleton_exists (hp : Pairing m) (x : X) : ∃ s, Singleton m x s := by
  obtain ⟨s, hs⟩ := hp x x
  refine ⟨s, ?_⟩
  intro z
  simpa only [or_self] using hs z

theorem singleton_unique (he : ∀ a b, (∀ z, m z a ↔ m z b) → a = b)
    {x s t : X} (hs : Singleton m x s) (ht : Singleton m x t) : s = t :=
  he s t (fun z => (hs z).trans (ht z).symm)

theorem singleton_injective {x y s : X} (hx : Singleton m x s)
    (hy : Singleton m y s) : x = y :=
  (hy x).mp ((hx x).mpr rfl)

theorem orderedPair_exists (hp : Pairing m) (x y : X) : ∃ p, OrderedPair m x y p := by
  obtain ⟨s, hs⟩ := singleton_exists hp x
  obtain ⟨t, ht⟩ := hp x y
  obtain ⟨p, hst⟩ := hp s t
  exact ⟨p, s, t, hs, ht, hst⟩

theorem orderedPair_unique (he : ∀ a b, (∀ z, m z a ↔ m z b) → a = b)
    {x y p q : X} (hp : OrderedPair m x y p) (hq : OrderedPair m x y q) : p = q := by
  obtain ⟨s, t, hs, ht, hp⟩ := hp
  obtain ⟨s', t', hs', ht', hq⟩ := hq
  have h₁ : s = s' := singleton_unique he hs hs'
  have h₂ : t = t' := he t t' (fun z => (ht z).trans (ht' z).symm)
  subst s'
  subst t'
  exact he p q (fun z => (hp z).trans (hq z).symm)

theorem orderedPair_intersection {x y p : X} (h : OrderedPair m x y p) (z : X) :
    (∀ w, m w p → m z w) ↔ z = x := by
  obtain ⟨s, t, hs, ht, hp⟩ := h
  constructor
  · intro h
    exact (hs z).mp (h s ((hp s).mpr (Or.inl rfl)))
  · intro hz w hw
    rcases (hp w).mp hw with rfl | rfl
    · exact (hs z).mpr hz
    · exact (ht z).mpr (Or.inl hz)

theorem orderedPair_union {x y p : X} (h : OrderedPair m x y p) (z : X) :
    (∃ w, m w p ∧ m z w) ↔ z = x ∨ z = y := by
  obtain ⟨s, t, hs, ht, hp⟩ := h
  constructor
  · rintro ⟨w, hw, hz⟩
    rcases (hp w).mp hw with rfl | rfl
    · exact Or.inl ((hs z).mp hz)
    · exact (ht z).mp hz
  · intro hz
    exact ⟨t, (hp t).mpr (Or.inr rfl), (ht z).mpr hz⟩

/-- Kuratowski decoding, valid even if first membership is not well-founded. -/
theorem orderedPair_injective {x y x' y' p : X}
    (h : OrderedPair m x y p) (h' : OrderedPair m x' y' p) : x = x' ∧ y = y' := by
  have hx : x = x' := (orderedPair_intersection h' x).mp
    ((orderedPair_intersection h x).mpr rfl)
  subst x'
  have hu (z : X) : (z = x ∨ z = y) ↔ (z = x ∨ z = y') :=
    (orderedPair_union h z).symm.trans (orderedPair_union h' z)
  constructor
  · rfl
  · rcases (hu y).mp (Or.inr rfl) with hy | hy
    · rcases (hu y').mpr (Or.inr rfl) with hy' | hy'
      · exact hy.trans hy'.symm
      · exact hy'.symm
    · exact hy
end PairProperties

/-- Actual closed formula comprehension, not an external predicate collection. -/
theorem comprehension_unary {X : Type u} (m r : X → X → Prop)
    (h : Satisfies m r) (p : Formula 1) (hp : p.firstOnly) :
    ∃ a, ∀ y, r y a ↔ p.eval m r (push y Fin.elim0) := by
  have hc := (DESTSemantic.comprehension_correct m r p).mp
    (h _ (Axiom.comp p hp))
  exact hc Fin.elim0

/-- The internal mixed singleton bijection in ANY model of the extended theory. -/
theorem mixed_cantorian {X : Type u} (m r : X → X → Prop)
    (h : DESTReference.Satisfies m r) (hp : Pairing m) :
    ∃ v i g, MixedSingletonBijection m r v i g := by
  have he := (DESTSemantic.first_extensionality_correct m r).mp (h _ Axiom.ext1)
  obtain ⟨v, hv₀⟩ := comprehension_unary m r h (top : Formula 1) (by
    simp [top, Formula.firstOnly])
  have hv (x : X) : r x v := (hv₀ x).mpr (by simp)
  obtain ⟨i, hi₀⟩ := comprehension_unary m r h singletonCollectionF singletonCollection_firstOnly
  have hi (y : X) : r y i ↔ ∃ x, Singleton m x y :=
    (hi₀ y).trans (singletonCollection_correct m r y)
  obtain ⟨g, hg₀⟩ := comprehension_unary m r h singletonGraphF singletonGraph_firstOnly
  have hg (p : X) : r p g ↔ ∃ x y, Singleton m x y ∧ OrderedPair m x y p :=
    (hg₀ p).trans (singletonGraph_correct m r p)
  have hrel (x y : X) : GraphRel m r g x y ↔ Singleton m x y := by
    constructor
    · rintro ⟨p, hpg, hxy⟩
      obtain ⟨x', y', hs, hxy'⟩ := (hg p).mp hpg
      obtain ⟨hx, hy⟩ := orderedPair_injective hxy hxy'
      simpa only [hx, hy] using hs
    · intro hs
      obtain ⟨p, hxy⟩ := orderedPair_exists hp x y
      exact ⟨p, (hg p).mpr ⟨x, y, hs, hxy⟩, hxy⟩
  refine ⟨v, i, g, hv, hi, hg, hrel, ?_, ?_⟩
  · intro x _
    obtain ⟨y, hy⟩ := singleton_exists hp x
    refine ⟨y, ⟨(hi y).mpr ⟨x, hy⟩, (hrel x y).mpr hy⟩, ?_⟩
    intro z hz
    exact singleton_unique he ((hrel x z).mp hz.2) hy
  · intro y hy
    obtain ⟨x, hx⟩ := (hi y).mp hy
    refine ⟨x, ⟨hv x, (hrel x y).mpr hx⟩, ?_⟩
    intro z hz
    exact singleton_injective ((hrel z y).mp hz.2) hx

/-- Pairing in the ORIGINAL hull. Its ambient representative exists using ZFSet
    finite insertion. The existing representation-witness closure brings it
    into M. No extra witnesses or modifications of the model are required. -/
theorem original_model_pairing : Pairing (DESTVerification.first DEST.M) := by
  classical
  intro a b
  let p : DEST.Formula := .imp (.imp (.eq 0 1) .bot) (.eq 0 2)
  have ht (y : DEST.A) : DEST.truth p [y, a.val, b.val] ↔
      y = a.val ∨ y = b.val := by
    change ((¬ ∃ z : DEST.A, some y = some z ∧ some a.val = some z) →
      ∃ z : DEST.A, some y = some z ∧ some b.val = some z) ↔ _
    simp only [Option.some.injEq]
    -- Equality atoms are existentially totalized in the original syntax.
    constructor
    · intro h
      by_cases ha : y = a.val
      · exact Or.inl ha
      · have hn : ¬ ∃ z : DEST.A, y = z ∧ a.val = z := by
          rintro ⟨z, hz, haz⟩
          exact ha (hz.trans haz.symm)
        obtain ⟨z, hz, hbz⟩ := h hn
        exact Or.inr (hz.trans hbz.symm)
    · rintro (ha | hb) h
      · exact (h ⟨y, rfl, ha.symm⟩).elim
      · exact ⟨y, rfl, hb.symm⟩
  have hex : ∃ c : DEST.A, ∀ y : DEST.A, y ∈ c ↔ DEST.truth p (y :: [a.val, b.val]) := by
    refine ⟨insert a.val (insert b.val (∅ : DEST.A)), ?_⟩
    intro y
    rw [ht, ZFSet.mem_insert_iff, ZFSet.mem_insert_iff]
    simp [ZFSet.notMem_empty]
  have hl : DEST.Supported DEST.M [a.val, b.val] := by
    exact DEST.supported_cons a.property (DEST.supported_cons b.property (by simp [DEST.Supported]))
  obtain ⟨c, hc, hrep⟩ := DEST.hull_witness (avoid := DEST.U) (seed := DEST.U)
    (.rep p) [a.val, b.val] [] hl (by simp [DEST.Supported]) hex
  refine ⟨⟨c, hc⟩, ?_⟩
  intro y
  change y.val ∈ c ↔ y = a ∨ y = b
  change ∀ z : DEST.A, z ∈ c ↔ DEST.truth p (z :: [a.val, b.val]) at hrep
  rw [hrep, ht]
  constructor
  · rintro (h | h)
    · exact Or.inl (Subtype.ext h)
    · exact Or.inr (Subtype.ext h)
  · rintro (h | h)
    · exact Or.inl (congrArg Subtype.val h)
    · exact Or.inr (congrArg Subtype.val h)

theorem extended_consistent_of_model {X : Type u} (m r : X → X → Prop)
    (h : ExtendedSatisfies m r) : ExtendedConsistent := by
  intro hd
  exact DESTReference.soundness m r ExtendedAxiom h hd Fin.elim0

end DESTPairing
