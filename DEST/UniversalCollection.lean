import DEST.UniversalCollectionSpecification
import DEST.UniversalCollectionMatching
import DEST.OriginalClosed

set_option autoImplicit false
set_option maxHeartbeats 0
universe u
namespace DESTUC
open DESTReference DESTStrength

@[simp] theorem subF_correct {X : Type u} (m r : X → X → Prop) {n : ℕ}
    (a b : Fin n) (v : Fin n → X) :
    (subF a b).eval m r v ↔ DESTOriginal.Sub m (v a) (v b) := by
  simp [subF, Formula.eval, DESTOriginal.Sub]

theorem uv_correct {X : Type u} (m r : X → X → Prop) :
    uvSentence.eval m r Fin.elim0 ↔ UV m r := by
  simp [uvSentence, Formula.eval, DESTSemantic.uniformF_correct, UV, DESTOriginal.Uniform]

theorem up_correct {X : Type u} (m r : X → X → Prop) :
    upSentence.eval m r Fin.elim0 ↔ UP m r := by
  have push_two (a b c : X) : push c (push b (push a Fin.elim0)) (2 : Fin 3) = a := rfl
  simp [upSentence, Formula.eval, DESTSemantic.uniformF_correct, UP, DESTOriginal.Uniform, push_two]

theorem uc2_correct {X : Type u} (m r : X → X → Prop) :
    uc2Sentence.eval m r Fin.elim0 ↔ UC2 m r := by
  simp [uc2Sentence, Formula.eval, DESTSemantic.uniformF_correct, UC2, DESTOriginal.Uniform]

theorem satisfies_iff_theory {X : Type u} (m r : X → X → Prop) :
    DESTUC.Satisfies m r ↔ Theory m r := by
  constructor
  · intro h
    exact ⟨(DESTOriginalClosed.satisfies_iff_original m r).mp
      (fun s hs => h s (.base hs)), (uv_correct m r).mp (h _ .uv),
      (up_correct m r).mp (h _ .up), (uc2_correct m r).mp (h _ .uc2)⟩
  · intro h s hs
    cases hs with
    | base hb => exact (DESTOriginalClosed.satisfies_iff_original m r).mpr h.base s hb
    | uv => exact (uv_correct m r).mpr h.uv
    | up => exact (up_correct m r).mpr h.up
    | uc2 => exact (uc2_correct m r).mpr h.uc2

/-- UC₂ implies UC₁ without restricting the parameter a to be uniform. -/
theorem uc1_of_uc2 {X : Type u} (m r : X → X → Prop) (h : Theory m r) :
    ∀ a, (∀ y, m y a → DESTOriginal.Uniform m r y) → DESTOriginal.Uniform m r a := by
  intro a ha
  let p : Formula 2 := .mem1 0 (Fin.succ 0)
  let v : Fin 1 → X := push a Fin.elim0
  obtain ⟨b,hb⟩ := h.base.comp p (by trivial) v
  have he : ∀ y, r y b ↔ m y a := by
    intro y
    simpa [p,v,Formula.eval] using hb y
  have hu := h.uc2 b (fun y hy => ha y ((he y).mp hy))
  have eq : b = a := h.base.ext1 b a (fun y => (hu y).trans (he y))
  exact eq ▸ hu

theorem standard_induction {X : Type u} (m : X → X → Prop) (num : ℕ → X) (w : X)
    (h : StandardNat m num w) (he : ∀ a b, (∀ y, m y a ↔ m y b) → a = b) :
    ∀ z, DESTOriginal.Zero m z → ∀ P : X → Prop, P z →
      (∀ a, DESTOriginal.Natural m z a → ∀ b, DESTOriginal.Succ m a b → P a → P b) →
      ∀ a, DESTOriginal.Natural m z a → P a := by
  intro z hz P hzP step a ha
  have ez : z = num 0 := he _ _ (fun y => ⟨fun hy => (hz y hy).elim,
    fun hy => (h.zero y hy).elim⟩)
  subst z
  have hind : DESTOriginal.InductiveSet m (num 0) w := by
    refine ⟨(h.omega _).mpr ⟨0,rfl⟩, ?_⟩
    intro b hb
    obtain ⟨n,rfl⟩ := (h.omega b).mp hb
    exact ⟨num (n+1),(h.omega _).mpr ⟨n+1,rfl⟩,h.succ n⟩
  have every (t : X) (ht : DESTOriginal.InductiveSet m (num 0) t) : ∀ n, m (num n) t := by
    intro n
    induction n with
    | zero => exact ht.1
    | succ n ih =>
      obtain ⟨b,hb,hs⟩ := ht.2 (num n) ih
      have e : b = num (n+1) := he _ _ (fun y => (hs y).trans ((h.succ n) y).symm)
      exact e ▸ hb
  have hnat (n : ℕ) : DESTOriginal.Natural m (num 0) (num n) := fun t ht => every t ht n
  have hall : ∀ n, P (num n) := by
    intro n
    induction n with
    | zero => exact hzP
    | succ n ih => exact step _ (hnat n) _ (h.succ n) ih
  obtain ⟨n,rfl⟩ := (h.omega a).mp (ha w hind)
  exact hall n

theorem fragment_model_of_data {X : Type u} [Countable X] (m : X → X → Prop)
    (U : Set X) (qs : List Unary) (D : Set (Set X)) (num : ℕ → X) (w : X)
    (h : HullData m U qs D) (hn : StandardNat m num w) (hc : CollectionData m U D) :
    ∃ r : X → X → Prop, FragmentSat m r qs ∧ (∀ a, DESTOriginal.Uniform m r a ↔ a ∈ U) := by
  classical
  obtain ⟨F,hF,honto,hfix,hself,hmem⟩ := finite_assignment_range m U qs D h
  let r (y a : X) : Prop := y ∈ F a
  have hu (a : X) : DESTOriginal.Uniform m r a ↔ a ∈ U := by
    rw [← hfix a]
    constructor
    · intro he
      ext y
      exact (he y).symm
    · intro he y
      change y ∈ Trace m a ↔ y ∈ F a
      rw [he]
  have ext1 : ∀ a b : X, (∀ y, m y a ↔ m y b) → a = b := by
    intro a b he
    apply h.ext
    ext y
    exact he y
  have ext2 : ∀ a b : X, (∀ y, r y a ↔ r y b) → a = b := by
    intro a b he
    apply hF
    ext y
    exact he y
  refine ⟨r,?_,hu⟩
  intro s ax
  cases ax with
  | ext1 => exact (DESTSemantic.first_extensionality_correct m r).mpr ext1
  | ext2 => exact (DESTSemantic.second_extensionality_correct m r).mpr ext2
  | comp q hq hp =>
    apply (DESTSemantic.comprehension_correct m r q.2).mpr
    intro v
    obtain ⟨a,ha⟩ := honto (Extension m q v) (h.requested_mem q hq v)
    refine ⟨a,fun y => ?_⟩
    change y ∈ F a ↔ q.2.eval m r (push y v)
    rw [ha]
    exact (first_only_eval m r m q.2 hp (push y v)).symm
  | unif q hq hp =>
    apply (DESTSemantic.uniformity_correct m r q.2).mpr
    intro v hv a ha hna
    have he : Extension m q v = F a := by
      ext y
      exact (first_only_eval m r m q.2 hp (push y v)).symm.trans (ha y).symm
    have hprot : Protected m U qs (F a) :=
      ⟨q,hq,v,fun i => (hu (v i)).mp (hv i),he⟩
    apply (hu a).mpr
    by_contra hnot
    exact hna ((ha a).mp (hself a hprot hnot))
  | natInd p =>
    apply (DESTOriginalClosed.induction_correct m r p).mpr
    intro v z hz hb hs
    exact standard_induction m num w hn ext1 z hz (fun a => p.eval m r (push a v)) hb hs
  | uv =>
    apply (uv_correct m r).mpr
    obtain ⟨a,ha,hall⟩ := hc.universal
    exact ⟨a,(hu a).mpr ha,fun y => (((hu a).mpr ha) y).mp (hall y)⟩
  | up =>
    apply (up_correct m r).mpr
    intro a ha
    obtain ⟨p,hp,he⟩ := hc.power a ((hu a).mp ha)
    exact ⟨p,(hu p).mpr hp,fun y => (((hu p).mpr hp) y).symm.trans (he y)⟩
  | uc2 =>
    apply (uc2_correct m r).mpr
    intro a ha
    have hsub : F a ⊆ U := fun y hy => (hu y).mp (ha y hy)
    obtain ⟨b,hb,he⟩ := hc.collection (F a) (hmem a) hsub
    have e : b = a := hF (((hfix b).mpr hb).trans he)
    exact e ▸ (hu b).mpr hb

theorem fragment_mono {qs ts : List Unary} (h : ∀ q ∈ qs, q ∈ ts)
    {s : Sentence} (hs : DESTUC.Fragment qs s) : DESTUC.Fragment ts s := by
  cases hs with
  | ext1 => exact .ext1
  | ext2 => exact .ext2
  | comp q hq hp => exact .comp q (h q hq) hp
  | unif q hq hp => exact .unif q (h q hq) hp
  | natInd p => exact .natInd p
  | uv => exact .uv
  | up => exact .up
  | uc2 => exact .uc2

theorem axiom_in_fragment {s : Sentence} (h : DESTUC.Axiom s) :
    ∃ qs : List Unary, DESTUC.Fragment qs s := by
  cases h with
  | base hb =>
    cases hb with
    | ext1 => exact ⟨[],.ext1⟩
    | ext2 => exact ⟨[],.ext2⟩
    | comp p hp => exact ⟨[⟨_,p⟩],.comp ⟨_,p⟩ (by simp) hp⟩
    | unif p hp => exact ⟨[⟨_,p⟩],.unif ⟨_,p⟩ (by simp) hp⟩
    | natInd p => exact ⟨[],.natInd p⟩
  | uv => exact ⟨[],.uv⟩
  | up => exact ⟨[],.up⟩
  | uc2 => exact ⟨[],.uc2⟩

theorem finite_proof_support {n : ℕ} {p : Formula n} (hd : Derives DESTUC.Axiom p) :
    ∃ qs : List Unary, Derives (DESTUC.Fragment qs) p := by
  induction hd with
  | closedTheory p hp =>
    obtain ⟨qs,hq⟩ := axiom_in_fragment hp
    exact ⟨qs,Derives.closedTheory p hq⟩
  | theory p hp =>
    obtain ⟨qs,hq⟩ := axiom_in_fragment hp
    exact ⟨qs,Derives.theory p hq⟩
  | k p q => exact ⟨[],Derives.k p q⟩
  | s p q r => exact ⟨[],Derives.s p q r⟩
  | classicalRule p => exact ⟨[],Derives.classicalRule p⟩
  | mp h1 h2 ih1 ih2 =>
    obtain ⟨qs,hq⟩ := ih1
    obtain ⟨ts,ht⟩ := ih2
    have l : ∀ s, DESTUC.Fragment qs s → DESTUC.Fragment (qs ++ ts) s :=
      fun _ h => fragment_mono (fun q hq => List.mem_append.mpr (Or.inl hq)) h
    have r : ∀ s, DESTUC.Fragment ts s → DESTUC.Fragment (qs ++ ts) s :=
      fun _ h => fragment_mono (fun q hq => List.mem_append.mpr (Or.inr hq)) h
    exact ⟨qs ++ ts,Derives.mp (derives_mono l hq) (derives_mono r ht)⟩
  | gen h ih =>
    obtain ⟨qs,hq⟩ := ih
    exact ⟨qs,Derives.gen hq⟩
  | inst p i => exact ⟨[],Derives.inst p i⟩
  | dist p q => exact ⟨[],Derives.dist p q⟩
  | vac p => exact ⟨[],Derives.vac p⟩
  | eqRefl i => exact ⟨[],Derives.eqRefl i⟩
  | eqSubst p i j => exact ⟨[],Derives.eqSubst p i j⟩

theorem consistent_of_fragments (h : ∀ qs : List Unary,
    ∃ (X : Type u) (m r : X → X → Prop), Nonempty X ∧ FragmentSat m r qs) :
    DESTUC.Consistent := by
  intro hd
  obtain ⟨qs,hq⟩ := finite_proof_support hd
  obtain ⟨X,m,r,_,hm⟩ := h qs
  exact soundness m r (DESTUC.Fragment qs) hm hq Fin.elim0

end DESTUC
