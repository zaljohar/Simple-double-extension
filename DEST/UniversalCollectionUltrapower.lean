import DEST.UniversalCollectionRefinement

/-! A restricted ultrapower using the refining supports from the preceding
module. Only the selected internal functions occur in its domain. The
truth-set decision and witness-selection hypotheses are local properties of
that family, not elementary-extension or omega-standardness assumptions. -/
set_option autoImplicit false
set_option maxHeartbeats 0
universe u v
namespace DESTUC
namespace RankConstruction
open DESTReference

namespace Chain
variable {I : Type u} {A : Type v} (C : Chain I) (F : Set (I → A))

abbrev Internal := ↥F

def modEq (f g : Internal F) : Prop := C.Large (fun i => f.val i = g.val i)

def modSetoid : Setoid (Internal F) where
  r := C.modEq F
  iseqv := ⟨fun f => C.of_all (fun _ => rfl),
    fun h => C.upward h (fun _ e => e.symm),
    fun h h' => C.upward (C.both h h') (fun _ e => e.1.trans e.2)⟩

abbrev Ultra := Quotient (C.modSetoid F)

def cls (f : Internal F) : C.Ultra F := Quotient.mk (C.modSetoid F) f

theorem cls_eq (f g : Internal F) : C.cls F f = C.cls F g ↔ C.modEq F f g :=
  ⟨@Quotient.exact _ (C.modSetoid F) f g, @Quotient.sound _ (C.modSetoid F) f g⟩

theorem cls_surjective : Function.Surjective (C.cls F) := by
  intro a
  refine Quotient.inductionOn a ?_
  intro f
  exact ⟨f,rfl⟩

/-- Relations descend to the quotient. Existential representatives avoid
any reliance on definitional equality of chosen quotient representatives. -/
def rel (r : A → A → Prop) (a b : C.Ultra F) : Prop :=
  ∃ f g : Internal F, C.cls F f = a ∧ C.cls F g = b ∧
    C.Large (fun i => r (f.val i) (g.val i))

theorem rel_cls (r : A → A → Prop) (f g : Internal F) :
    C.rel F r (C.cls F f) (C.cls F g) ↔ C.Large (fun i => r (f.val i) (g.val i)) := by
  constructor
  · rintro ⟨a,b,ha,hb,hr⟩
    have h₁ := (C.cls_eq F a f).mp ha
    have h₂ := (C.cls_eq F b g).mp hb
    exact C.upward (C.both hr (C.both h₁ h₂)) (fun i h => by
      have hh := h.1
      rw [h.2.1,h.2.2] at hh
      exact hh)
  · intro h
    exact ⟨f,g,rfl,rfl,h⟩

/-- Constant functions provide the canonical embedding. -/
def const (hc : ∀ a : A, (fun _ : I => a) ∈ F) (a : A) : Internal F :=
  ⟨fun _ => a,hc a⟩

theorem const_injective (hc : ∀ a : A, (fun _ : I => a) ∈ F) :
    Function.Injective (fun a => C.cls F (const F hc a)) := by
  intro a b h
  obtain ⟨n,hn⟩ := (C.cls_eq F (const F hc a) (const F hc b)).mp h
  obtain ⟨i,hi⟩ := C.inhabited_support n
  exact hn i hi

/-- Every pointwise truth set that occurs in the restricted function family
must be decided by the relative filter. -/
def DecidesTruth (m₁ m₂ : A → A → Prop) : Prop :=
  ∀ {n : ℕ} (p : Formula n) (e : Fin n → Internal F),
    C.Large (fun i => p.eval m₁ m₂ (fun j => (e j).val i)) ∨
    C.Large (fun i => ¬ p.eval m₁ m₂ (fun j => (e j).val i))

/-- The restricted family contains a counterexample-selection function
whenever counterexamples exist pointwise. This is the internal Choice /
Collection step needed for quantifier transfer. -/
def CounterSelection (m₁ m₂ : A → A → Prop) : Prop :=
  ∀ {n : ℕ} (p : Formula (n+1)) (e : Fin n → Internal F),
    ∃ f : Internal F, ∀ i : I,
      (∃ a : A, ¬ p.eval m₁ m₂ (push a (fun j => (e j).val i))) →
      ¬ p.eval m₁ m₂ (push (f.val i) (fun j => (e j).val i))

/-- Restricted Łoś theorem for the actual de Bruijn reference formulas.
This proof includes implication and both directions of the universal
quantifier, rather than postulating elementarity. -/
theorem los (m₁ m₂ : A → A → Prop)
    (hd : C.DecidesTruth F m₁ m₂) (hw : CounterSelection F m₁ m₂)
    {n : ℕ} (p : Formula n) (e : Fin n → Internal F) :
    p.eval (C.rel F m₁) (C.rel F m₂) (fun j => C.cls F (e j)) ↔
      C.Large (fun i => p.eval m₁ m₂ (fun j => (e j).val i)) := by
  classical
  induction p with
  | bot =>
    change False ↔ C.Large (fun _ => False)
    exact ⟨False.elim,C.not_false⟩
  | eq i j => exact C.cls_eq F (e i) (e j)
  | mem1 i j => exact C.rel_cls F m₁ (e i) (e j)
  | mem2 i j => exact C.rel_cls F m₂ (e i) (e j)
  | imp p q ihp ihq =>
    change (p.eval _ _ _ → q.eval _ _ _) ↔ C.Large (fun i =>
      p.eval m₁ m₂ (fun j => (e j).val i) → q.eval m₁ m₂ (fun j => (e j).val i))
    rw [ihp e,ihq e]
    exact (C.implication (hd p e)).symm
  | all p ih =>
    have transfer (f : Internal F) :
        p.eval (C.rel F m₁) (C.rel F m₂) (push (C.cls F f) (fun j => C.cls F (e j))) ↔
          C.Large (fun i => p.eval m₁ m₂ (push (f.val i) (fun j => (e j).val i))) := by
      have h₁ : (fun j => C.cls F (push f e j)) = push (C.cls F f) (fun j => C.cls F (e j)) := by
        funext j
        refine Fin.cases ?_ (fun k => ?_) j <;> simp
      have h₂ (i : I) : (fun j => (push f e j).val i) = push (f.val i) (fun j => (e j).val i) := by
        funext j
        refine Fin.cases ?_ (fun k => ?_) j <;> simp
      simpa only [h₁,h₂] using (ih (push f e))
    change (∀ a : C.Ultra F, p.eval _ _ (push a (fun j => C.cls F (e j)))) ↔
      C.Large (fun i => ∀ a : A, p.eval m₁ m₂ (push a (fun j => (e j).val i)))
    constructor
    · intro h
      rcases hd (.all p) e with hp | hn
      · exact hp
      · exfalso
        obtain ⟨f,hf⟩ := hw p e
        have hbad : C.Large (fun i => ¬ p.eval m₁ m₂ (push (f.val i) (fun j => (e j).val i))) := by
          apply C.upward hn
          intro i hi
          apply hf i
          exact not_forall.mp hi
        exact C.incompatible ((transfer f).mp (h (C.cls F f))) hbad
    · intro h a
      obtain ⟨f,rfl⟩ := C.cls_surjective F a
      apply (transfer f).mpr
      exact C.upward h (fun i hi => hi (f.val i))

/-- Constants are elementary once truth sets and witness selection are
supplied. No general ambient elementary substructure is assumed here. -/
theorem elementary_constants (m₁ m₂ : A → A → Prop)
    (hd : C.DecidesTruth F m₁ m₂) (hw : CounterSelection F m₁ m₂)
    (hc : ∀ a : A, (fun _ : I => a) ∈ F)
    {n : ℕ} (p : Formula n) (e : Fin n → A) :
    p.eval (C.rel F m₁) (C.rel F m₂) (fun j => C.cls F (const F hc (e j))) ↔
      p.eval m₁ m₂ e := by
  rw [C.los F m₁ m₂ hd hw p (fun j => const F hc (e j))]
  constructor
  · rintro ⟨n,hn⟩
    obtain ⟨i,hi⟩ := C.inhabited_support n
    exact hn i hi
  · intro h
    exact C.of_all (fun _ => h)

/-- The actual preservation-of-omega lemma. A normalization test for each
internal function has eventually constant value; when its original values
are in omega the test recovers the standard numeral. -/
theorem omega_standard (m : A → A → Prop) (num : ℕ → A) (w : A)
    (hc : ∀ a : A, (fun _ : I => a) ∈ F)
    (hω : ∀ a, m a w ↔ ∃ n : ℕ, num n = a)
    (test : Internal F → I → ℕ)
    (recover : ∀ (f : Internal F) i, m (f.val i) w → num (test f i) = f.val i)
    (hconst : ∀ f : Internal F, ∃ n : ℕ, C.Large (fun i => test f i = n)) :
    ∀ a : C.Ultra F, C.rel F m a (C.cls F (const F hc w)) ↔
      ∃ n : ℕ, C.cls F (const F hc (num n)) = a := by
  intro a
  obtain ⟨f,rfl⟩ := C.cls_surjective F a
  rw [C.rel_cls]
  constructor
  · intro h
    obtain ⟨n,hn⟩ := hconst f
    refine ⟨n,(C.cls_eq F _ _).mpr ?_⟩
    apply C.upward (C.both h hn)
    intro i hi
    have he := recover f i hi.1
    rw [hi.2] at he
    exact he
  · rintro ⟨n,hn⟩
    have he := (C.cls_eq F _ _).mp hn
    exact C.upward he (fun i hi => (hω _).mpr ⟨n,hi⟩)

theorem ultra_countable (hF : F.Countable) : Countable (C.Ultra F) := by
  letI : Countable (Internal F) := hF
  exact Function.Surjective.countable (C.cls_surjective F)

end Chain

namespace RefinementBasis
variable {I : Type u} [LinearOrder I] (B : RefinementBasis I)

/-- The quotient contains strictly descending ordinal classes, with the
same relative filter used for the natural-valued tests. -/
noncomputable def ordinalClass (n : ℕ) : B.chain.Ultra B.ordinalFunctions :=
  B.chain.cls B.ordinalFunctions ⟨(B.run n).index,B.all_indices_internal n⟩

theorem ordinalClass_descending (n : ℕ) :
    B.chain.rel B.ordinalFunctions (· < ·) (B.ordinalClass (n+1)) (B.ordinalClass n) := by
  unfold ordinalClass
  rw [Chain.rel_cls]
  exact B.descending_modulo n

/-- Connect the refinement's event enumeration to the truth-decision
hypothesis in the restricted Łoś theorem. -/
theorem truth_from_events {A : Type v} (F : Set (I → A)) (m₁ m₂ : A → A → Prop)
    (h : ∀ {n : ℕ} (p : Formula n) (e : Fin n → Chain.Internal F),
      ∃ k, ∀ i, i ∈ B.events k ↔ p.eval m₁ m₂ (fun j => (e j).val i)) :
    B.chain.DecidesTruth F m₁ m₂ := by
  intro n p e
  obtain ⟨k,hk⟩ := h p e
  rcases B.decides k with hy | hn
  · exact Or.inl (B.chain.upward hy (fun i hi => (hk i).mp hi))
  · exact Or.inr (B.chain.upward hn (fun i hi ht => hi ((hk i).mpr ht)))

/-- Connect the normalization maps to the natural-test enumeration. -/
theorem constants_from_tests {A : Type v} (F : Set (I → A))
    (test : Chain.Internal F → I → ℕ)
    (h : ∀ f, ∃ k, test f = B.natTests k) :
    ∀ f : Chain.Internal F, ∃ n : ℕ, B.chain.Large (fun i => test f i = n) := by
  intro f
  obtain ⟨k,hk⟩ := h f
  rw [hk]
  exact B.constant_nat k

/-- Put the descending sequence in the *same* ambient ultrapower used
for omega-standardness. The pointwise lift can be the increasing sequence
of reflecting rank stages in the original set-theoretic construction. -/
noncomputable def ambientStage {A : Type v} (F : Set (I → A)) (lift : I → A)
    (hF : ∀ f ∈ B.ordinalFunctions, (fun i => lift (f i)) ∈ F) (n : ℕ) :
    B.chain.Ultra F :=
  B.chain.cls F ⟨fun i => lift ((B.run n).index i),hF _ (B.all_indices_internal n)⟩

theorem ambientStage_descending {A : Type v} (F : Set (I → A)) (lift : I → A)
    (hF : ∀ f ∈ B.ordinalFunctions, (fun i => lift (f i)) ∈ F)
    (r : A → A → Prop) (hr : ∀ i j, i < j → r (lift i) (lift j)) (n : ℕ) :
    B.chain.rel F r (B.ambientStage F lift hF (n+1)) (B.ambientStage F lift hF n) := by
  unfold ambientStage
  rw [Chain.rel_cls]
  exact B.chain.upward (B.descending_modulo n) (fun _ hi => hr _ _ hi)

/-- Any fixed first-order property shared by all the base reflecting
stages transfers to each stage in the ambient ultrapower. Parameters are
using constant functions. This is the bridge for the finite rank-frame formulas,
once those formulas and their local resource proofs are supplied. -/
theorem ambientStage_transfer {A : Type v} (F : Set (I → A)) (lift : I → A)
    (hF : ∀ f ∈ B.ordinalFunctions, (fun i => lift (f i)) ∈ F)
    (m₁ m₂ : A → A → Prop)
    (hd : B.chain.DecidesTruth F m₁ m₂) (hw : Chain.CounterSelection F m₁ m₂)
    (hc : ∀ a : A, (fun _ : I => a) ∈ F)
    {k : ℕ} (p : Formula (k+1)) (v : Fin k → A)
    (hp : ∀ i, p.eval m₁ m₂ (push (lift i) v)) (n : ℕ) :
    p.eval (B.chain.rel F m₁) (B.chain.rel F m₂)
      (push (B.ambientStage F lift hF n) (fun j => B.chain.cls F (Chain.const F hc (v j)))) := by
  let f : Chain.Internal F := ⟨fun i => lift ((B.run n).index i),hF _ (B.all_indices_internal n)⟩
  let e : Fin k → Chain.Internal F := fun j => Chain.const F hc (v j)
  have he : (fun j => B.chain.cls F (push f e j)) =
      push (B.ambientStage F lift hF n) (fun j => B.chain.cls F (Chain.const F hc (v j))) := by
    funext j
    refine Fin.cases ?_ (fun k => ?_) j <;> simp [f,e,ambientStage]
  rw [← he]
  apply (B.chain.los F m₁ m₂ hd hw p (push f e)).mpr
  apply B.chain.of_all
  intro i
  have henv : (fun j => (push f e j).val i) = push (lift ((B.run n).index i)) v := by
    funext j
    refine Fin.cases ?_ (fun k => ?_) j <;> simp [f,e,Chain.const]
  rw [henv]
  exact hp _

/-- Combined local-resource endpoint: a countable elementary extension
with standard omega and descending stages, all on one carrier. This is
strictly below the desired RankFramesExist theorem; the local resources
must still be realized and rank-frame fields transferred. -/
theorem elementary_omega_descending {A : Type v} (F : Set (I → A)) (hCount : F.Countable)
    (m₁ m₂ : A → A → Prop) (num : ℕ → A) (w : A)
    (hc : ∀ a : A, (fun _ : I => a) ∈ F)
    (hω : ∀ a, m₁ a w ↔ ∃ n : ℕ, num n = a)
    (hevent : ∀ {n : ℕ} (p : Formula n) (e : Fin n → Chain.Internal F),
      ∃ k, ∀ i, i ∈ B.events k ↔ p.eval m₁ m₂ (fun j => (e j).val i))
    (hw : Chain.CounterSelection F m₁ m₂)
    (test : Chain.Internal F → I → ℕ)
    (recover : ∀ (f : Chain.Internal F) i, m₁ (f.val i) w → num (test f i) = f.val i)
    (htest : ∀ f, ∃ k, test f = B.natTests k)
    (lift : I → A) (hlift : ∀ f ∈ B.ordinalFunctions, (fun i => lift (f i)) ∈ F)
    (horder : ∀ i j, i < j → m₂ (lift i) (lift j)) :
    ∃ (N : Type (max u v)) (r₁ r₂ : N → N → Prop) (j : A → N) (γ : ℕ → N),
      Countable N ∧ Function.Injective j ∧
      (∀ {n : ℕ} (p : Formula n) (e : Fin n → A),
        p.eval r₁ r₂ (fun k => j (e k)) ↔ p.eval m₁ m₂ e) ∧
      (∀ a, r₁ a (j w) ↔ ∃ n : ℕ, j (num n) = a) ∧
      (∀ n, r₂ (γ (n+1)) (γ n)) := by
  have hd : B.chain.DecidesTruth F m₁ m₂ :=
    B.truth_from_events F m₁ m₂ (fun p e => hevent p e)
  refine ⟨B.chain.Ultra F,B.chain.rel F m₁,B.chain.rel F m₂,
    (fun a => B.chain.cls F (Chain.const F hc a)),B.ambientStage F lift hlift,
    B.chain.ultra_countable F hCount,B.chain.const_injective F hc,?_,?_,?_⟩
  · intro n p e
    exact B.chain.elementary_constants F m₁ m₂ hd hw hc p e
  · exact B.chain.omega_standard F m₁ num w hc hω test recover (B.constants_from_tests F test htest)
  · exact B.ambientStage_descending F lift hlift m₂ horder

end RefinementBasis
end RankConstruction
end DESTUC
