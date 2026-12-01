import MLEST.Limit

/-! A syntactic reference theory and an explicit classical deduction calculus.
The calculus uses variable-only terms (the language has no function symbols).
Its quantifier rules use a fresh sum variable, avoiding capture. Consistency
is non-derivability of falsity, not a renamed model existence proposition. -/
noncomputable section
namespace MLEST.Reference
open scoped Classical
open FirstOrder FirstOrder.Language

def Code.target {P : Type} : Code P → Prop
  | .ext n => 1 ≤ n
  | .comp n p | .uniform n p => 2 ≤ n ∧ p.belowLevel n
  | .uv n | .up n | .uc n => 2 ≤ n
  | .ind p => p.belowLevel 2
  | .univ | .finite _ _ => False

-- The auxiliary finite-representation and universal invariants are not axioms.
theorem target_valid {A P : Type} [L.Structure A]
    (H : Theory (membershipOf A)) (c : Code P) (hc : c.target) (w : P ⊕ Nat → A) :
    c.formula.Realize w := by
  classical
  cases c with
  | ext n =>
    apply (extF_realize n w).mpr
    by_cases h : n = 1
    · simpa [h] using H.ext1
    · exact (H.levels n (by simp [Code.target] at hc; omega)).ext
  | comp n p =>
    exact (compF_realize n p w).mpr ((H.levels n hc.1).comp _ ((map_below _ _ _).mpr hc.2))
  | uniform n p =>
    exact (protectedF_realize n p w).mpr ((H.levels n hc.1).uniformity _ ((map_below _ _ _).mpr hc.2))
  | uv n => exact (uvF_realize n w).mpr (H.levels n hc).uv
  | up n => exact (upF_realize n w).mpr (H.levels n hc).up
  | uc n => exact (ucF_realize n w).mpr (H.levels n hc).uc
  | ind p => exact (indF_realize p w).mpr (H.induction _ ((map_below _ _ _).mpr hc))
  | univ => exact False.elim hc
  | finite n l => exact False.elim hc

-- Standard finite-free-variable universal closure.
noncomputable def closeF {α : Type} (p : L.Formula α) : L.Sentence := by
  classical
  exact p.not.exClosure.not

theorem realize_exclosure {α A : Type} [DecidableEq α] [Nonempty A] [L.Structure A] (p : L.Formula α) :
    A ⊨ p.exClosure ↔ ∃ w : α → A, p.Realize w := by
  classical
  rw [Formula.realize_exClosure]
  constructor
  · rintro ⟨u,hu⟩
    let w : α → A := fun a => if h : a ∈ p.freeVarFinset then u ⟨a,h⟩ else Classical.choice inferInstance
    have hw : ∀ a : ↥p.freeVarFinset, u a = w a := by intro a; simp [w,a.property]
    refine ⟨w,?_⟩
    exact (BoundedFormula.realize_restrictFreeVar (φ := p) (f := id) w hw).mp hu
  · rintro ⟨w,hw⟩
    refine ⟨w ∘ Subtype.val,?_⟩
    exact (BoundedFormula.realize_restrictFreeVar (φ := p) (f := id) w (fun _ => rfl)).mpr hw

theorem closeF_realize {α A : Type} [Nonempty A] [L.Structure A] (p : L.Formula α) :
    A ⊨ closeF p ↔ ∀ w : α → A, p.Realize w := by
  classical
  simp only [closeF,Sentence.realize_not,realize_exclosure,Formula.realize_not,not_exists,not_not]

-- Finite syntax with natural-number parameter labels. No non-object-language
-- assumptions (such as the elementary enlargement) appear in this theory.
def referenceTheory : L.Theory := {s | ∃ c : Code Nat, c.target ∧ s = closeF c.formula}

theorem reference_model {A : Type} [Nonempty A] [L.Structure A]
    (H : Theory (membershipOf A)) : ∀ s ∈ referenceTheory, A ⊨ s := by
  intro s hs
  obtain ⟨c,hc,rfl⟩ := hs
  exact (closeF_realize c.formula).mpr (target_valid H c hc)

-- Finite parameter support: every instance with actual object parameters
-- is an instance of the natural-number-labelled reference schema.
def termParams {A : Type} : MLEST.Term A → List A
  | .var _ => []
  | .par a => [a]

def formulaParams {A : Type} : MLEST.Formula A → List A
  | .eq a b | .mem _ a b => termParams a ++ termParams b
  | .neg p | .all _ p | .ex _ p => formulaParams p
  | .conj p q | .disj p q | .impl p q | .iff p q => formulaParams p ++ formulaParams q

theorem params_good {A : Type} (p : MLEST.Formula A) :
    p.good (fun a => a ∈ formulaParams p) := by
  have ht (t : MLEST.Term A) : t.good (fun a => a ∈ termParams t) := by
    cases t <;> simp [MLEST.Term.good,termParams]
  induction p with
  | eq a b | mem _ a b =>
    exact ⟨Term.good_mono (fun _ h => List.mem_append.mpr (Or.inl h)) a (ht a),
      Term.good_mono (fun _ h => List.mem_append.mpr (Or.inr h)) b (ht b)⟩
  | neg p ih | all _ p ih | ex _ p ih => exact ih
  | conj p q ihp ihq | disj p q ihp ihq | impl p q ihp ihq | iff p q ihp ihq =>
    exact ⟨Formula.good_mono (fun _ h => List.mem_append.mpr (Or.inl h)) p ihp,
      Formula.good_mono (fun _ h => List.mem_append.mpr (Or.inr h)) q ihq⟩

noncomputable def label {A : Type} (a : A) : List A → Nat
  | [] => 0
  | b :: l => if a = b then 0 else label a l + 1

def decode {A : Type} (default : A) : List A → Nat → A
  | [], _ => default
  | b :: _, 0 => b
  | _ :: l, n+1 => decode default l n

theorem decode_label {A : Type} (default a : A) (l : List A) (h : a ∈ l) :
    decode default l (label a l) = a := by
  classical
  induction l with
  | nil => simp at h
  | cons b l ih =>
    by_cases he : a = b
    · simp [label,decode,he]
    · have hl := (List.mem_cons.mp h).resolve_left he
      simp [label,decode,he,ih hl]

theorem recode {A : Type} [Nonempty A] (p : MLEST.Formula A) :
    ∃ q : MLEST.Formula Nat, ∃ f : Nat → A,
      mapFormula f q = p ∧ ∀ n, q.belowLevel n ↔ p.belowLevel n := by
  let l := formulaParams p
  let g : A → Nat := fun a => label a l
  let f := decode (Classical.choice (inferInstance : Nonempty A)) l
  refine ⟨mapFormula g p,f,?_,fun n => map_below g p n⟩
  rw [map_comp]
  exact map_fixed _ p (Formula.good_mono (fun a ha => decode_label _ a l ha) p (params_good p))

theorem frozen_of_reference_model {A : Type} [Nonempty A] [L.Structure A]
    (hT : ∀ s ∈ referenceTheory, A ⊨ s) : Theory (membershipOf A) := by
  classical
  have H (c : Code Nat) (hc : c.target) (w : Nat ⊕ Nat → A) : c.formula.Realize w :=
    (closeF_realize c.formula).mp (hT _ ⟨c,hc,rfl⟩) w
  let w : Nat ⊕ Nat → A := fun _ => Classical.choice inferInstance
  refine ⟨(extF_realize 1 w).mp (H (.ext 1) le_rfl w),?_,?_⟩
  · intro n hn
    refine ⟨(extF_realize n w).mp (H (.ext n) (Nat.le_trans (by decide : 1 ≤ 2) hn) w),?_,?_,
      (uvF_realize n w).mp (H (.uv n) hn w),
      (upF_realize n w).mp (H (.up n) hn w),
      (ucF_realize n w).mp (H (.uc n) hn w)⟩
    · intro p hp
      obtain ⟨q,f,hq,hb⟩ := recode p
      let w' : Nat ⊕ Nat → A := Sum.elim f (fun _ => Classical.choice inferInstance)
      have hw : w' ∘ prm = f := rfl
      simpa [hw,hq] using (compF_realize n q w').mp (H (.comp n q) ⟨hn,(hb n).mpr hp⟩ w')
    · intro p hp
      obtain ⟨q,f,hq,hb⟩ := recode p
      let w' : Nat ⊕ Nat → A := Sum.elim f (fun _ => Classical.choice inferInstance)
      have hw : w' ∘ prm = f := rfl
      simpa [hw,hq] using (protectedF_realize n q w').mp (H (.uniform n q) ⟨hn,(hb n).mpr hp⟩ w')
  · intro p hp
    obtain ⟨q,f,hq,hb⟩ := recode p
    let w' : Nat ⊕ Nat → A := Sum.elim f (fun _ => Classical.choice inferInstance)
    have hw : w' ∘ prm = f := rfl
    simpa [hw,hq] using (indF_realize q w').mp (H (.ind q) ((hb 2).mpr hp) w')

theorem reference_model_iff {A : Type} [Nonempty A] [L.Structure A] :
    (∀ s ∈ referenceTheory, A ⊨ s) ↔ Theory (membershipOf A) :=
  ⟨frozen_of_reference_model,reference_model⟩

-- Explicit proof calculus over Mathlib's syntax. Every rule has a finite
-- number of premises. Axiom membership is a syntactic predicate.
inductive Derives : (α : Type) → List (L.Formula α) → L.Formula α → Prop where
  | hyp {α Γ p} : p ∈ Γ → Derives α Γ p
  | ax {α Γ} (s : L.Sentence) : s ∈ referenceTheory → Derives α Γ (s.relabel Empty.elim)
  | impI {α Γ p q} : Derives α (p :: Γ) q → Derives α Γ (p.imp q)
  | impE {α Γ p q} : Derives α Γ (p.imp q) → Derives α Γ p → Derives α Γ q
  | botE {α Γ p} : Derives α Γ ⊥ → Derives α Γ p
  | classicalRule {α Γ p} : Derives α (p.not :: Γ) ⊥ → Derives α Γ p
  | allI {α Γ} {p : L.Formula (α ⊕ Unit)} :
      Derives (α ⊕ Unit) (Γ.map (fun q => q.relabel Sum.inl)) p →
      Derives α Γ (Formula.iAlls Unit p)
  | allE {α Γ} {p : L.Formula (α ⊕ Unit)} (x : α) :
      Derives α Γ (Formula.iAlls Unit p) →
      Derives α Γ (p.relabel (Sum.elim id (fun _ => x)))
  -- Ordinary first-order domains are nonempty. An unused free variable
  -- can be discharged even when the outer variable type is Empty.
  | freshE {α Γ p} :
      Derives (α ⊕ Unit) (Γ.map (fun q => q.relabel Sum.inl)) (p.relabel Sum.inl) →
      Derives α Γ p
  | eqRefl {α Γ} (x : α) : Derives α Γ (atomEq x x)
  | eqSubst {α Γ} (x y : α) (p : L.Formula (α ⊕ Unit)) :
      Derives α Γ (atomEq x y) →
      Derives α Γ (p.relabel (Sum.elim id (fun _ => x))) →
      Derives α Γ (p.relabel (Sum.elim id (fun _ => y)))

theorem derives_sound {A : Type} [Nonempty A] [L.Structure A]
    (hT : ∀ s ∈ referenceTheory, A ⊨ s) {α : Type} {Γ : List (L.Formula α)} {p : L.Formula α}
    (h : Derives α Γ p) : ∀ w : α → A, (∀ q ∈ Γ, q.Realize w) → p.Realize w := by
  classical
  induction h with
  | hyp hp => exact fun w hw => hw _ hp
  | ax s hs =>
    intro w _
    rw [Formula.realize_relabel]
    have he : w ∘ (Empty.elim : Empty → _) = Empty.elim := by funext x; exact x.elim
    rw [he]
    have hd : (Empty.elim : Empty → A) = default := by
      funext a
      exact a.elim
    rw [hd]
    exact hT s hs
  | impI h ih =>
    intro w hw
    apply Formula.realize_imp.mpr
    intro hp
    apply ih w
    intro q hq
    rcases List.mem_cons.mp hq with rfl | hq
    · exact hp
    · exact hw q hq
  | impE h₁ h₂ ih₁ ih₂ =>
    intro w hw
    exact (Formula.realize_imp.mp (ih₁ w hw)) (ih₂ w hw)
  | botE h ih =>
    intro w hw
    exact False.elim (Formula.realize_bot.mp (ih w hw))
  | classicalRule h ih =>
    intro w hw
    by_contra hn
    apply Formula.realize_bot.mp (ih w ?_)
    intro q hq
    rcases List.mem_cons.mp hq with rfl | hq
    · exact Formula.realize_not.mpr hn
    · exact hw q hq
  | allI h ih =>
    intro w hw
    apply Formula.realize_iAlls.mpr
    intro z
    apply ih (Sum.elim w z)
    intro q hq
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hq
    simpa [Formula.realize_relabel,Function.comp_def] using hw r hr
  | allE x h ih =>
    intro w hw
    rw [Formula.realize_relabel]
    have hval : w ∘ Sum.elim id (fun _ : Unit => x) = Sum.elim w (fun _ => w x) := by
      funext z
      cases z <;> rfl
    rw [hval]
    exact (Formula.realize_iAlls.mp (ih w hw)) (fun _ => w x)
  | freshE h ih =>
    intro w hw
    let z : Unit → A := fun _ => Classical.choice inferInstance
    have hh := ih (Sum.elim w z)
    simp only [Formula.realize_relabel, Sum.elim_comp_inl] at hh
    apply hh
    intro q hq
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hq
    simpa only [Formula.realize_relabel, Sum.elim_comp_inl] using hw r hr
  | eqRefl x => intro w hw; simp
  | eqSubst x y p h₁ h₂ ih₁ ih₂ =>
    intro w hw
    have hxy := (eq_realize x y w).mp (ih₁ w hw)
    have hval : w ∘ Sum.elim id (fun _ : Unit => x) = w ∘ Sum.elim id (fun _ : Unit => y) := by
      funext z
      cases z <;> simp [Function.comp_def,hxy]
    rw [Formula.realize_relabel,← hval,← Formula.realize_relabel]
    exact ih₂ w hw

end MLEST.Reference

namespace MLEST
open FirstOrder FirstOrder.Language

def ReferenceConsistent : Prop := ¬ Reference.Derives Empty [] (⊥ : Reference.L.Formula Empty)

theorem reference_consistent : ReferenceConsistent := by
  intro h
  obtain ⟨A,ne,m,T⟩ := exists_model
  letI : Nonempty A := ne
  letI : Reference.L.Structure A := Reference.structureOf m
  have hm : Theory (Reference.membershipOf A) := by simpa using T
  have hfalse := Reference.derives_sound (Reference.reference_model hm) h (Empty.elim : Empty → A)
    (fun q hq => by simp at hq)
  exact Formula.realize_bot.mp hfalse

end MLEST
