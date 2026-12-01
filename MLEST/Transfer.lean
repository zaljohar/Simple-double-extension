import MLEST.Reference

noncomputable section

namespace MLEST.Reference
open FirstOrder FirstOrder.Language

-- The finite-stage invariant without metatheoretic countability.
structure Core {A : Type} (m : Membership A) (d : Nat) : Prop where
  ext1 : Ext m 1
  levels : ∀ n, 2 ≤ n → n ≤ d → AtLevel m n
  finiteSets : ∀ n, 1 ≤ n → n ≤ d → FiniteRepAt m n
  universal : ∃ v, ∀ x, m 1 x v
  induction : IndL1 m

theorem coreOf (S : FiniteStage d) : Core S.m d :=
  ⟨S.ext1,S.levels,S.finiteSets,S.universal,S.induction⟩

-- Only these codes are used to axiomatize a stage. Finite representation
-- and the universal object are auxiliary invariants of the construction.
inductive Code (P : Type) where
  | ext (n : Nat)
  | comp (n : Nat) (p : MLEST.Formula P)
  | uniform (n : Nat) (p : MLEST.Formula P)
  | uv (n : Nat)
  | up (n : Nat)
  | uc (n : Nat)
  | ind (p : MLEST.Formula P)
  | univ
  | finite (n : Nat) (l : List P)

def Code.allowed {P : Type} (d : Nat) : Code P → Prop
  | .ext n => 1 ≤ n ∧ n ≤ d
  | .comp n p | .uniform n p => 2 ≤ n ∧ n ≤ d ∧ p.belowLevel n
  | .uv n | .up n | .uc n => 2 ≤ n ∧ n ≤ d
  | .ind p => p.belowLevel 2
  | .univ => True
  | .finite n _ => 1 ≤ n ∧ n ≤ d

noncomputable def Code.formula {P : Type} : Code P → F P
  | .ext n => extF n
  | .comp n p => compF n p
  | .uniform n p => protectedF n p
  | .uv n => uvF n
  | .up n => upF n
  | .uc n => ucF n
  | .ind p => indF p
  | .univ => univF
  | .finite n l => finiteF n l

theorem Code.allowed_mono {P : Type} {d e : Nat} (h : d ≤ e) (c : Code P) :
    c.allowed d → c.allowed e := by
  cases c with
  | ext n | uv n | up n | uc n | finite n _ =>
    exact fun hc => ⟨hc.1, hc.2.trans h⟩
  | comp n p | uniform n p =>
    exact fun hc => ⟨hc.1, hc.2.1.trans h, hc.2.2⟩
  | ind p | univ => exact id

-- Map the finite schema's parameters independently of the bound variables.
theorem core_valid {A P : Type} [L.Structure A] {d : Nat}
    (H : Core (membershipOf A) d) (c : Code P) (hc : c.allowed d) (w : P ⊕ Nat → A) :
    c.formula.Realize w := by
  classical
  cases c with
  | ext n =>
    apply (extF_realize n w).mpr
    by_cases h : n = 1
    · simpa [h] using H.ext1
    · exact (H.levels n (by simp [Code.allowed] at hc; omega) hc.2).ext
  | comp n p =>
    apply (compF_realize n p w).mpr
    exact (H.levels n hc.1 hc.2.1).comp _ ((map_below _ _ _).mpr hc.2.2)
  | uniform n p =>
    apply (protectedF_realize n p w).mpr
    exact (H.levels n hc.1 hc.2.1).uniformity _ ((map_below _ _ _).mpr hc.2.2)
  | uv n => exact (uvF_realize n w).mpr (H.levels n hc.1 hc.2).uv
  | up n => exact (upF_realize n w).mpr (H.levels n hc.1 hc.2).up
  | uc n => exact (ucF_realize n w).mpr (H.levels n hc.1 hc.2).uc
  | ind p => exact (indF_realize p w).mpr (H.induction _ ((map_below _ _ _).mpr hc))
  | univ => exact (univF_realize w).mpr H.universal
  | finite n l =>
    apply (finiteF_realize n l w).mpr
    let t := l.map (w ∘ prm)
    exact H.finiteSets n hc.1 hc.2 {x | x ∈ t} ⟨t,fun _ h => h⟩

noncomputable def ownVal {A : Type} [Nonempty A] : A ⊕ Nat → A :=
  Sum.elim id (fun _ => Classical.choice inferInstance)

@[simp] theorem ownVal_prm {A : Type} [Nonempty A] : (ownVal : A ⊕ Nat → A) ∘ prm = id := rfl

theorem core_of_valid {A : Type} [Nonempty A] [L.Structure A] {d : Nat} (hd : 1 ≤ d)
    (H : ∀ (P : Type) (c : Code P), c.allowed d → ∀ w : P ⊕ Nat → A, c.formula.Realize w) :
    Core (membershipOf A) d := by
  classical
  let w : A ⊕ Nat → A := ownVal
  have hw : w ∘ prm = id := ownVal_prm
  refine ⟨?_,?_,?_,?_,?_⟩
  · exact (extF_realize 1 w).mp (H A (.ext 1) ⟨le_rfl,hd⟩ w)
  · intro n hn hnd
    refine ⟨?_,?_,?_,?_,?_,?_⟩
    · exact (extF_realize n w).mp (H A (.ext n) ⟨by omega,hnd⟩ w)
    · intro p hp
      have h := (compF_realize n p w).mp (H A (.comp n p) ⟨hn,hnd,hp⟩ w)
      simpa [hw] using h
    · intro p hp
      have h := (protectedF_realize n p w).mp (H A (.uniform n p) ⟨hn,hnd,hp⟩ w)
      simpa [hw] using h
    · exact (uvF_realize n w).mp (H A (.uv n) ⟨hn,hnd⟩ w)
    · exact (upF_realize n w).mp (H A (.up n) ⟨hn,hnd⟩ w)
    · exact (ucF_realize n w).mp (H A (.uc n) ⟨hn,hnd⟩ w)
  · intro n hn hnd s hs
    obtain ⟨l,hl⟩ := hs
    let t := l.filter (fun x => decide (x ∈ s))
    have ht : ∀ x, x ∈ t ↔ x ∈ s := by
      intro x
      constructor
      · intro hx
        have hh : x ∈ l ∧ x ∈ s := by simpa [t,List.mem_filter] using hx
        exact hh.2
      · intro hx
        have hh : x ∈ l ∧ x ∈ s := ⟨hl x hx,hx⟩
        simpa [t,List.mem_filter] using hh
    obtain ⟨a,ha⟩ := (finiteF_realize n t w).mp (H A (.finite n t) ⟨hn,hnd⟩ w)
    exact ⟨a,fun x => (ha x).trans (by simpa [hw] using ht x)⟩
  · exact (univF_realize w).mp (H A .univ trivial w)
  · intro p hp
    have h := (indF_realize p w).mp (H A (.ind p) hp w)
    simpa [hw] using h

-- Every finite stage is infinite: if all points were in a finite list,
-- the first-membership Russell subset would be represented.
theorem core_not_covered {A : Type} {m : Membership A} {d : Nat} (hd : 1 ≤ d)
    (H : Core m d) : ¬ Covered (Set.univ : Set A) := by
  rintro ⟨l,hl⟩
  let s : Set A := {x | ¬ m 1 x x}
  obtain ⟨a,ha⟩ := H.finiteSets 1 le_rfl hd s ⟨l,fun x _ => hl x (by trivial)⟩
  have h : m 1 a a ↔ ¬ m 1 a a := ha a
  tauto

-- Transfer along an elementary embedding (including elementary submodels).
theorem core_down {A B : Type} [Nonempty A] [L.Structure A] [L.Structure B]
    {d : Nat} (hd : 1 ≤ d) (f : L.ElementaryEmbedding A B) (H : Core (membershipOf B) d) :
    Core (membershipOf A) d := by
  apply core_of_valid hd
  intro P c hc w
  exact (f.map_formula c.formula w).mp (core_valid H c hc (f ∘ w))

-- For the final ultraproduct, every fixed code holds on an eventual tail.
end MLEST.Reference
