import MLEST.Base
import Mathlib.ModelTheory.Satisfiability
import Mathlib.ModelTheory.Encoding

/-! Reification in the independent Mathlib first-order syntax.
Index 0 is an auxiliary symbol used only by the enlargement; no target
formula or axiom uses it. Parameter labels are universally valued.
No substitution of an object-language variable for a binder is performed. -/
noncomputable section

namespace MLEST.Reference
open scoped Classical
open FirstOrder
open FirstOrder.Language

inductive Rel : Nat → Type where
  | mem : Nat → Rel 2

abbrev L : Language := { Functions := fun _ => Empty, Relations := Rel }

instance : Countable (Σ n, Rel n) := by
  apply Function.Injective.countable (f := fun a : Σ n, Rel n => match a with | ⟨_, .mem n⟩ => n)
  rintro ⟨_, a⟩ ⟨_, b⟩ h
  cases a; cases b
  cases h
  rfl

instance : Countable (Σ n, L.Functions n) := by
  apply Function.Injective.countable (f := fun _ : Σ n, L.Functions n => (0 : Nat))
  rintro ⟨_, a⟩
  exact a.elim

instance : Countable L.Symbols := by
  change Countable ((Σ n, L.Functions n) ⊕ (Σ n, Rel n))
  infer_instance

theorem language_countable : L.card ≤ Cardinal.aleph0 := by
  exact Cardinal.mk_le_aleph0_iff.mpr (inferInstance : Countable L.Symbols)

def structureOf {A : Type} (m : Membership A) : L.Structure A where
  funMap f := f.elim
  RelMap r := match r with | .mem n => fun v => m n (v 0) (v 1)

def membershipOf (A : Type) [L.Structure A] : Membership A :=
  fun n a b => Structure.RelMap (L := L) (.mem n) ![a,b]

@[simp] theorem membership_structure {A : Type} (m : Membership A) :
    @membershipOf A (structureOf m) = m := by
  funext n a b
  rfl

abbrev F (P : Type) := L.Formula (P ⊕ Nat)

def v {P : Type} (i : Nat) : P ⊕ Nat := .inr i

def prm {P : Type} (a : P) : P ⊕ Nat := .inl a

@[simp] theorem v_inj {P : Type} (i j : Nat) : (v i : P ⊕ Nat) = v j ↔ i = j := by simp [v]
@[simp] theorem prm_ne_v {P : Type} (p : P) (i : Nat) : prm p ≠ v i := by simp [prm,v]

def atomEq {α : Type} (a b : α) : L.Formula α :=
  (FirstOrder.Language.Term.var a).equal (.var b)

def atomMem {α : Type} (n : Nat) (a b : α) : L.Formula α :=
  Relations.formula (L := L) (Rel.mem n) ![.var a, .var b]

@[simp] theorem eq_realize {A α : Type} [L.Structure A] (a b : α) (w : α → A) :
    (atomEq a b).Realize w ↔ w a = w b := by
  simp [atomEq]

@[simp] theorem mem_realize {A α : Type} [L.Structure A] (n : Nat) (a b : α) (w : α → A) :
    (atomMem n a b).Realize w ↔ membershipOf A n (w a) (w b) := by
  have h : (fun i : Fin 2 => ((![.var a, .var b] : Fin 2 → L.Term α) i).realize w) =
      ![w a, w b] := by
    funext i
    rcases i with ⟨(_ | _ | i), hi⟩
    · rfl
    · rfl
    · omega
  simp only [atomMem, Formula.realize_rel, membershipOf, h]

noncomputable def allF {α : Type} (i : α) (p : L.Formula α) : L.Formula α := by
  classical
  exact Formula.iAlls Unit (p.relabel (fun j => if j = i then Sum.inr () else Sum.inl j))

noncomputable def exF {α : Type} (i : α) (p : L.Formula α) : L.Formula α := by
  classical
  exact Formula.iExs Unit (p.relabel (fun j => if j = i then Sum.inr () else Sum.inl j))

noncomputable def overwrite {α A : Type} (w : α → A) (i : α) (a : A) : α → A := by
  classical
  exact fun j => if j = i then a else w j

@[simp] theorem allF_realize {A α : Type} [L.Structure A] (i : α) (p : L.Formula α) (w : α → A) :
    (allF i p).Realize w ↔ ∀ a : A, p.Realize (overwrite w i a) := by
  classical
  rw [allF, Formula.realize_iAlls]
  simp only [Formula.realize_relabel]
  have valuation (z : Unit → A) :
      (Sum.elim w z ∘ (fun j => if j = i then Sum.inr () else Sum.inl j)) =
        overwrite w i (z ()) := by
    funext j
    by_cases h : j = i <;> simp [overwrite, Function.comp_def, h]
  simp only [valuation]
  constructor
  · intro h a
    exact h (fun _ => a)
  · intro h a
    exact h (a ())

@[simp] theorem exF_realize {A α : Type} [L.Structure A] (i : α) (p : L.Formula α) (w : α → A) :
    (exF i p).Realize w ↔ ∃ a : A, p.Realize (overwrite w i a) := by
  classical
  rw [exF, Formula.realize_iExs]
  simp only [Formula.realize_relabel]
  have valuation (z : Unit → A) :
      (Sum.elim w z ∘ (fun j => if j = i then Sum.inr () else Sum.inl j)) =
        overwrite w i (z ()) := by
    funext j
    by_cases h : j = i <;> simp [overwrite, Function.comp_def, h]
  simp only [valuation]
  constructor
  · rintro ⟨a,ha⟩
    exact ⟨a (),ha⟩
  · rintro ⟨a,ha⟩
    exact ⟨fun _ => a,ha⟩

-- Parameter relabeling, kept separate from lexical variable binding.
def mapTerm {P Q : Type} (f : P → Q) : MLEST.Term P → MLEST.Term Q
  | .var n => .var n
  | .par a => .par (f a)

def mapFormula {P Q : Type} (f : P → Q) : MLEST.Formula P → MLEST.Formula Q
  | .eq a b => .eq (mapTerm f a) (mapTerm f b)
  | .mem n a b => .mem n (mapTerm f a) (mapTerm f b)
  | .neg p => .neg (mapFormula f p)
  | .conj p q => .conj (mapFormula f p) (mapFormula f q)
  | .disj p q => .disj (mapFormula f p) (mapFormula f q)
  | .impl p q => .impl (mapFormula f p) (mapFormula f q)
  | .iff p q => .iff (mapFormula f p) (mapFormula f q)
  | .all i p => .all i (mapFormula f p)
  | .ex i p => .ex i (mapFormula f p)

@[simp] theorem map_id {P : Type} (p : MLEST.Formula P) : mapFormula id p = p := by
  have ht : ∀ t : MLEST.Term P, mapTerm id t = t := by intro t; cases t <;> rfl
  induction p <;> simp_all [mapFormula,ht]

@[simp] theorem map_below {P Q : Type} (f : P → Q) (p : MLEST.Formula P) (n : Nat) :
    (mapFormula f p).belowLevel n ↔ p.belowLevel n := by
  induction p <;> simp_all [mapFormula,MLEST.Formula.belowLevel]

@[simp] theorem map_good {P Q : Type} (f : P → Q) (p : MLEST.Formula P) (G : Q → Prop) :
    (mapFormula f p).good G ↔ p.good (G ∘ f) := by
  have ht : ∀ t : MLEST.Term P, (mapTerm f t).good G ↔ t.good (G ∘ f) := by
    intro t; cases t <;> rfl
  induction p <;> simp_all [mapFormula,MLEST.Formula.good]

def termName {P α : Type} (s : Nat → α) (t : P → α) : MLEST.Term P → α
  | .var i => s i
  | .par a => t a

-- Use fresh *sum* variables for each lexical quantifier. The old names
-- never become captured, even if the source uses repeated variable indices.
noncomputable def translate {P : Type} (p : MLEST.Formula P) :
    (α : Type) → (Nat → α) → (P → α) → L.Formula α :=
  match p with
  | .eq a b => fun _ s t => atomEq (termName s t a) (termName s t b)
  | .mem n a b => fun _ s t => atomMem n (termName s t a) (termName s t b)
  | .neg q => fun α s t => (translate q α s t).not
  | .conj q r => fun α s t => translate q α s t ⊓ translate r α s t
  | .disj q r => fun α s t => translate q α s t ⊔ translate r α s t
  | .impl q r => fun α s t => (translate q α s t).imp (translate r α s t)
  | .iff q r => fun α s t => (translate q α s t).iff (translate r α s t)
  | .all i q => fun α s t => Formula.iAlls Unit
      (translate q (α ⊕ Unit) (put (Sum.inl ∘ s) i (Sum.inr ())) (Sum.inl ∘ t))
  | .ex i q => fun α s t => Formula.iExs Unit
      (translate q (α ⊕ Unit) (put (Sum.inl ∘ s) i (Sum.inr ())) (Sum.inl ∘ t))

theorem translate_realize {P A : Type} [L.Structure A] (p : MLEST.Formula P)
    (α : Type) (s : Nat → α) (t : P → α) (w : α → A) :
    (translate p α s t).Realize w ↔
      (mapFormula (w ∘ t) p).eval (membershipOf A) (w ∘ s) := by
  classical
  induction p generalizing α with
  | eq a b => cases a <;> cases b <;> simp [translate,mapFormula,mapTerm,termName,MLEST.Formula.eval,MLEST.Term.eval,Function.comp_def]
  | mem n a b => cases a <;> cases b <;> simp [translate,mapFormula,mapTerm,termName,MLEST.Formula.eval,MLEST.Term.eval,Function.comp_def]
  | neg q ih => simp [translate,mapFormula,MLEST.Formula.eval,ih]
  | conj q r ihq ihr => simp [translate,mapFormula,MLEST.Formula.eval,ihq,ihr]
  | disj q r ihq ihr => simp [translate,mapFormula,MLEST.Formula.eval,ihq,ihr]
  | impl q r ihq ihr => simp [translate,mapFormula,MLEST.Formula.eval,ihq,ihr]
  | iff q r ihq ihr => simp [translate,mapFormula,MLEST.Formula.eval,ihq,ihr]
  | all i q ih =>
    rw [translate,Formula.realize_iAlls,mapFormula,MLEST.Formula.eval]
    simp only [ih]
    have h (a : Unit → A) :
        Sum.elim w a ∘ put (Sum.inl ∘ s) i (Sum.inr ()) = put (w ∘ s) i (a ()) := by
      funext j
      by_cases hj : j = i <;> simp [put,hj,Function.comp_def]
    simp only [h]
    constructor
    · intro H a
      exact H (fun _ => a)
    · intro H a
      exact H (a ())
  | ex i q ih =>
    rw [translate,Formula.realize_iExs,mapFormula,MLEST.Formula.eval]
    simp only [ih]
    have h (a : Unit → A) :
        Sum.elim w a ∘ put (Sum.inl ∘ s) i (Sum.inr ()) = put (w ∘ s) i (a ()) := by
      funext j
      by_cases hj : j = i <;> simp [put,hj,Function.comp_def]
    simp only [h]
    constructor
    · rintro ⟨a,ha⟩; exact ⟨a (),ha⟩
    · rintro ⟨a,ha⟩; exact ⟨fun _ => a,ha⟩

noncomputable def unary {P : Type} (p : MLEST.Formula P) (i : Nat) : F P :=
  translate p _ (fun _ => v i) prm

@[simp] theorem unary_realize {P A : Type} [L.Structure A] (p : MLEST.Formula P)
    (i : Nat) (w : P ⊕ Nat → A) :
    (unary p i).Realize w ↔ (mapFormula (w ∘ prm) p).sat (membershipOf A) (w (v i)) := by
  exact translate_realize p _ _ _ w

-- Named auxiliary variables belong to the right summand. Thus universal
-- parameter valuations are not changed by any of the following binders.
noncomputable def aQ {P : Type} (i : Nat) := @allF (P ⊕ Nat) (v i)
noncomputable def eQ {P : Type} (i : Nat) := @exF (P ⊕ Nat) (v i)
def eqV {P : Type} (i j : Nat) : F P := atomEq (v i) (v j)
def memV {P : Type} (n i j : Nat) : F P := atomMem n (v i) (v j)

noncomputable def uniformF {P : Type} (n : Nat) (x : P ⊕ Nat) : F P :=
  aQ 20 ((atomMem (n-1) (v 20) x).iff (atomMem n (v 20) x))

noncomputable def subF {P : Type} (n a b : Nat) : F P :=
  aQ 21 ((memV n 21 a).imp (memV n 21 b))

noncomputable def zeroF {P : Type} (a : Nat) : F P := aQ 22 (memV 1 22 a).not
noncomputable def succF {P : Type} (a b : Nat) : F P :=
  aQ 22 ((memV 1 22 b).iff (memV 1 22 a ⊔ eqV 22 a))
noncomputable def transF {P : Type} (a : Nat) : F P :=
  aQ 23 (aQ 24 ((memV 1 23 24).imp ((memV 1 24 a).imp (memV 1 23 a))))

noncomputable def ordF {P : Type} (a : Nat) : F P :=
  transF a ⊓
  aQ 10 ((memV 1 10 a).imp (transF 10)) ⊓
  aQ 10 ((memV 1 10 a).imp (memV 1 10 10).not) ⊓
  aQ 10 (aQ 11 ((memV 1 10 a).imp ((memV 1 11 a).imp
    (eqV 10 11 ⊔ memV 1 10 11 ⊔ memV 1 11 10)))) ⊓
  aQ 12 ((subF 1 12 a).imp ((eQ 13 (memV 1 13 12)).imp
    (eQ 13 (memV 1 13 12 ⊓ aQ 14 ((memV 1 14 12).imp (memV 1 14 13).not)))))

noncomputable def natF {P : Type} (a : Nat) : F P :=
  ordF a ⊓ (zeroF a ⊔ eQ 15 (succF 15 a)) ⊓
    aQ 16 ((memV 1 16 a).imp (zeroF 16 ⊔ eQ 15 (succF 15 16)))

noncomputable def goodF {P : Type} (n : Nat) : MLEST.Formula P → F P
  | .eq a b | .mem _ a b => goodTerm a ⊓ goodTerm b
  | .neg p | .all _ p | .ex _ p => goodF n p
  | .conj p q | .disj p q | .impl p q | .iff p q => goodF n p ⊓ goodF n q
where
  goodTerm : MLEST.Term P → F P
    | .var _ => ⊤
    | .par a => uniformF n (prm a)

noncomputable def extF {P : Type} (n : Nat) : F P :=
  aQ 0 (aQ 1 ((aQ 2 ((memV n 2 0).iff (memV n 2 1))).imp (eqV 0 1)))
noncomputable def compF {P : Type} (n : Nat) (p : MLEST.Formula P) : F P :=
  eQ 1 (aQ 0 ((memV n 0 1).iff (unary p 0)))
noncomputable def protectedF {P : Type} (n : Nat) (p : MLEST.Formula P) : F P :=
  (goodF n p).imp (aQ 1 ((aQ 0 ((memV n 0 1).iff (unary p 0))).imp
    ((memV n 1 1).not.imp (uniformF n (v 1)))))
noncomputable def uvF {P : Type} (n : Nat) : F P :=
  eQ 0 (aQ 1 (memV (n-1) 1 0) ⊓ uniformF n (v 0))
noncomputable def upF {P : Type} (n : Nat) : F P :=
  aQ 0 ((uniformF n (v 0)).imp (eQ 1
    (aQ 2 ((memV (n-1) 2 1).iff (subF (n-1) 2 0)) ⊓ uniformF n (v 1))))
noncomputable def ucF {P : Type} (n : Nat) : F P :=
  aQ 0 ((aQ 1 ((memV n 1 0).imp (uniformF n (v 1)))).imp (uniformF n (v 0)))
noncomputable def indF {P : Type} (p : MLEST.Formula P) : F P :=
  aQ 1 ((zeroF 1).imp ((unary p 1).imp
    ((aQ 2 (aQ 3 ((natF 2).imp ((succF 2 3).imp ((unary p 2).imp (unary p 3)))))).imp
      (aQ 4 ((natF 4).imp (unary p 4))))))
noncomputable def univF {P : Type} : F P := eQ 0 (aQ 1 (memV 1 1 0))
noncomputable def listF {P : Type} (l : List P) (i : Nat) : F P :=
  match l with
  | [] => ⊥
  | a::l => atomEq (v i) (prm a) ⊔ listF l i
noncomputable def finiteF {P : Type} (n : Nat) (l : List P) : F P :=
  eQ 1 (aQ 0 ((memV n 0 1).iff (listF l 0)))

-- The following simp lemmas are semantic correspondence, not axioms.
@[simp] theorem eqV_realize {A P : Type} [L.Structure A] (i j : Nat) (w : P ⊕ Nat → A) :
    (eqV i j).Realize w ↔ w (v i) = w (v j) := by simp [eqV]
@[simp] theorem memV_realize {A P : Type} [L.Structure A] (n i j : Nat) (w : P ⊕ Nat → A) :
    (memV n i j).Realize w ↔ membershipOf A n (w (v i)) (w (v j)) := by simp [memV]
@[simp] theorem overwrite_prm {A P : Type} (w : P ⊕ Nat → A) (i : Nat) (a : A) :
    overwrite w (v i) a ∘ prm = w ∘ prm := by
  funext x; simp [overwrite,v,prm,Function.comp_def]
@[simp] theorem overwrite_v {A P : Type} (w : P ⊕ Nat → A) (i j : Nat) (a : A) :
    overwrite w (v i) a (v j) = if j = i then a else w (v j) := by
  classical
  simp [overwrite,v]

@[simp] theorem uniformF_realize {A P : Type} [L.Structure A] (n : Nat)
    (x : P ⊕ Nat) (w : P ⊕ Nat → A) (hx : x ≠ v 20) :
    (uniformF n x).Realize w ↔ U (membershipOf A) n (w x) := by
  have hw (a : A) : overwrite w (v 20) a x = w x := by
    simp [overwrite,hx]
  simp [uniformF,aQ,U,hw]

@[simp] theorem goodF_realize {A P : Type} [L.Structure A] (n : Nat)
    (p : MLEST.Formula P) (w : P ⊕ Nat → A) :
    (goodF n p).Realize w ↔ (mapFormula (w ∘ prm) p).good (U (membershipOf A) n) := by
  have ht : ∀ a : MLEST.Term P, (goodF.goodTerm n a).Realize w ↔
      (mapTerm (w ∘ prm) a).good (U (membershipOf A) n) := by
    intro a
    cases a with
    | var i => simp [goodF.goodTerm, mapTerm, MLEST.Term.good]
    | par x =>
      simpa only [goodF.goodTerm, mapTerm, MLEST.Term.good, Function.comp_apply] using
        (uniformF_realize n (prm x) w (prm_ne_v x 20))
  induction p <;> simp_all [goodF,mapFormula,MLEST.Formula.good]

@[simp] theorem listF_realize {A P : Type} [L.Structure A] (l : List P) (i : Nat) (w : P ⊕ Nat → A) :
    (listF l i).Realize w ↔ w (v i) ∈ l.map (w ∘ prm) := by
  induction l <;> simp_all [listF,Function.comp_def]

-- Fixed indices 0--4 are free argument names; all auxiliary binders are
-- distinct from them. The decidable numerical inequalities reduce by simp.
macro "schema_simp" : tactic => `(tactic|
  simp [aQ,eQ,eqV,memV,uniformF,subF,zeroF,succF,transF,ordF,natF,
    U,Sub,Zero,Succ,Trans,Ord,NatObj,and_assoc,or_assoc])

theorem extF_realize {A P : Type} [L.Structure A] (n : Nat) (w : P ⊕ Nat → A) :
    (extF n).Realize w ↔ Ext (membershipOf A) n := by
  unfold extF Ext; schema_simp

theorem compF_realize {A P : Type} [L.Structure A] (n : Nat) (p : MLEST.Formula P) (w : P ⊕ Nat → A) :
    (compF n p).Realize w ↔ ∃ a, Rep (membershipOf A) n a ((mapFormula (w ∘ prm) p).sat (membershipOf A)) := by
  unfold compF Rep; simp [aQ,eQ]

theorem protectedF_realize {A P : Type} [L.Structure A] (n : Nat) (p : MLEST.Formula P) (w : P ⊕ Nat → A) :
    (protectedF n p).Realize w ↔
      ((mapFormula (w ∘ prm) p).good (U (membershipOf A) n) →
        ∀ a, Rep (membershipOf A) n a ((mapFormula (w ∘ prm) p).sat (membershipOf A)) →
          ¬ membershipOf A n a a → U (membershipOf A) n a) := by
  unfold protectedF Rep
  simp [aQ,eQ,uniformF_realize]

theorem uvF_realize {A P : Type} [L.Structure A] (n : Nat) (w : P ⊕ Nat → A) :
    (uvF n).Realize w ↔ UVAt (membershipOf A) n := by
  unfold uvF UVAt; schema_simp

theorem upF_realize {A P : Type} [L.Structure A] (n : Nat) (w : P ⊕ Nat → A) :
    (upF n).Realize w ↔ UPAt (membershipOf A) n := by
  unfold upF UPAt Rep; schema_simp

theorem ucF_realize {A P : Type} [L.Structure A] (n : Nat) (w : P ⊕ Nat → A) :
    (ucF n).Realize w ↔ UCAt (membershipOf A) n := by
  unfold ucF UCAt; schema_simp

theorem indF_realize {A P : Type} [L.Structure A] (p : MLEST.Formula P) (w : P ⊕ Nat → A) :
    (indF p).Realize w ↔ ∀ z, Zero (membershipOf A) z → (mapFormula (w ∘ prm) p).sat (membershipOf A) z →
      (∀ a b, NatObj (membershipOf A) a → Succ (membershipOf A) a b →
        (mapFormula (w ∘ prm) p).sat (membershipOf A) a → (mapFormula (w ∘ prm) p).sat (membershipOf A) b) →
      ∀ a, NatObj (membershipOf A) a → (mapFormula (w ∘ prm) p).sat (membershipOf A) a := by
  unfold indF; schema_simp

theorem univF_realize {A P : Type} [L.Structure A] (w : P ⊕ Nat → A) :
    (univF : F P).Realize w ↔ ∃ a, ∀ x, membershipOf A 1 x a := by
  unfold univF; schema_simp

theorem finiteF_realize {A P : Type} [L.Structure A] (n : Nat) (l : List P) (w : P ⊕ Nat → A) :
    (finiteF n l).Realize w ↔ ∃ a, ∀ y, membershipOf A n y a ↔ y ∈ l.map (w ∘ prm) := by
  unfold finiteF; simp [aQ,eQ]

end MLEST.Reference
