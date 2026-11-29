import DESTUVPairing.RankGround

set_option autoImplicit false
set_option maxHeartbeats 0

namespace DESTUVPairing.TaggedHierarchy

open Filter FirstOrder FirstOrder.Language

abbrev RFormula := rankLanguage.Formula Nat
abbrev RTerm := rankLanguage.Term Nat

def objectFormula {α : Type*} (t : rankLanguage.Term α) : rankLanguage.Formula α :=
  Relations.formula₁ (L := rankLanguage) () t

def memFormula {α : Type*} (x y : rankLanguage.Term α) : rankLanguage.Formula α :=
  Relations.formula₂ (L := rankLanguage) true x y

def leFormula {α : Type*} (x y : rankLanguage.Term α) : rankLanguage.Formula α :=
  Relations.formula₂ (L := rankLanguage) false x y

def rankTerm {α : Type*} (x : rankLanguage.Term α) : rankLanguage.Term α :=
  .func (l := 1) () (fun _ => x)

def constantTerm {α : Type*} (n : Nat) : rankLanguage.Term α :=
  .func n Fin.elim0

def whereBound (j k : Nat) : Nat ⊕ Unit :=
  if k = j then .inr () else .inl k

noncomputable def allAt (j : Nat) (p : RFormula) : RFormula :=
  (p.relabel (whereBound j)).iAlls Unit

noncomputable def exAt (j : Nat) (p : RFormula) : RFormula :=
  (p.relabel (whereBound j)).iExs Unit

noncomputable def allObjects (j : Nat) (p : RFormula) : RFormula :=
  allAt j ((objectFormula (.var j)).imp p)

noncomputable def exObject (j : Nat) (p : RFormula) : RFormula :=
  exAt j (objectFormula (.var j) ⊓ p)

variable {A : Type*} [rankLanguage.Structure A]

def objectOf (x : A) : Prop :=
  Structure.RelMap (L := rankLanguage) (n := 1) () ![x]

abbrev Objects (A : Type*) [rankLanguage.Structure A] := {x : A // objectOf x}

def memOf (x y : A) : Prop :=
  Structure.RelMap (L := rankLanguage) true ![x, y]

def leOf (x y : A) : Prop :=
  Structure.RelMap (L := rankLanguage) false ![x, y]

def rankOf (x : A) : A :=
  Structure.funMap (L := rankLanguage) (n := 1) () (fun _ => x)

def constOf (n : Nat) : A :=
  Structure.funMap (L := rankLanguage) n Fin.elim0

theorem realize_object {α : Type*} (t : rankLanguage.Term α) (v : α → A) :
    (objectFormula t).Realize v ↔ objectOf (t.realize v) :=
  Formula.realize_rel₁

theorem realize_memOf {α : Type*} (x y : rankLanguage.Term α) (v : α → A) :
    (memFormula x y).Realize v ↔ memOf (x.realize v) (y.realize v) :=
  Formula.realize_rel₂

theorem realize_leOf {α : Type*} (x y : rankLanguage.Term α) (v : α → A) :
    (leFormula x y).Realize v ↔ leOf (x.realize v) (y.realize v) :=
  Formula.realize_rel₂

omit [rankLanguage.Structure A] in
private theorem update_whereBound (v : Nat → A) (j : Nat) (f : Unit → A) :
    Sum.elim v f ∘ whereBound j = upd v j (f ()) := by
  funext k
  by_cases h : k = j <;> simp [whereBound, upd, h]

theorem realize_allAt (j : Nat) (p : RFormula) (v : Nat → A) :
    (allAt j p).Realize v ↔ ∀ x, p.Realize (upd v j x) := by
  simp only [allAt, Formula.realize_iAlls, Formula.realize_relabel, update_whereBound]
  exact ⟨fun h x => h (fun _ => x), fun h f => h (f ())⟩

theorem realize_exAt (j : Nat) (p : RFormula) (v : Nat → A) :
    (exAt j p).Realize v ↔ ∃ x, p.Realize (upd v j x) := by
  simp only [exAt, Formula.realize_iExs, Formula.realize_relabel, update_whereBound]
  exact ⟨fun ⟨f, h⟩ => ⟨f (), h⟩, fun ⟨x, h⟩ => ⟨fun _ => x, h⟩⟩

def objectMem (x y : Objects A) : Prop := memOf x.val y.val

noncomputable def translate : Formula → RFormula
  | .eq j k => (Term.var (L := rankLanguage) j).equal (.var k)
  | .mem j k | .mem2 j k => memFormula (.var j) (.var k)
  | .bot => ⊥
  | .neg p => (translate p).not
  | .and p q => translate p ⊓ translate q
  | .or p q => translate p ⊔ translate q
  | .imp p q => (translate p).imp (translate q)
  | .iff p q => (translate p).iff (translate q)
  | .all j p => allObjects j (translate p)
  | .ex j p => exObject j (translate p)

private theorem update_val (v : Nat → Objects A) (j : Nat) (x : Objects A) :
    upd (Subtype.val ∘ v) j x.val = Subtype.val ∘ upd v j x := by
  funext k
  by_cases h : k = j <;> simp [upd, h]

theorem translate_realize (p : Formula) (v : Nat → Objects A) :
    (translate p).Realize (Subtype.val ∘ v) ↔ p.eval objectMem objectMem v := by
  induction p generalizing v with
  | eq =>
    simp only [translate, Formula.realize_equal, Term.realize_var, Function.comp_def,
      Subtype.coe_inj, Formula.eval]
  | mem | mem2 => exact realize_memOf _ _ _
  | bot => exact Formula.realize_bot
  | neg p ih => exact Formula.realize_not.trans (not_congr (ih v))
  | and p q hp hq => exact Formula.realize_inf.trans (and_congr (hp v) (hq v))
  | or p q hp hq => exact Formula.realize_sup.trans (or_congr (hp v) (hq v))
  | imp p q hp hq => exact Formula.realize_imp.trans (imp_congr (hp v) (hq v))
  | iff p q hp hq => exact Formula.realize_iff.trans (iff_congr (hp v) (hq v))
  | all j p ih =>
    simp only [translate, allObjects, realize_allAt, Formula.realize_imp, realize_object,
      Term.realize_var, upd, ↓reduceIte]
    change (∀ x, objectOf x → (translate p).Realize (upd (Subtype.val ∘ v) j x)) ↔
      ∀ x, p.eval objectMem objectMem (upd v j x)
    refine ⟨fun h x => (ih _).mp ?_, fun h x hx => ?_⟩
    · exact (update_val v j x) ▸ h x.val x.property
    · exact (update_val v j ⟨x, hx⟩).symm ▸ (ih _).mpr (h ⟨x, hx⟩)
  | ex j p ih =>
    simp only [translate, exObject, realize_exAt, Formula.realize_inf, realize_object,
      Term.realize_var, upd, ↓reduceIte]
    change (∃ x, objectOf x ∧ (translate p).Realize (upd (Subtype.val ∘ v) j x)) ↔
      ∃ x, p.eval objectMem objectMem (upd v j x)
    refine ⟨?_, ?_⟩
    · rintro ⟨x, hx, h⟩
      exact ⟨⟨x, hx⟩, (ih _).mp (update_val v j ⟨x, hx⟩ ▸ h)⟩
    · rintro ⟨x, h⟩
      exact ⟨x.val, x.property, (update_val v j x).symm ▸ (ih _).mpr h⟩

noncomputable def chosenEmbedding :
    (↥selected) ↪ₑ[rankLanguage]
      ((RankSelection.filter setup initial : Filter Coordinate).Product (fun _ => Ground)) :=
  ⟨Subtype.val, selected_elementary⟩

/-- Evaluate a formula with selected parameters by evaluating its representatives
    coordinatewise along the ultrafilter. -/
theorem realize_selected {α : Type*} (p : rankLanguage.Formula α)
    (v : α → ↥selected) (f : α → Coordinate → Ground)
    (hf : ∀ j, (v j).val =
      ((f j : Coordinate → Ground) :
        (RankSelection.filter setup initial : Filter Coordinate).Product (fun _ => Ground))) :
    p.Realize v ↔
      ∀ᶠ i in RankSelection.filter setup initial, p.Realize (fun j => f j i) := by
  refine ((chosenEmbedding.map_formula p v).symm).trans ?_
  have h : chosenEmbedding ∘ v =
      fun j => ((f j : Coordinate → Ground) :
        (RankSelection.filter setup initial : Filter Coordinate).Product (fun _ => Ground)) :=
    funext hf
  rw [h]
  exact Ultraproduct.realize_formula_cast p f

end DESTUVPairing.TaggedHierarchy
