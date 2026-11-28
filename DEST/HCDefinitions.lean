import DEST.HCDomain

set_option autoImplicit false
set_option maxHeartbeats 0
namespace DESTHC

/-- The existing countable first-language syntax; quantifiers range over H. -/
def extn (p : DEST.Formula) (l : List Carrier) : Set Carrier :=
  {x | p.eval H (x.val :: l.map Subtype.val)}

/-- Raw de Bruijn renaming. Out-of-range atoms have the existing harmless
false totalization; all well-scoped formulas are covered. -/
def ren (f : ℕ → ℕ) : DEST.Formula → DEST.Formula
  | .bot => .bot
  | .eq i j => .eq (f i) (f j)
  | .mem i j => .mem (f i) (f j)
  | .imp p q => .imp (ren f p) (ren f q)
  | .all p => .all (ren (fun i => match i with | 0 => 0 | k+1 => f k + 1) p)

theorem ren_eval (p : DEST.Formula) (f : ℕ → ℕ) (l l' : List A)
    (h : ∀ i, l'[f i]? = l[i]?) : (ren f p).eval H l' ↔ p.eval H l := by
  induction p generalizing f l l' with
  | bot => rfl
  | eq i j => simp only [ren,DEST.Formula.eval,h]
  | mem i j => simp only [ren,DEST.Formula.eval,h]
  | imp p q ihp ihq => simp only [ren,DEST.Formula.eval,ihp f l l' h,ihq f l l' h]
  | all p ih =>
    simp only [ren,DEST.Formula.eval]
    have hh (x : A) : ∀ i : ℕ,
        (x::l')[(match i with | 0 => 0 | k+1 => f k + 1)]? = (x::l)[i]? := by
      intro i; cases i with
      | zero => simp
      | succ i => simpa using h i
    constructor
    · intro hp x hx
      exact (ih _ _ _ (hh x)).mp (hp x hx)
    · intro hp x hx
      exact (ih _ _ _ (hh x)).mpr (hp x hx)

def rawIff (p q : DEST.Formula) : DEST.Formula :=
  .imp (.imp (.imp p q) (.imp (.imp q p) .bot)) .bot

theorem rawIff_eval (p q : DEST.Formula) (l : List A) :
    (rawIff p q).eval H l ↔ (p.eval H l ↔ q.eval H l) := by
  classical
  simp only [rawIff,DEST.Formula.eval]
  tauto

def skipOne : ℕ → ℕ | 0 => 0 | n+1 => n+2
/-- The formula saying the candidate is the first-extension representative
of the extension defined by p. This is still a first-language formula. -/
def repCode (p : DEST.Formula) : DEST.Formula :=
  .all (rawIff (.mem 0 1) (ren skipOne p))

theorem repCode_correct (p : DEST.Formula) (l : List Carrier) (a : Carrier) :
    a ∈ extn (repCode p) l ↔ firstExt a = extn p l := by
  change (∀ y ∈ H, (rawIff (.mem 0 1) (ren skipOne p)).eval H
      (y::a.val::l.map Subtype.val)) ↔ _
  have he (y : A) : (rawIff (.mem 0 1) (ren skipOne p)).eval H
      (y::a.val::l.map Subtype.val) ↔
      (y ∈ a.val ↔ p.eval H (y::l.map Subtype.val)) := by
    rw [rawIff_eval]
    have hr := ren_eval p skipOne (y::l.map Subtype.val) (y::a.val::l.map Subtype.val)
      (by intro i; cases i <;> simp [skipOne])
    rw [hr]
    simp [DEST.Formula.eval]
  constructor
  · intro h; ext x; exact (he x.val).mp (h x.val x.property)
  · intro h y hy
    apply (he y).mpr
    change (⟨y,hy⟩ : Carrier) ∈ firstExt a ↔ (⟨y,hy⟩ : Carrier) ∈ extn p l
    rw [h]

@[simp] theorem extn_eq (a : Carrier) : extn (.eq 0 1) [a] = {a} := by
  ext x
  change (∃ z : A, some x.val = some z ∧ some a.val = some z) ↔ x = a
  simp only [Option.some.injEq]
  constructor
  · rintro ⟨z,hx,ha⟩; exact Subtype.ext (hx.trans ha.symm)
  · intro h; subst x; exact ⟨a.val,rfl,rfl⟩

@[simp] theorem extn_mem (a : Carrier) : extn (.mem 0 1) [a] = firstExt a := by
  ext x
  change (∃ z w : A, some x.val = some z ∧ some a.val = some w ∧ z ∈ w) ↔ x.val ∈ a.val
  simp

noncomputable def U0 : Set Carrier := Set.range numeral ∪ {omegaObj}

/-- Pick a unique solution if there is one; otherwise return the parameter-free
empty set (which is already uniquely definable). -/
noncomputable def uniquePick (S : Set Carrier) : Carrier := by
  classical
  exact if h : ∃! x, x ∈ S then Classical.choose h else numeral 0

theorem uniquePick_eq {S : Set Carrier} {a : Carrier} (ha : a ∈ S)
    (hu : ∀ b ∈ S, b = a) : uniquePick S = a := by
  classical
  have h : ∃! x, x ∈ S := ⟨a,ha,hu⟩
  rw [uniquePick,dif_pos h]
  exact hu _ (Classical.choose_spec h).1

noncomputable def dcl (B : Set Carrier) : Set Carrier := B ∪
  Set.range (fun t : DEST.Formula × List B => uniquePick (extn t.1 (t.2.map Subtype.val)))

noncomputable def stage : ℕ → Set Carrier
  | 0 => U0
  | n+1 => dcl (stage n)

noncomputable def U : Set Carrier := ⋃ n, stage n

theorem stage_countable (n : ℕ) : (stage n).Countable := by
  induction n with
  | zero => exact (Set.countable_range numeral).union (Set.countable_singleton omegaObj)
  | succ n ih =>
    letI : Countable ↥(stage n) := ih
    exact ih.union (Set.countable_range _)

theorem U_countable : U.Countable := Set.countable_iUnion stage_countable

theorem stage_mono : Monotone stage := by
  apply monotone_nat_of_le_succ
  intro n x hx; exact Or.inl hx

theorem stage_sub (n : ℕ) : stage n ⊆ U := fun _ h => Set.mem_iUnion.mpr ⟨n,h⟩

theorem numeral_U (n : ℕ) : numeral n ∈ U :=
  stage_sub 0 (Or.inl ⟨n,rfl⟩)

theorem omega_U : omegaObj ∈ U := stage_sub 0 (Or.inr (by simp))

theorem liftList {X : Type*} (B : Set X) (l : List X) (h : ∀ x ∈ l, x ∈ B) :
    ∃ k : List B, k.map Subtype.val = l := by
  induction l with
  | nil => exact ⟨[],rfl⟩
  | cons a l ih =>
    obtain ⟨k,hk⟩ := ih (fun x hx => h x (List.mem_cons_of_mem a hx))
    exact ⟨⟨a,h a (by simp)⟩::k,by simp [hk]⟩

theorem list_stage (l : List Carrier) (h : ∀ x ∈ l, x ∈ U) :
    ∃ n, ∀ x ∈ l, x ∈ stage n := by
  induction l with
  | nil => exact ⟨0,by simp⟩
  | cons a l ih =>
    obtain ⟨n,hn⟩ := Set.mem_iUnion.mp (h a (by simp))
    obtain ⟨m,hm⟩ := ih (fun x hx => h x (List.mem_cons_of_mem a hx))
    refine ⟨max n m,?_⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact stage_mono (le_max_left _ _) hn
    · exact stage_mono (le_max_right _ _) (hm x hx)

theorem U_unique (p : DEST.Formula) (l : List Carrier) (hl : ∀ x ∈ l, x ∈ U)
    {a : Carrier} (ha : a ∈ extn p l) (hu : ∀ b ∈ extn p l, b = a) : a ∈ U := by
  obtain ⟨n,hn⟩ := list_stage l hl
  obtain ⟨k,hk⟩ := liftList (stage n) l hn
  apply stage_sub (n+1)
  right
  refine ⟨(p,k),?_⟩
  change uniquePick (extn p (k.map Subtype.val)) = a
  rw [hk]
  exact uniquePick_eq ha hu

/-- The actual set of uniform objects also has a first-extension representative. -/
theorem U_represented : ∃ a : Carrier, firstExt a = U := countable_ext U U_countable

def D : Set (Set Carrier) := Set.range (fun t : DEST.Formula × List Carrier => extn t.1 t.2)
def Protected (E : Set Carrier) : Prop := ∃ p : DEST.Formula, ∃ l : List Carrier,
  (∀ a ∈ l, a ∈ U) ∧ extn p l = E

theorem protected_countable : ({E : Set Carrier | Protected E} : Set (Set Carrier)).Countable := by
  letI : Countable ↥U := U_countable
  apply (Set.countable_range (fun t : DEST.Formula × List U => extn t.1 (t.2.map Subtype.val))).mono
  intro E hE
  obtain ⟨p,l,hl,he⟩ := hE
  obtain ⟨k,hk⟩ := liftList U l hl
  exact ⟨(p,k),by change extn p (k.map Subtype.val) = E; rw [hk,he]⟩

theorem protected_D {E : Set Carrier} (h : Protected E) : E ∈ D := by
  obtain ⟨p,l,_,h⟩ := h; exact ⟨(p,l),h⟩

theorem firstExt_D (a : Carrier) : firstExt a ∈ D := ⟨(.mem 0 1,[a]),extn_mem a⟩
theorem singleton_D (a : Carrier) : ({a} : Set Carrier) ∈ D := ⟨(.eq 0 1,[a]),extn_eq a⟩

theorem fixed_protected {a : Carrier} (ha : a ∈ U) : Protected (firstExt a) := by
  refine ⟨.mem 0 1,[a],?_,extn_mem a⟩
  simpa using ha

theorem protected_first {a : Carrier} (ha : Protected (firstExt a)) : a ∈ U := by
  obtain ⟨p,l,hl,he⟩ := ha
  apply U_unique (repCode p) l hl
  · exact (repCode_correct p l a).mpr he.symm
  · intro b hb
    exact firstExt_injective (((repCode_correct p l b).mp hb).trans he)

theorem singleton_unprotected {a : Carrier} (ha : a ∉ U) : ¬ Protected ({a} : Set Carrier) := by
  rintro ⟨p,l,hl,he⟩
  apply ha
  apply U_unique p l hl
  · rw [he]; simp
  · intro b hb; rw [he] at hb; exact Set.mem_singleton_iff.mp hb

theorem D_card : Cardinal.mk ↥D = Cardinal.mk Carrier := by
  classical
  have hx : Cardinal.aleph0 < Cardinal.mk Carrier := lt_of_not_ge (fun h => H_uncountable (Cardinal.mk_le_aleph0_iff.mp h))
  letI : Infinite Carrier := Cardinal.aleph0_le_mk_iff.mp hx.le
  let C := ULift.{1} DEST.Formula × List Carrier
  let f (t : C) : ↥D := ⟨extn t.1.down t.2,⟨(t.1.down,t.2),rfl⟩⟩
  have hf : Function.Surjective f := by
    intro S
    obtain ⟨⟨p,l⟩,he⟩ := S.property
    exact ⟨(⟨p⟩,l),Subtype.ext he⟩
  have hc : Cardinal.mk C ≤ Cardinal.mk Carrier := by
    change Cardinal.mk (ULift.{1} DEST.Formula × List Carrier) ≤ _
    rw [← Cardinal.mul_def,Cardinal.mk_list_eq_mk]
    exact
      (calc Cardinal.mk (ULift.{1} DEST.Formula) * Cardinal.mk Carrier
            ≤ Cardinal.aleph0 * Cardinal.mk Carrier := mul_le_mul' Cardinal.mk_le_aleph0 le_rfl
          _ = Cardinal.mk Carrier := Cardinal.aleph0_mul_eq hx.le)
  apply le_antisymm ((Cardinal.mk_le_of_surjective hf).trans hc)
  exact Cardinal.mk_le_of_injective (f := fun a : Carrier => (⟨firstExt a,firstExt_D a⟩ : ↥D))
    (fun _ _ he => firstExt_injective (congrArg Subtype.val he))

end DESTHC
