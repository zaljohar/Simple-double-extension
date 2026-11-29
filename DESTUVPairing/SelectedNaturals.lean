import DESTUVPairing.RankSyntax

set_option autoImplicit false

namespace DESTUVPairing.TaggedHierarchy

open Filter FirstOrder FirstOrder.Language RankSelection

abbrev Chosen := ↥selected
abbrev ChosenGround := (filter setup initial : Filter Coordinate).Product (fun _ => Ground)

noncomputable def chosenPoint (f : Coordinate → Ground) (hf : f ∈ Sections setup initial) : Chosen :=
  ⟨(f : ChosenGround), f, hf, rfl⟩

noncomputable def chosenConstant (n : Nat) : Chosen :=
  chosenPoint (fun _ => namedConstant n) (sections_include_constants setup initial n)

theorem chosen_eq_eventually {x y : Chosen} {f g : Coordinate → Ground}
    (hx : x.val = (f : ChosenGround)) (hy : y.val = (g : ChosenGround)) :
    x = y ↔ ∀ᶠ i in filter setup initial, f i = g i := by
  have h : x = y ↔ x.val = y.val := Subtype.ext_iff
  exact h.trans ((Iff.of_eq (congrArg₂ (fun a b : ChosenGround => a = b) hx hy)).trans Quotient.eq'')

theorem chosen_obj_eventually {x : Chosen} {f : Coordinate → Ground}
    (hx : x.val = (f : ChosenGround)) :
    objectOf x ↔ ∀ᶠ i in filter setup initial, isObject (f i) := by
  have h := realize_selected (objectFormula (Term.var (L := rankLanguage) ()))
    (fun _ => x) (fun _ => f) (fun _ => hx)
  exact (realize_object _ _).symm.trans (h.trans (eventually_congr (Eventually.of_forall fun _ =>
    realize_object _ _)))

theorem chosen_mem_eventually {x y : Chosen} {f g : Coordinate → Ground}
    (hx : x.val = (f : ChosenGround)) (hy : y.val = (g : ChosenGround)) :
    memOf x y ↔ ∀ᶠ i in filter setup initial, graph (f i) (g i) := by
  let p := memFormula (Term.var (L := rankLanguage) false) (Term.var true)
  let v (b : Bool) := if b then y else x
  let w (b : Bool) := if b then g else f
  have hv (b : Bool) : (v b).val = (w b : ChosenGround) := by
    cases b <;> assumption
  have ht := realize_selected p v w hv
  refine (realize_memOf _ _ v).symm.trans (ht.trans ?_)
  exact eventually_congr (Eventually.of_forall fun _ => realize_memOf _ _ _)

theorem namedConstant_isObject (n : Nat) : isObject (namedConstant n) := by
  cases n with
  | zero => trivial
  | succ n =>
    cases n <;> trivial

theorem chosenConstant_object (n : Nat) : objectOf (chosenConstant n) :=
  (chosen_obj_eventually rfl).mpr (Eventually.of_forall fun _ => namedConstant_isObject n)

noncomputable def chosenNat (n : Nat) : Objects Chosen :=
  ⟨chosenConstant (n + 2), chosenConstant_object (n + 2)⟩

noncomputable def chosenOmega : Objects Chosen :=
  ⟨chosenConstant 1, chosenConstant_object 1⟩

/-- The selected model contains only standard numerals in its omega object. -/
theorem chosen_omega_exact (x : Objects Chosen) :
    objectMem x chosenOmega ↔ ∃ n, chosenNat n = x := by
  obtain ⟨f, hf, hq⟩ := x.val.property
  have coord := chosen_mem_eventually (x := x.val) (y := chosenOmega.val) hq.symm rfl
  constructor
  · intro h
    obtain ⟨c, hc⟩ := eventually_color setup initial hf
    have hs := coord.mp h
    cases c with
    | none =>
      have hn : ∀ᶠ _i : Coordinate in filter setup initial, False := by
        filter_upwards [hc, hs] with i hColor hm
        cases he : f i with
        | inl a =>
          rw [he] at hColor hm
          exact ((color_none_iff a).mp hColor) hm
        | inr r =>
          rw [he] at hm
          exact hm
      exact ((eventually_const (f := (filter setup initial : Filter Coordinate))).mp hn).elim
    | some n =>
      refine ⟨n, Subtype.ext ((chosen_eq_eventually (x := (chosenNat n).val) (y := x.val)
        (f := fun _ => namedConstant (n + 2)) (g := f) rfl hq.symm).mpr ?_)⟩
      filter_upwards [hc, hs] with i hColor hm
      cases he : f i with
      | inl a =>
        rw [he] at hColor
        exact congrArg Sum.inl (color_of_mem_omega a hColor)
      | inr r =>
        rw [he] at hm
        exact hm.elim
  · rintro ⟨n, rfl⟩
    exact (chosen_mem_eventually (x := (chosenNat n).val) (y := chosenOmega.val)
      (f := fun _ => namedConstant (n + 2)) (g := fun _ => namedConstant 1)
      rfl rfl).mpr (Eventually.of_forall fun _ => (stage_omega height_reflects.1 _).mpr ⟨n, rfl⟩)

theorem chosen_zero : Zero objectMem (chosenNat 0) := by
  intro x hx
  obtain ⟨f, _, hf⟩ := x.val.property
  have hm := (chosen_mem_eventually (x := x.val) (y := (chosenNat 0).val) hf.symm
    (show (chosenNat 0).val.val = ((fun _ : Coordinate => namedConstant 2) : ChosenGround) from rfl)).mp hx
  have ha : ∀ᶠ _i : Coordinate in filter setup initial, False := by
    refine hm.mono fun i hi => ?_
    cases he : f i with
    | inl a =>
      rw [he] at hi
      exact stage_zero height_reflects.1 a hi
    | inr r =>
      rw [he] at hi
      exact hi
  exact (eventually_const (f := (filter setup initial : Filter Coordinate))).mp ha

theorem chosen_succ (n : Nat) : Succ objectMem (chosenNat n) (chosenNat (n + 1)) := by
  intro x
  obtain ⟨f, _, hf⟩ := x.val.property
  have hMem (k : Nat) :
      objectMem x (chosenNat k) ↔
        ∀ᶠ i in filter setup initial, graph (f i) (namedConstant (k + 2)) :=
    chosen_mem_eventually (x := x.val) (y := (chosenNat k).val) hf.symm rfl
  have hEq : x = chosenNat n ↔
      ∀ᶠ i in filter setup initial, f i = namedConstant (n + 2) :=
    Subtype.ext_iff.trans (chosen_eq_eventually (x := x.val) (y := (chosenNat n).val) hf.symm rfl)
  refine (hMem (n + 1)).trans ((eventually_congr ?_).trans
    (Ultrafilter.eventually_or.trans ((hMem n).or hEq).symm))
  exact Eventually.of_forall fun i => by
    cases h : f i with
    | inl a =>
      change mem a (stageNatural (n + 1)) ↔ mem a (stageNatural n) ∨ _
      exact (stage_succ height_reflects.1 n a).trans
        (or_congr_right ⟨congrArg Sum.inl, Sum.inl.inj⟩)
    | inr r => simp [graph, namedConstant]

end DESTUVPairing.TaggedHierarchy
