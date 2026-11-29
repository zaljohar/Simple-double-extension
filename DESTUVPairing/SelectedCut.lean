import DESTUVPairing.SelectedNaturals

set_option autoImplicit false
set_option maxHeartbeats 0

namespace DESTUVPairing.TaggedHierarchy

open Filter FirstOrder FirstOrder.Language RankSelection

abbrev ChosenRanks := {x : Chosen // ¬ objectOf x}

theorem chosen_le_eventually {x y : Chosen} {f g : Coordinate → Ground}
    (hx : x.val = (f : ChosenGround)) (hy : y.val = (g : ChosenGround)) :
    leOf x y ↔ ∀ᶠ i in filter setup initial, rankLE (f i) (g i) := by
  let p := leFormula (Term.var (L := rankLanguage) false) (Term.var true)
  let v (b : Bool) := if b then y else x
  let w (b : Bool) := if b then g else f
  have hv (b : Bool) : (v b).val = (w b : ChosenGround) := by
    cases b <;> assumption
  have ht := realize_selected p v w hv
  refine (realize_leOf _ _ v).symm.trans (ht.trans ?_)
  exact eventually_congr (Eventually.of_forall fun _ => realize_leOf _ _ _)

theorem rank_rep {x : ChosenRanks} {f : Coordinate → Ground}
    (hx : x.val.val = (f : ChosenGround)) :
    ∀ᶠ i in filter setup initial, ¬ isObject (f i) :=
  Ultrafilter.eventually_not.mpr (mt (chosen_obj_eventually hx).mpr x.property)

def RankLe (x y : ChosenRanks) : Prop := leOf x.val y.val

theorem rankLe_eventually {x y : ChosenRanks} {f g : Coordinate → Ground}
    (hx : x.val.val = (f : ChosenGround)) (hy : y.val.val = (g : ChosenGround)) :
    RankLe x y ↔ ∀ᶠ i in filter setup initial, measure (f i) ≤ measure (g i) := by
  refine (chosen_le_eventually hx hy).trans (eventually_congr ?_)
  filter_upwards [rank_rep hx, rank_rep hy] with i hf hg
  cases h₁ : f i <;> cases h₂ : g i <;> simp [h₁, h₂, isObject, rankLE, measure] at hf hg ⊢

theorem rank_eq_eventually {x y : ChosenRanks} {f g : Coordinate → Ground}
    (hx : x.val.val = (f : ChosenGround)) (hy : y.val.val = (g : ChosenGround)) :
    x = y ↔ ∀ᶠ i in filter setup initial, measure (f i) = measure (g i) := by
  refine Subtype.ext_iff.trans ((chosen_eq_eventually hx hy).trans (eventually_congr ?_))
  filter_upwards [rank_rep hx, rank_rep hy] with i hf hg
  cases h₁ : f i <;> cases h₂ : g i <;> simp [h₁, h₂, isObject, measure] at hf hg ⊢

noncomputable instance : LinearOrder ChosenRanks := by
  classical
  refine
    { le := RankLe
      le_refl := ?_
      le_trans := ?_
      le_antisymm := ?_
      le_total := ?_
      toDecidableLE := Classical.decRel RankLe }
  · intro x
    obtain ⟨f, _, h⟩ := x.val.property
    exact (rankLe_eventually h.symm h.symm).mpr (Eventually.of_forall fun _ => le_rfl)
  · intro x y z hxy hyz
    obtain ⟨f, _, hf⟩ := x.val.property
    obtain ⟨g, _, hg⟩ := y.val.property
    obtain ⟨k, _, hk⟩ := z.val.property
    exact (rankLe_eventually hf.symm hk.symm).mpr
      (((rankLe_eventually hf.symm hg.symm).mp hxy).and ((rankLe_eventually hg.symm hk.symm).mp hyz)
        |>.mono fun _ h => h.1.trans h.2)
  · intro x y hxy hyx
    obtain ⟨f, _, hf⟩ := x.val.property
    obtain ⟨g, _, hg⟩ := y.val.property
    exact (rank_eq_eventually hf.symm hg.symm).mpr
      (((rankLe_eventually hf.symm hg.symm).mp hxy).and ((rankLe_eventually hg.symm hf.symm).mp hyx)
        |>.mono fun _ h => h.1.antisymm h.2)
  · intro x y
    obtain ⟨f, _, hf⟩ := x.val.property
    obtain ⟨g, _, hg⟩ := y.val.property
    exact ((rankLe_eventually hf.symm hg.symm).or (rankLe_eventually hg.symm hf.symm)).mpr
      (Ultrafilter.eventually_or.mp (Eventually.of_forall fun _ => le_total _ _))

theorem rankLt_eventually {x y : ChosenRanks} {f g : Coordinate → Ground}
    (hx : x.val.val = (f : ChosenGround)) (hy : y.val.val = (g : ChosenGround)) :
    x < y ↔ ∀ᶠ i in filter setup initial, measure (f i) < measure (g i) :=
  (not_le.symm.trans (not_congr (rankLe_eventually hy hx))).trans
    (Ultrafilter.eventually_not.symm.trans (eventually_congr (Eventually.of_forall fun _ => not_le)))

def Cut (x : ChosenRanks) : Prop :=
  ∃ f : Coordinate → Ground, x.val.val = (f : ChosenGround) ∧ Low setup initial f

theorem cut_downward {x y : ChosenRanks} (hxy : x ≤ y) (hy : Cut y) : Cut x := by
  obtain ⟨g, hg, hLow⟩ := hy
  obtain ⟨f, hf, he⟩ := x.val.property
  rcases classified setup initial hf with hl | hh
  · exact ⟨f, he.symm, hl⟩
  · have h := (rankLe_eventually he.symm hg).mp hxy
    have hfalse : ∀ᶠ _i : Coordinate in filter setup initial, False :=
      (h.and (low_lt_high setup initial hLow hh)).mono fun _ h' => (not_lt_of_ge h'.1) h'.2
    exact ((eventually_const (f := (filter setup initial : Filter Coordinate))).mp hfalse).elim

noncomputable def boundaryRank (f : Coordinate → Rank)
    (hf : Sum.inr ∘ f ∈ Sections setup initial) : ChosenRanks :=
  ⟨chosenPoint (Sum.inr ∘ f) hf,
    fun h => (eventually_const (f := (filter setup initial : Filter Coordinate))).mp
      ((chosen_obj_eventually (x := chosenPoint _ hf) rfl).mp h)⟩

theorem rank_cut_gap (x : ChosenRanks) (hx : ¬ Cut x) : ∃ y, y < x ∧ ¬ Cut y := by
  obtain ⟨f, hf, he⟩ := x.val.property
  have hh : High setup initial f :=
    (classified setup initial hf).resolve_left fun h => hx ⟨f, he.symm, h⟩
  obtain ⟨n, hn⟩ := smaller_high_boundary setup initial hh
  let g := (result setup initial n).hi
  let y := boundaryRank g (sections_include_boundaries setup initial n).2
  have he' : y.val.val = ((Sum.inr ∘ g : Coordinate → Ground) : ChosenGround) := rfl
  refine ⟨y, (rankLt_eventually he' he.symm).mpr hn, ?_⟩
  rintro ⟨k, hk, hlo⟩
  have hlt := low_lt_high setup initial hlo (upper_boundary_high setup initial n)
  have heq := (rank_eq_eventually hk he').mp (show y = y from rfl)
  have hfalse : ∀ᶠ _i : Coordinate in filter setup initial, False :=
    (heq.and hlt).mono fun _ h => (ne_of_lt h.2) h.1
  exact ((eventually_const (f := (filter setup initial : Filter Coordinate))).mp hfalse).elim

theorem chosen_rank_rep {x : Chosen} {f : Coordinate → Ground}
    (hx : x.val = (f : ChosenGround)) :
    (rankOf x).val = ((Sum.inr ∘ measure ∘ f : Coordinate → Ground) : ChosenGround) := by
  have h : (fun _ : Fin 1 => (f : ChosenGround)) = fun _ => x.val :=
    funext fun _ => hx.symm
  exact (congrArg (Structure.funMap (L := rankLanguage) (n := 1) ()) h.symm).trans
    (Ultraproduct.funMap_cast (L := rankLanguage) (M := fun _ => Ground) (u := filter setup initial)
      (n := 1) () (fun _ => f))

theorem rankOf_isRank (x : Chosen) : ¬ objectOf (rankOf x) := by
  obtain ⟨f, _, hf⟩ := x.property
  have h := (chosen_obj_eventually (chosen_rank_rep hf.symm))
  exact fun hx => (eventually_const (f := (filter setup initial : Filter Coordinate))).mp (h.mp hx)

noncomputable def chosenRank (x : Objects Chosen) : ChosenRanks :=
  ⟨rankOf x.val, rankOf_isRank x.val⟩

noncomputable def chosenAtom : Objects Chosen :=
  ⟨chosenConstant 0, chosenConstant_object 0⟩

theorem chosen_universal (x : Objects Chosen) : objectMem x chosenAtom := by
  obtain ⟨f, _, hf⟩ := x.val.property
  have ho := (chosen_obj_eventually hf.symm).mp x.property
  apply (chosen_mem_eventually (y := chosenAtom.val) hf.symm
    (show chosenAtom.val.val = ((fun _ : Coordinate => namedConstant 0) : ChosenGround) from rfl)).mpr
  refine ho.mono fun i hi => ?_
  cases h : f i with
  | inl a => exact Or.inl rfl
  | inr r =>
    rw [h] at hi
    exact hi.elim

theorem chosen_atom_low : Cut (chosenRank chosenAtom) := by
  have hz := chosen_rank_rep (x := chosenAtom.val)
    (show chosenAtom.val.val = ((fun _ : Coordinate => namedConstant 0) : ChosenGround) from rfl)
  by_contra hn
  obtain ⟨y, hy, _⟩ := rank_cut_gap _ hn
  obtain ⟨f, _, hf⟩ := y.val.property
  have he := (rankLt_eventually hf.symm hz).mp hy
  have hnone : ∀ᶠ _i : Coordinate in filter setup initial, False := by
    refine he.mono fun i hi => ?_
    change measure (f i) < measure (namedConstant 0) at hi
    have hi' : (measure (f i)).toOrd.val < (0 : Ordinal) := by
      have h := Ordinal.ToType.mk.symm.strictMono hi
      change (measure (f i)).toOrd.val < (measure (namedConstant 0)).toOrd.val at h
      simp [measure, namedConstant, stageAtom, universal, Ordinal.ToType.toOrd] at h
    exact (not_lt_of_ge (show (0 : Ordinal) ≤ (measure (f i)).toOrd.val from zero_le)) hi'
  exact (eventually_const (f := (filter setup initial : Filter Coordinate))).mp hnone

end DESTUVPairing.TaggedHierarchy
