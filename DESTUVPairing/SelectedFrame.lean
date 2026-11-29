import DESTUVPairing.SelectedBounds
import DESTUVPairing.RankFrame

set_option autoImplicit false
set_option maxHeartbeats 0

namespace DESTUVPairing.TaggedHierarchy

open Filter RankSelection

abbrev FrameObjects := Objects Chosen

def chosenUniform (a : FrameObjects) : Prop := Cut (chosenRank a)

theorem chosen_extensional (a b : FrameObjects)
    (h : E objectMem a = E objectMem b) : a = b := by
  obtain ⟨f, hf⟩ := object_section a
  obtain ⟨g, hg⟩ := object_section b
  have he : ∀ x, objectMem x b ↔ (.mem 0 1 : Formula).eval objectMem objectMem (upd (fun _ => a) 0 x) :=
    fun x => Iff.of_eq (congrArg (fun s : Set FrameObjects => x ∈ s) h.symm)
  have ht := (representation_eventually (.mem 0 1) (fun _ => a) b (fun _ => f) g (fun _ => hf) hg).mp he
  apply Subtype.ext
  apply (chosen_eq_eventually (x := a.val) (y := b.val) hf hg).mpr
  refine ht.mono fun i hi => ?_
  have heq : f i = g i := extensionality _ _ (fun x => (hi x).symm)
  exact congrArg Sum.inl heq

private theorem not_atom_eventually (a : FrameObjects) (h : a ≠ chosenAtom)
    {f : Coordinate → Stage height}
    (hf : a.val.val = ((Sum.inl ∘ f : Coordinate → Ground) : ChosenGround)) :
    ∀ᶠ i in filter setup initial, (f i).val ≠ atom := by
  have hEq : ¬ a.val = chosenAtom.val := fun he => h (Subtype.ext he)
  have ht := Ultrafilter.eventually_not.mpr
    (mt (chosen_eq_eventually (x := a.val) (y := chosenAtom.val) hf
      (show chosenAtom.val.val = ((fun _ : Coordinate => namedConstant 0) : ChosenGround) from rfl)).mpr hEq)
  exact ht.mono fun i hi he => hi (congrArg Sum.inl (Subtype.ext he))

theorem chosen_low_members (a : FrameObjects) (ha : chosenUniform a) (hne : a ≠ chosenAtom)
    (x : FrameObjects) (hx : objectMem x a) : chosenUniform x := by
  obtain ⟨f, hf⟩ := object_section x
  obtain ⟨g, hg⟩ := object_section a
  apply cut_downward (y := chosenRank a) _ ha
  apply (rankLe_eventually (chosen_rank_rep hf) (chosen_rank_rep hg)).mpr
  filter_upwards [(chosen_mem_eventually (x := x.val) (y := a.val) hf hg).mp hx,
    not_atom_eventually a hne hg] with i hm hn
  have h : (f i).val ∈ (g i).val := Or.resolve_left hm hn
  exact Ordinal.ToType.mk.monotone (show
    (⟨(f i).val.rank, (f i).property.2⟩ : Set.Iio height) ≤ ⟨(g i).val.rank, (g i).property.2⟩
    from (ZFSet.rank_lt_of_mem h).le)

theorem chosen_subset_rank (a b : FrameObjects) (ha : a ≠ chosenAtom) (hb : b ≠ chosenAtom)
    (h : Sub objectMem a b) : chosenRank a ≤ chosenRank b := by
  obtain ⟨f, hf⟩ := object_section a
  obtain ⟨g, hg⟩ := object_section b
  let p := Formula.and (.mem 0 1) (.neg (.mem 0 2))
  let v (j : Nat) := if j = 1 then a else b
  let vals (j : Nat) := if j = 1 then f else g
  have hVals (j : Nat) : (v j).val.val = ((Sum.inl ∘ vals j : Coordinate → Ground) : ChosenGround) := by
    by_cases e : j = 1 <;> simp [v, vals, e, hf, hg] <;> rfl
  have hZero : ∀ x, objectMem x (chosenNat 0) ↔ p.eval objectMem objectMem (upd v 0 x) := by
    intro x
    change objectMem x (chosenNat 0) ↔ objectMem x a ∧ ¬ objectMem x b
    exact iff_of_false (chosen_zero x) (fun hx => hx.2 (h x hx.1))
  have ht := (representation_eventually p v (chosenNat 0) vals (fun _ => stageNatural 0)
    hVals rfl).mp hZero
  apply (rankLe_eventually (chosen_rank_rep hf) (chosen_rank_rep hg)).mpr
  filter_upwards [ht, not_atom_eventually a ha hf, not_atom_eventually b hb hg] with i hi hfa hgb
  have hSub : Sub mem (f i) (g i) := by
    intro x hx
    by_contra hn
    exact stage_zero height_reflects.1 x ((hi x).mpr ⟨hx, hn⟩)
  exact Ordinal.ToType.mk.monotone (show
    (⟨(f i).val.rank, (f i).property.2⟩ : Set.Iio height) ≤ ⟨(g i).val.rank, (g i).property.2⟩
    from rank_subset hfa hgb hSub)

theorem chosen_unbounded (r : ChosenRanks) : ∃ x : FrameObjects, r < chosenRank x := by
  by_contra! h
  let p := Formula.neg .bot
  let v : Nat → FrameObjects := fun _ => chosenAtom
  obtain ⟨f, hf⟩ := object_section chosenAtom
  obtain ⟨g, hg⟩ := rank_section r
  have ht := (bound_eventually p v r (fun _ => f) g (fun _ => hf) hg).mp (fun x _ => h x)
  have hFalse : ∀ᶠ _i : Coordinate in filter setup initial, False := ht.mono fun i hi => by
    let t := (g i).toOrd.val + 1
    have ht' : t < height := height_reflects.2.1.succ_lt (g i).toOrd.property
    have h₂ : 2 < height := (Ordinal.ofNat_lt_omega0 2).trans height_reflects.1
    let x : Stage height := ⟨tower t, good_tower t, (rank_tower t).symm ▸ max_lt h₂ ht'⟩
    have h' := hi x (fun hn => hn)
    have hx : t ≤ x.val.rank := by
      change t ≤ (tower t).rank
      rw [rank_tower]
      exact le_max_right _ _
    exact (lt_add_one (g i).toOrd.val).not_ge (hx.trans h')
  exact (eventually_const (f := (filter setup initial : Filter Coordinate))).mp hFalse

theorem chosen_fresh (l : List FrameObjects) : ∃ a, ¬ chosenUniform a ∧ a ∉ l := by
  let q := boundaryRank (result setup initial 0).hi (sections_include_boundaries setup initial 0).2
  have hq : ¬ Cut q := by
    rintro ⟨f, hf, hl⟩
    have he := (rank_eq_eventually hf (show q.val.val =
      ((Sum.inr ∘ (result setup initial 0).hi : Coordinate → Ground) : ChosenGround) from rfl)).mp
        (show q = q from rfl)
    have hFalse : ∀ᶠ _i : Coordinate in filter setup initial, False :=
      (he.and (low_lt_high setup initial hl (upper_boundary_high setup initial 0))).mono
        fun _ h => (ne_of_lt h.2) h.1
    exact (eventually_const (f := (filter setup initial : Filter Coordinate))).mp hFalse
  let t : ChosenRanks := l.foldr (fun a r => max (chosenRank a) r) q
  have hbase : q ≤ t := by
    induction l with
    | nil => exact le_rfl
    | cons a l ih => exact ih.trans (le_max_right _ _)
  have hList (a : FrameObjects) (ha : a ∈ l) : chosenRank a ≤ t := by
    clear hbase
    induction l with
    | nil => simp at ha
    | cons b l ih =>
      rcases List.mem_cons.mp ha with rfl | ha
      · exact le_max_left _ _
      · exact (ih ha).trans (le_max_right _ _)
  obtain ⟨a, ha⟩ := chosen_unbounded t
  exact ⟨a, fun h => hq (cut_downward (hbase.trans ha.le) h),
    fun hm => (ha.not_ge) (hList a hm)⟩

theorem countable_objects : Countable FrameObjects := by
  let : Countable Chosen :=
    (selectedCarrier_countable setup initial).to_subtype
  infer_instance

theorem countable_ranks : Countable ChosenRanks := by
  let : Countable Chosen :=
    (selectedCarrier_countable setup initial).to_subtype
  infer_instance

noncomputable def chosenFrame (active : Set Formula) :
    RankFrame FrameObjects ChosenRanks active where
  m := objectMem
  U := {a | chosenUniform a}
  C := {t | Cut t}
  rank := chosenRank
  v := chosenAtom
  num := chosenNat
  w := chosenOmega
  countable := countable_objects
  ext1 := chosen_extensional
  v_in := chosen_atom_low
  v_all := chosen_universal
  rank_cut _ := Iff.rfl
  lower := cut_downward
  upper_gap := rank_cut_gap
  outside_fresh := chosen_fresh
  low_members := chosen_low_members
  subset_rank := chosen_subset_rank
  rank_rep S hd t ht := by
    obtain ⟨p, _, v, rfl⟩ := hd
    obtain ⟨a, ha, hlow⟩ := chosen_rep p v t ht
    exact ⟨a, Set.ext ha, hlow⟩
  rank_sup S hd t ht := by
    obtain ⟨p, _, v, rfl⟩ := hd
    exact chosen_sup p v t ht
  protected_reflect S hp a h := by
    obtain ⟨p, _, _, v, hv, rfl⟩ := hp
    exact chosen_protected p v a hv (fun x =>
      Iff.of_eq (congrArg (fun S : Set FrameObjects => x ∈ S) h))
  zero := chosen_zero
  succ := chosen_succ
  omega_exact := chosen_omega_exact

end DESTUVPairing.TaggedHierarchy
