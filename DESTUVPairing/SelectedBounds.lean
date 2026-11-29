import DESTUVPairing.SelectedRepresentation

set_option autoImplicit false
set_option maxHeartbeats 0

namespace DESTUVPairing.TaggedHierarchy

open Filter FirstOrder FirstOrder.Language RankSelection

private abbrev Params := Nat ⊕ Unit

private def secondRename : Params → Params ⊕ Unit :=
  Sum.elim (fun j => .inl (.inl j)) Sum.inr

noncomputable def boundFormula (p : Formula) : rankLanguage.Formula Params :=
  let guard := objectFormula (.var (.inr ()))
  let body := (translate p).relabel repRename
  let check := leFormula (rankTerm (.var (.inr ()))) (.var (.inl (.inr ())))
  (guard.imp (body.imp check)).iAlls Unit

theorem realize_bound {A : Type*} [rankLanguage.Structure A]
    (p : Formula) (v : Nat → Objects A) (t : A) :
    (boundFormula p).Realize (Sum.elim (Subtype.val ∘ v) fun _ => t) ↔
      ∀ x, p.eval objectMem objectMem (upd v 0 x) → leOf (rankOf x.val) t := by
  simp only [boundFormula, Formula.realize_iAlls, Formula.realize_imp,
    realize_object, realize_leOf, Formula.realize_relabel, Term.realize_var]
  have hv (f : Unit → A) (h : objectOf (f ())) :
      Sum.elim (Sum.elim (Subtype.val ∘ v) fun _ => t) f ∘ repRename =
        Subtype.val ∘ upd v 0 ⟨f (), h⟩ := by
    funext j
    by_cases he : j = 0 <;> simp [repRename, upd, he]
  refine ⟨?_, ?_⟩
  · intro h x hx
    have ht := h (fun _ => x.val) x.property
    rw [hv _ x.property] at ht
    exact ht ((translate_realize _ _).mpr hx)
  · intro h f hf hpred
    rw [hv f hf] at hpred
    exact h ⟨f (), hf⟩ ((translate_realize _ _).mp hpred)

theorem ground_realize_bound (p : Formula) (v : Nat → Stage height) (t : Rank) :
    (boundFormula p).Realize (Sum.elim (Sum.inl ∘ v) fun _ => Sum.inr t) ↔
      ∀ x, p.eval mem mem (upd v 0 x) → x.val.rank ≤ t.toOrd.val := by
  refine (realize_bound p (asGroundObject ∘ v) (.inr t : Ground)).trans ?_
  have upd_eq (x : Stage height) :
      upd (asGroundObject ∘ v) 0 (asGroundObject x) = asGroundObject ∘ upd v 0 x := by
    funext k
    by_cases h : k = 0 <;> simp [upd, h]
  have hRank (x : Stage height) :
      leOf (rankOf (asGroundObject x).val) (.inr t) ↔ x.val.rank ≤ t.toOrd.val := by
    change Ordinal.ToType.mk ⟨x.val.rank, x.property.2⟩ ≤ t ↔ x.val.rank ≤ t.toOrd.val
    rw [← Ordinal.ToType.mk.symm.le_iff_le, OrderIso.symm_apply_apply]
    rfl
  constructor
  · intro h x hx
    apply (hRank x).mp
    apply h (asGroundObject x)
    exact (upd_eq x).symm ▸ (ground_eval p _).mpr hx
  · intro h x hx
    obtain ⟨y, rfl⟩ := groundObjectEquiv.surjective x
    change p.eval objectMem objectMem (upd (asGroundObject ∘ v) 0 (asGroundObject y)) at hx
    rw [upd_eq] at hx
    exact (hRank y).mpr (h y ((ground_eval p _).mp hx))

theorem rank_section (x : ChosenRanks) :
    ∃ g : Coordinate → Rank,
      x.val.val = ((Sum.inr ∘ g : Coordinate → Ground) : ChosenGround) := by
  obtain ⟨f, _, hf⟩ := x.val.property
  refine ⟨measure ∘ f, hf.symm.trans (Quotient.sound ?_)⟩
  refine (rank_rep hf.symm).mono fun i hi => ?_
  cases he : f i with
  | inr a => simp [he, measure]
  | inl a =>
    rw [he] at hi
    exact (hi trivial).elim

theorem bound_eventually (p : Formula) (v : Nat → Objects Chosen) (t : ChosenRanks)
    (f : Nat → Coordinate → Stage height) (g : Coordinate → Rank)
    (hf : ∀ j, (v j).val.val = ((Sum.inl ∘ f j : Coordinate → Ground) : ChosenGround))
    (hg : t.val.val = ((Sum.inr ∘ g : Coordinate → Ground) : ChosenGround)) :
    (∀ x, p.eval objectMem objectMem (upd v 0 x) → chosenRank x ≤ t) ↔
      ∀ᶠ i in filter setup initial, ∀ x, p.eval mem mem (upd (fun j => f j i) 0 x) →
        x.val.rank ≤ (g i).toOrd.val := by
  let w : Params → Chosen := Sum.elim (Subtype.val ∘ v) fun _ => t.val
  let z : Params → Coordinate → Ground := Sum.elim (fun j => Sum.inl ∘ f j) fun _ => Sum.inr ∘ g
  have h (j : Params) : (w j).val = (z j : ChosenGround) := by
    rcases j with j | j
    · exact hf j
    · exact hg
  exact (realize_bound p v t.val).symm.trans ((realize_selected _ w z h).trans
    (eventually_congr (Eventually.of_forall fun i => by
      have hi : (fun j => z j i) = Sum.elim (fun j => Sum.inl (f j i)) (fun _ => Sum.inr (g i)) := by
        funext j
        cases j <;> rfl
      rw [hi]
      exact ground_realize_bound p (fun j => f j i) (g i))))

noncomputable def supFormula (p : Formula) : rankLanguage.Formula Nat :=
  let si : rankLanguage.Formula Params := (objectFormula (.var (.inr ()))).not
  let ri : rankLanguage.Formula (Params ⊕ Unit) := (objectFormula (.var (.inr ()))).not
  let other := (boundFormula p).relabel secondRename
  let le := leFormula (.var (.inl (.inr ()))) (.var (.inr ()))
  ((si ⊓ boundFormula p) ⊓ (ri.imp (other.imp le)).iAlls Unit).iExs Unit

theorem realize_sup {A : Type*} [rankLanguage.Structure A]
    (p : Formula) (v : Nat → Objects A) :
    (supFormula p).Realize (Subtype.val ∘ v) ↔
      ∃ t : A, ¬ objectOf t ∧
        (∀ x, p.eval objectMem objectMem (upd v 0 x) → leOf (rankOf x.val) t) ∧
        ∀ r : A, ¬ objectOf r →
          (∀ x, p.eval objectMem objectMem (upd v 0 x) → leOf (rankOf x.val) r) → leOf t r := by
  simp only [supFormula, Formula.realize_iExs, Formula.realize_iAlls, Formula.realize_inf,
    Formula.realize_imp, Formula.realize_not, realize_object, realize_leOf, Term.realize_var,
    Formula.realize_relabel]
  have hEnv (f g : Unit → A) :
      Sum.elim (Sum.elim (Subtype.val ∘ v) f) g ∘
        secondRename =
        Sum.elim (Subtype.val ∘ v) g := by
    funext j
    cases j <;> rfl
  simp only [hEnv]
  constructor
  · rintro ⟨f, ⟨hf, hb⟩, hmin⟩
    refine ⟨f (), hf, (realize_bound _ _ _).mp hb, fun r hr hbr => ?_⟩
    exact hmin (fun _ => r) hr ((realize_bound _ _ _).mpr hbr)
  · rintro ⟨t, ht, hb, hm⟩
    exact ⟨fun _ => t, ⟨ht, (realize_bound _ _ _).mpr hb⟩,
      fun f hf hbf => hm (f ()) hf ((realize_bound _ _ _).mp hbf)⟩

theorem ground_sup (p : Formula) (v : Nat → Stage height) (t : Rank)
    (h : ∀ x, p.eval mem mem (upd v 0 x) → x.val.rank ≤ t.toOrd.val) :
    (supFormula p).Realize (fun j => (Sum.inl (v j) : Ground)) := by
  let S := {x : Stage height // p.eval mem mem (upd v 0 x)}
  let s := ⨆ x : S, x.val.val.rank
  have hs : s ≤ t.toOrd.val := Ordinal.iSup_le fun x => h x.val x.property
  let r : Rank := Ordinal.ToType.mk ⟨s, hs.trans_lt t.toOrd.property⟩
  have bound_iff (b : Rank) :
      (∀ x, p.eval objectMem objectMem (upd (asGroundObject ∘ v) 0 x) →
          leOf (rankOf x.val) (.inr b : Ground)) ↔
        ∀ x, p.eval mem mem (upd v 0 x) → x.val.rank ≤ b.toOrd.val :=
    (realize_bound p (asGroundObject ∘ v) (.inr b : Ground)).symm.trans (ground_realize_bound p v b)
  apply (realize_sup p (asGroundObject ∘ v)).mpr
  refine ⟨.inr r, id, (bound_iff r).mpr ?_, ?_⟩
  · intro x hx
    have he : r.toOrd.val = s := congrArg Subtype.val (Ordinal.ToType.mk.symm_apply_apply _)
    rw [he]
    exact Ordinal.le_iSup (fun z : S => z.val.val.rank) ⟨x, hx⟩
  · intro b hb hBound
    cases b with
    | inl x => exact (hb trivial).elim
    | inr q =>
      change r ≤ q
      apply Ordinal.ToType.mk.symm.le_iff_le.mp
      change r.toOrd ≤ q.toOrd
      have he : r.toOrd.val = s := congrArg Subtype.val (Ordinal.ToType.mk.symm_apply_apply _)
      change r.toOrd.val ≤ q.toOrd.val
      rw [he]
      exact Ordinal.iSup_le fun x : S => (bound_iff q).mp hBound x.val x.property

theorem chosen_sup (p : Formula) (v : Nat → Objects Chosen) (t : ChosenRanks)
    (h : ∀ x, p.eval objectMem objectMem (upd v 0 x) → chosenRank x ≤ t) :
    ∃ s : ChosenRanks,
      (∀ x, p.eval objectMem objectMem (upd v 0 x) → chosenRank x ≤ s) ∧
      ∀ r : ChosenRanks, r < s → ∃ x, p.eval objectMem objectMem (upd v 0 x) ∧ r < chosenRank x := by
  classical
  choose f hf using fun j => object_section (v j)
  obtain ⟨g, hg⟩ := rank_section t
  have hb := (bound_eventually p v t f g hf hg).mp h
  have hl := realize_selected (supFormula p) (Subtype.val ∘ v) (fun j => Sum.inl ∘ f j) hf
  have hh : (supFormula p).Realize (Subtype.val ∘ v) :=
    hl.mpr (hb.mono fun i hi => ground_sup p (fun j => f j i) (g i) hi)
  obtain ⟨s, hs, hBound, hMin⟩ := (realize_sup p v).mp hh
  refine ⟨⟨s, hs⟩, hBound, fun r hr => ?_⟩
  by_contra! hn
  have he := hMin r.val r.property (hn)
  exact hr.not_ge he

noncomputable def existsRepFormula (p : Formula) (tight : Bool) : rankLanguage.Formula Params :=
  ((objectFormula (.var (.inr ()))) ⊓
    ((representationFormula p).relabel secondRename) ⊓
    (if tight then leFormula (rankTerm (.var (.inr ()))) (.var (.inl (.inr ()))) else ⊤)).iExs Unit

theorem realize_existsRep {A : Type*} [rankLanguage.Structure A]
    (p : Formula) (v : Nat → Objects A) (t : A) (tight : Bool) :
    (existsRepFormula p tight).Realize (Sum.elim (Subtype.val ∘ v) fun _ => t) ↔
      ∃ y : Objects A, (∀ x, objectMem x y ↔ p.eval objectMem objectMem (upd v 0 x)) ∧
        (tight = true → leOf (rankOf y.val) t) := by
  simp only [existsRepFormula, Formula.realize_iExs, Formula.realize_inf, realize_object,
    Formula.realize_relabel, Term.realize_var]
  have hEnv (f : Unit → A) :
      Sum.elim (Sum.elim (Subtype.val ∘ v) (fun _ => t)) f ∘
        secondRename =
        Sum.elim (Subtype.val ∘ v) f := by
    funext j
    cases j <;> rfl
  simp only [hEnv]
  cases tight
  · simp only [Bool.false_eq_true, false_implies, and_true, ite_false,
      Formula.realize_top]
    exact ⟨fun ⟨f, hf, h⟩ => ⟨⟨f (), hf⟩, (realize_representation _ _ _).mp h⟩,
      fun ⟨y, hy⟩ => ⟨fun _ => y.val, y.property, (realize_representation _ _ _).mpr hy⟩⟩
  · simp only [ite_true, true_implies, realize_leOf]
    exact ⟨fun ⟨f, ⟨hf, h⟩, he⟩ => ⟨⟨f (), hf⟩, (realize_representation _ _ _).mp h, he⟩,
      fun ⟨y, hy, hle⟩ => ⟨fun _ => y.val, ⟨y.property, (realize_representation _ _ _).mpr hy⟩, hle⟩⟩

theorem ground_existsRep (p : Formula) (v : Nat → Stage height) (t q : Rank) (tight : Bool)
    (h : ∀ x, p.eval mem mem (upd v 0 x) → x.val.rank ≤ t.toOrd.val)
    (hCap : tight = true → max 2 (t.toOrd.val + 1) ≤ q.toOrd.val) :
    (existsRepFormula p tight).Realize (Sum.elim (fun j => (Sum.inl (v j) : Ground)) fun _ => Sum.inr q) := by
  have h2 : 2 < height := (Ordinal.ofNat_lt_omega0 2).trans height_reflects.1
  obtain ⟨a, ha, _, hr⟩ := bounded_rep height_reflects.2.1 h2 (Extension mem p v) t.toOrd.val
    t.toOrd.property h
  have he (x : Stage height) : mem x a ↔ p.eval mem mem (upd v 0 x) :=
    Iff.of_eq (congrArg (fun S : Set (Stage height) => x ∈ S) ha)
  have hr' := (ground_realize_representation p v a).mpr he
  apply (realize_existsRep p (asGroundObject ∘ v) (.inr q : Ground) tight).mpr
  refine ⟨asGroundObject a, (realize_representation _ _ _).mp hr', fun ht => ?_⟩
  change Ordinal.ToType.mk ⟨a.val.rank, a.property.2⟩ ≤ q
  have hLe := Ordinal.ToType.mk.monotone (show (⟨a.val.rank, a.property.2⟩ : Set.Iio height) ≤
    q.toOrd from hr.trans (hCap ht))
  simpa only [Ordinal.ToType.toOrd, OrderIso.apply_symm_apply] using hLe

theorem chosen_rep (p : Formula) (v : Nat → Objects Chosen) (t : ChosenRanks)
    (h : ∀ x, p.eval objectMem objectMem (upd v 0 x) → chosenRank x ≤ t) :
    ∃ y : Objects Chosen, (∀ x, objectMem x y ↔ p.eval objectMem objectMem (upd v 0 x)) ∧
      (Cut t → Cut (chosenRank y)) := by
  classical
  choose f hf using fun j => object_section (v j)
  obtain ⟨g, hg⟩ := rank_section t
  have hb := (bound_eventually p v t f g hf hg).mp h
  have transfer (q : ChosenRanks) (k : Coordinate → Rank)
      (hk : q.val.val = ((Sum.inr ∘ k : Coordinate → Ground) : ChosenGround))
      (tight : Bool)
      (hc : ∀ᶠ i in filter setup initial, tight = true →
        max 2 ((g i).toOrd.val + 1) ≤ (k i).toOrd.val) :
      ∃ y : Objects Chosen, (∀ x, objectMem x y ↔ p.eval objectMem objectMem (upd v 0 x)) ∧
        (tight = true → chosenRank y ≤ q) := by
    let w : Params → Chosen := Sum.elim (Subtype.val ∘ v) fun _ => q.val
    let z : Params → Coordinate → Ground := Sum.elim (fun j => Sum.inl ∘ f j) fun _ => Sum.inr ∘ k
    have he (j : Params) : (w j).val = (z j : ChosenGround) := by
      rcases j with j | j
      · exact hf j
      · exact hk
    apply (realize_existsRep p v q.val tight).mp
    apply (realize_selected _ w z he).mpr
    filter_upwards [hb, hc] with i hBound hCap
    have hv : (fun j => z j i) = Sum.elim (fun j => Sum.inl (f j i)) (fun _ => Sum.inr (k i)) := by
      funext j
      cases j <;> rfl
    rw [hv]
    exact ground_existsRep p (fun j => f j i) (g i) (k i) tight hBound hCap
  by_cases ht : Cut t
  · obtain ⟨a, ha, hLow⟩ := ht
    obtain ⟨n, hn⟩ := before_later_lower_boundary setup initial hLow
    let lower := (result setup initial n).lo
    let q := boundaryRank lower (sections_include_boundaries setup initial n).1
    have hq : Cut q := ⟨_, rfl, lower_boundary_low setup initial n⟩
    have hEq := (rank_eq_eventually ha hg).mp (show t = t from rfl)
    have hCap : ∀ᶠ i in filter setup initial, true = true →
        max 2 ((g i).toOrd.val + 1) ≤ (lower i).toOrd.val := by
      filter_upwards [hn n le_rfl, hEq, boundaries_preserve setup initial n] with i hi he hAllowed _
      change measure (a i) < lower i at hi
      change measure (a i) = g i at he
      rw [he] at hi
      have hr := Ordinal.ToType.mk.symm.strictMono hi
      change (g i).toOrd.val < (lower i).toOrd.val at hr
      have hrfl := candidate_reflects hAllowed.1
      exact max_le ((Ordinal.ofNat_lt_omega0 2).trans hrfl.1).le
        (hrfl.2.1.succ_lt hr).le
    obtain ⟨y, hy, hr⟩ := transfer q lower rfl true hCap
    exact ⟨y, hy, fun _ => cut_downward (hr rfl) hq⟩
  · obtain ⟨y, hy, _⟩ := transfer t g hg false (Eventually.of_forall fun _ h => Bool.noConfusion h)
    exact ⟨y, hy, fun h => (ht h).elim⟩

end DESTUVPairing.TaggedHierarchy
