import DESTUVPairing.SelectedCut
import Mathlib.Order.Filter.Finite

set_option autoImplicit false
set_option maxHeartbeats 0

namespace DESTUVPairing.TaggedHierarchy

open Filter FirstOrder FirstOrder.Language RankSelection

private abbrev RepVars := Nat ⊕ Unit
private abbrev BodyVars := RepVars ⊕ Unit

/-- The original distinguished variable is interpreted by the bound object.
    Other free names retain their original parameter positions. -/
def repRename (j : Nat) : BodyVars :=
  if j = 0 then .inr () else .inl (.inl j)

noncomputable def representationFormula (p : Formula) : rankLanguage.Formula RepVars :=
  ((objectFormula (.var (.inr ()))).imp
      ((memFormula (.var (.inr ())) (.var (.inl (.inr ())))).iff
        ((translate p).relabel repRename))).iAlls Unit

theorem realize_representation {A : Type*} [rankLanguage.Structure A]
    (p : Formula) (v : Nat → Objects A) (y : Objects A) :
    (representationFormula p).Realize (Sum.elim (Subtype.val ∘ v) fun _ => y.val) ↔
      ∀ x, objectMem x y ↔ p.eval objectMem objectMem (upd v 0 x) := by
  simp only [representationFormula, Formula.realize_iAlls, Formula.realize_imp,
    Formula.realize_iff, realize_object, realize_memOf, Formula.realize_relabel, Term.realize_var]
  have hv (f : Unit → A) (h : objectOf (f ())) :
      Sum.elim (Sum.elim (Subtype.val ∘ v) fun _ => y.val) f ∘ repRename =
        Subtype.val ∘ upd v 0 ⟨f (), h⟩ := by
    funext j
    by_cases he : j = 0 <;> simp [repRename, upd, he]
  refine ⟨fun h x => ?_, fun h f hf => ?_⟩
  · have ht := h (fun _ => x.val) x.property
    rw [hv _ x.property] at ht
    exact ht.trans (translate_realize _ _)
  · rw [hv f hf]
    exact (h ⟨f (), hf⟩).trans (translate_realize _ _).symm

def fromGroundObject : Objects Ground → Stage height
  | ⟨.inl z, _⟩ => z
  | ⟨.inr _, h⟩ => False.elim h

def asGroundObject (z : Stage height) : Objects Ground := ⟨.inl z, trivial⟩

def groundObjectEquiv : Stage height ≃ Objects Ground where
  toFun := asGroundObject
  invFun := fromGroundObject
  left_inv := fun _ => rfl
  right_inv := by
    rintro ⟨x, hx⟩
    cases x
    · rfl
    · exact hx.elim

theorem ground_eval (p : Formula) (v : Nat → Stage height) :
    p.eval objectMem objectMem (asGroundObject ∘ v) ↔ p.eval mem mem v := by
  have upd_eq (j : Nat) (x : Stage height) (w : Nat → Stage height) :
      upd (asGroundObject ∘ w) j (asGroundObject x) = asGroundObject ∘ upd w j x := by
    funext k
    by_cases h : k = j <;> simp [upd, h]
  induction p generalizing v with
  | eq j k =>
    change asGroundObject (v j) = asGroundObject (v k) ↔ v j = v k
    exact ⟨fun h => groundObjectEquiv.injective h, fun h => congrArg asGroundObject h⟩
  | mem | mem2 | bot => rfl
  | neg p ih => exact not_congr (ih v)
  | and p q hp hq => exact and_congr (hp v) (hq v)
  | or p q hp hq => exact or_congr (hp v) (hq v)
  | imp p q hp hq => exact imp_congr (hp v) (hq v)
  | iff p q hp hq => exact iff_congr (hp v) (hq v)
  | all j p ih =>
    change (∀ x, p.eval objectMem objectMem (upd (asGroundObject ∘ v) j x)) ↔ _
    constructor
    · intro h x
      exact (ih (upd v j x)).mp (upd_eq j x v ▸ h (asGroundObject x))
    · intro h x
      obtain ⟨y, rfl⟩ := groundObjectEquiv.surjective x
      exact (upd_eq j y v).symm ▸ (ih _).mpr (h y)
  | ex j p ih =>
    change (∃ x, p.eval objectMem objectMem (upd (asGroundObject ∘ v) j x)) ↔ _
    constructor
    · rintro ⟨x, hx⟩
      obtain ⟨y, rfl⟩ := groundObjectEquiv.surjective x
      exact ⟨y, (ih _).mp (upd_eq j y v ▸ hx)⟩
    · rintro ⟨x, hx⟩
      exact ⟨asGroundObject x, (upd_eq j x v).symm ▸ (ih _).mpr hx⟩

theorem ground_realize_representation (p : Formula) (v : Nat → Stage height) (y : Stage height) :
    (representationFormula p).Realize (Sum.elim (fun i => (Sum.inl (v i) : Ground)) fun _ => Sum.inl y) ↔
      ∀ x, mem x y ↔ p.eval mem mem (upd v 0 x) := by
  refine (realize_representation p (asGroundObject ∘ v) (asGroundObject y)).trans ?_
  have upd_eq (x : Stage height) :
      upd (asGroundObject ∘ v) 0 (asGroundObject x) = asGroundObject ∘ upd v 0 x := by
    funext k
    by_cases h : k = 0 <;> simp [upd, h]
  constructor
  · intro h x
    have h' := h (asGroundObject x)
    rw [upd_eq] at h'
    exact h'.trans (ground_eval p _)
  · intro h x
    obtain ⟨z, rfl⟩ := groundObjectEquiv.surjective x
    change mem z y ↔ p.eval objectMem objectMem (upd (asGroundObject ∘ v) 0 (asGroundObject z))
    rw [upd_eq]
    exact (h z).trans (ground_eval p _).symm

theorem object_section (x : Objects Chosen) :
    ∃ g : Coordinate → Stage height,
      x.val.val = ((Sum.inl ∘ g : Coordinate → Ground) : ChosenGround) := by
  obtain ⟨f, _, hf⟩ := x.val.property
  have ht := (chosen_obj_eventually hf.symm).mp x.property
  let g (i : Coordinate) : Stage height := (f i).getLeft?.getD stageAtom
  refine ⟨g, hf.symm.trans (Quotient.sound ?_)⟩
  refine ht.mono fun i hi => ?_
  cases he : f i with
  | inl a => simp [g, he]
  | inr r =>
    rw [he] at hi
    exact hi.elim

theorem representation_eventually (p : Formula) (v : Nat → Objects Chosen) (y : Objects Chosen)
    (f : Nat → Coordinate → Stage height) (g : Coordinate → Stage height)
    (hf : ∀ j, (v j).val.val = ((Sum.inl ∘ f j : Coordinate → Ground) : ChosenGround))
    (hg : y.val.val = ((Sum.inl ∘ g : Coordinate → Ground) : ChosenGround)) :
    (∀ x, objectMem x y ↔ p.eval objectMem objectMem (upd v 0 x)) ↔
      ∀ᶠ i in filter setup initial, ∀ x, mem x (g i) ↔ p.eval mem mem (upd (fun j => f j i) 0 x) := by
  let w : RepVars → Chosen := Sum.elim (Subtype.val ∘ v) fun _ => y.val
  let z : RepVars → Coordinate → Ground := Sum.elim (fun j => Sum.inl ∘ f j) fun _ => Sum.inl ∘ g
  have h (i : RepVars) : (w i).val = (z i : ChosenGround) := by
    rcases i with i | i
    · exact hf i
    · exact hg
  refine (realize_representation p v y).symm.trans ((realize_selected _ w z h).trans ?_)
  apply eventually_congr
  exact Eventually.of_forall fun i => by
    have hi : (fun j => z j i) = Sum.elim (fun j => Sum.inl (f j i)) (fun _ => Sum.inl (g i)) := by
      funext j
      cases j <;> rfl
    rw [hi]
    exact ground_realize_representation p (fun j => f j i) (g i)

private theorem low_object_ranks (x : Objects Chosen) (g : Coordinate → Stage height)
    (hg : x.val.val = ((Sum.inl ∘ g : Coordinate → Ground) : ChosenGround))
    (h : Cut (chosenRank x)) :
    ∃ n, ∀ m ≥ n, ∀ᶠ i in filter setup initial,
      (g i).val.rank < ((result setup initial m).lo i).toOrd.val := by
  obtain ⟨f, hf, hlo⟩ := h
  obtain ⟨n, hn⟩ := before_later_lower_boundary setup initial hlo
  have hRank := chosen_rank_rep hg
  have he := (rank_eq_eventually hf hRank).mp (show chosenRank x = chosenRank x from rfl)
  refine ⟨n, fun m hm => ?_⟩
  filter_upwards [hn m hm, he] with i hi heq
  have heq' : measure (f i) = measure (Sum.inl (g i)) := heq
  change measure (f i) < _ at hi
  rw [heq'] at hi
  have h' := Ordinal.ToType.mk.symm.strictMono hi
  change (Ordinal.ToType.mk.symm (measure (Sum.inl (g i)))).val < _ at h'
  simpa only [measure, Ordinal.ToType.toOrd, OrderIso.symm_apply_apply] using h'

/-- Representatives of predicates with low free parameters are low. -/
theorem chosen_protected (p : Formula) (v : Nat → Objects Chosen) (y : Objects Chosen)
    (hparams : ∀ j, p.free j → j ≠ 0 → Cut (chosenRank (v j)))
    (hy : ∀ x, objectMem x y ↔ p.eval objectMem objectMem (upd v 0 x)) :
    Cut (chosenRank y) := by
  classical
  choose f hf using fun j => object_section (v j)
  obtain ⟨g, hg⟩ := object_section y
  have times (j : Fin p.bound) : ∃ n, ∀ m ≥ n, ∀ᶠ i in filter setup initial,
      p.free j.val → j.val ≠ 0 → (f j.val i).val.rank < ((result setup initial m).lo i).toOrd.val := by
    by_cases h : p.free j.val ∧ j.val ≠ 0
    · obtain ⟨n, hn⟩ := low_object_ranks _ _ (hf j.val) (hparams _ h.1 h.2)
      exact ⟨n, fun m hm => (hn m hm).mono fun _ h' _ _ => h'⟩
    · exact ⟨0, fun _ _ => Eventually.of_forall fun _ hj h0 => (h ⟨hj, h0⟩).elim⟩
  choose n hn using times
  let m := Finset.univ.sup n
  have hp : ∀ᶠ i in filter setup initial,
      ∀ j, p.free j → j ≠ 0 → (f j i).val.rank < ((result setup initial m).lo i).toOrd.val := by
    have hall := eventually_all.mpr (fun j : Fin p.bound => hn j m (Finset.le_sup (Finset.mem_univ j)))
    exact hall.mono fun _ h j hj => h ⟨j, free_lt_bound p j hj⟩ hj
  have hy' := (representation_eventually p v y f g hf hg).mp hy
  have hb := boundaries_preserve setup initial m
  let lower := (result setup initial m).lo
  let q := boundaryRank lower (sections_include_boundaries setup initial m).1
  have qlow : Cut q := ⟨_, rfl, lower_boundary_low setup initial m⟩
  apply cut_downward (y := q) _ qlow
  apply (rankLe_eventually (chosen_rank_rep hg)
    (show q.val.val = ((Sum.inr ∘ lower : Coordinate → Ground) : ChosenGround) from rfl)).mpr
  filter_upwards [hp, hy', hb] with i hpar hrep hb'
  have hl := candidate_reflects hb'.1
  have hr := rank_representative_lt hl height_reflects (lower i).toOrd.property.le p
    (fun j => f j i) (g i) hpar hrep
  change Ordinal.ToType.mk ⟨(g i).val.rank, (g i).property.2⟩ ≤ lower i
  have h := Ordinal.ToType.mk.monotone (show (⟨(g i).val.rank, (g i).property.2⟩ : Set.Iio height) ≤
    (lower i).toOrd from hr.le)
  simpa only [Ordinal.ToType.toOrd, OrderIso.apply_symm_apply] using h

end DESTUVPairing.TaggedHierarchy
