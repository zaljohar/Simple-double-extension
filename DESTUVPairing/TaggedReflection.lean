import DESTUVPairing.TaggedHierarchy
import Mathlib.SetTheory.Ordinal.Enum

set_option autoImplicit false
set_option maxHeartbeats 0

namespace DESTUVPairing.TaggedHierarchy

open Order
open scoped Ordinal

abbrev Full := {x : ZFSet.{0} // Good x}

def embed {b : Ordinal.{0}} (x : Stage b) : Full :=
  ⟨x.val, x.property.1⟩

def fullMem (x y : Full) : Prop := membership x.val y.val

def fullAtom : Full := ⟨atom, good_atom⟩

instance : Nonempty Full := ⟨fullAtom⟩

def realize (p : Formula) (v : Nat → Full) : Prop := p.eval fullMem fullMem v

def represents (p : Formula) (v : Nat → Full) (a : Full) : Prop :=
  ∀ x, fullMem x a ↔ realize p (upd v 0 x)

inductive Request
  | witness (p : Formula) (j : Nat)
  | counterexample (p : Formula) (j : Nat)
  | representative (p : Formula)
  | disagreement (p : Formula)
  deriving Countable

abbrev Request.arity : Request → Nat
  | .witness p _ | .counterexample p _ | .representative p => p.bound
  | .disagreement p => p.bound + 1

def extend {n : Nat} (v : Fin n → Full) : Nat → Full :=
  fun i => if h : i < n then v ⟨i, h⟩ else fullAtom

def Request.holds : (q : Request) → (Fin q.arity → Full) → Full → Prop
  | .witness p j, v, x => realize p (upd (extend v) j x)
  | .counterexample p j, v, x => ¬ realize p (upd (extend v) j x)
  | .representative p, v, x => represents p (extend v) x
  | .disagreement p, v, x =>
    ¬ (fullMem x (v (Fin.last p.bound)) ↔ realize p (upd (extend v) 0 x))

def IsClosed (b : Ordinal.{0}) : Prop :=
  ∀ (q : Request) (v : Fin q.arity → Stage b),
    (∃ x, q.holds (embed ∘ v) x) → ∃ x : Stage b, q.holds (embed ∘ v) (embed x)

noncomputable def chosen (q : Request) (v : Fin q.arity → Full) : Full :=
  Classical.epsilon (q.holds v)

noncomputable def cap (b : Ordinal.{0}) : Ordinal.{0} :=
  ⨆ t : (q : Request) × (Fin q.arity → Stage b),
    (chosen t.1 (embed ∘ t.2)).val.rank + 1

theorem witness_rank_lt_cap {b : Ordinal.{0}} (q : Request) (v : Fin q.arity → Stage b) :
    (chosen q (embed ∘ v)).val.rank < cap b :=
  lt_of_lt_of_le (lt_add_one _) (Ordinal.le_iSup _ (⟨q, v⟩ : (q : Request) × (Fin q.arity → Stage b)))

noncomputable def stageSeq (a : Ordinal.{0}) : Nat → Ordinal.{0}
  | 0 => a + 1
  | n + 1 => max (stageSeq a n + 1) (cap (stageSeq a n))

theorem stageSeq_strict (a : Ordinal.{0}) : StrictMono (stageSeq a) :=
  strictMono_nat_of_lt_succ fun _ => (lt_add_one _).trans_le (le_max_left _ _)

noncomputable def closingStage (a : Ordinal.{0}) : Ordinal.{0} := ⨆ n, stageSeq a n

theorem stageSeq_lt (a : Ordinal.{0}) (n : Nat) : stageSeq a n < closingStage a :=
  (stageSeq_strict a (Nat.lt_succ_self n)).trans_le (Ordinal.le_iSup (stageSeq a) (n + 1))

theorem lt_closingStage (a : Ordinal.{0}) : a < closingStage a :=
  (lt_add_one a).trans (stageSeq_lt a 0)

theorem closingStage_limit (a : Ordinal.{0}) : IsSuccPrelimit (closingStage a) := by
  apply Order.isSuccPrelimit_iff_succ_lt.mpr
  intro x hx
  obtain ⟨n, hn⟩ := Ordinal.lt_iSup_iff.mp hx
  exact (Order.succ_le_of_lt hn).trans_lt (stageSeq_lt a n)

theorem closingStage_closed (a : Ordinal.{0}) : IsClosed (closingStage a) := by
  classical
  intro q v h
  have hb (j : Fin q.arity) :
      ∃ n, (v j).val.rank < stageSeq a n := Ordinal.lt_iSup_iff.mp (v j).property.2
  choose f hf using hb
  let n := Finset.univ.sup f
  let w (j : Fin q.arity) : Stage (stageSeq a n) :=
    ⟨(v j).val, (v j).property.1, (hf j).trans_le ((stageSeq_strict a).monotone
      (Finset.le_sup (f := f) (Finset.mem_univ j)))⟩
  have hEq : embed ∘ w = embed ∘ v := rfl
  let x := chosen q (embed ∘ w)
  have hx : q.holds (embed ∘ v) x := by
    rw [← hEq] at h ⊢
    exact Classical.epsilon_spec h
  have hr : x.val.rank < closingStage a :=
    (witness_rank_lt_cap q w).trans_le ((le_max_right _ _).trans
      (Ordinal.le_iSup (stageSeq a) (n + 1)))
  exact ⟨⟨x.val, x.property, hr⟩, hx⟩

private theorem eval_extend (p : Formula) {n : Nat} (hn : p.bound ≤ n)
    (v : Nat → Full) (j : Nat) (x : Full) :
    realize p (upd (extend (fun k : Fin n => v k)) j x) ↔ realize p (upd v j x) := by
  apply eval_bounded
  intro i hi
  by_cases e : i = j <;> simp [upd, e, extend, hi.trans_le hn]

theorem reflects {b : Ordinal.{0}} (hb : IsClosed b) (p : Formula) (v : Nat → Stage b) :
    p.eval mem mem v ↔ realize p (embed ∘ v) := by
  induction p generalizing v with
  | eq i j =>
    exact ⟨fun h => congrArg embed h, fun h => Subtype.ext (congrArg (fun z : Full => z.val) h)⟩
  | mem | mem2 | bot => rfl
  | neg p ih => exact not_congr (ih v)
  | and p q hp hq => exact and_congr (hp v) (hq v)
  | or p q hp hq => exact or_congr (hp v) (hq v)
  | imp p q hp hq => exact imp_congr (hp v) (hq v)
  | iff p q hp hq =>
    change (_ ↔ _) ↔ (realize p (embed ∘ v) ↔ realize q (embed ∘ v))
    rw [hp v, hq v]
  | all j p ih =>
    have hUpd (x : Stage b) : embed ∘ upd v j x = upd (embed ∘ v) j (embed x) := by
      funext i
      by_cases e : i = j <;> simp [upd, e]
    change (∀ x, p.eval mem mem (upd v j x)) ↔ ∀ x, realize p (upd (embed ∘ v) j x)
    simp_rw [ih, hUpd]
    refine ⟨?_, fun h x => h (embed x)⟩
    intro h x
    by_contra hx
    have hs := hb (.counterexample p j) (fun i => v i.val)
    obtain ⟨y, hy⟩ := hs ⟨x, fun h' => hx ((eval_extend p le_rfl _ j x).mp h')⟩
    exact hy ((eval_extend p le_rfl _ j (embed y)).mpr (h y))
  | ex j p ih =>
    have hUpd (x : Stage b) : embed ∘ upd v j x = upd (embed ∘ v) j (embed x) := by
      funext i
      by_cases e : i = j <;> simp [upd, e]
    change (∃ x, p.eval mem mem (upd v j x)) ↔ ∃ x, realize p (upd (embed ∘ v) j x)
    simp_rw [ih, hUpd]
    refine ⟨fun ⟨x, hx⟩ => ⟨embed x, hx⟩, ?_⟩
    rintro ⟨x, hx⟩
    have hs := hb (.witness p j) (fun i => v i.val)
    obtain ⟨y, hy⟩ := hs ⟨x, (eval_extend p le_rfl _ j x).mpr hx⟩
    exact ⟨y, (eval_extend p le_rfl _ j (embed y)).mp hy⟩

theorem stage_rep_iff {b : Ordinal.{0}} (hb : IsClosed b)
    (p : Formula) (v : Nat → Stage b) (a : Stage b) :
    (∀ x, mem x a ↔ p.eval mem mem (upd v 0 x)) ↔
      represents p (embed ∘ v) (embed a) := by
  have hUpd (x : Stage b) : embed ∘ upd v 0 x = upd (embed ∘ v) 0 (embed x) := by
    funext i
    by_cases e : i = 0 <;> simp [upd, e]
  simp only [reflects hb, hUpd]
  constructor
  · intro h x
    by_contra hx
    let w (i : Fin (p.bound + 1)) : Stage b :=
      if i.val = p.bound then a else v i.val
    have hw : w (Fin.last p.bound) = a := by simp [w]
    have hv (i : Nat) (hi : i < p.bound) :
        extend (embed ∘ w) i = (embed ∘ v) i := by
      simp [extend, w, hi.ne, Nat.lt_succ_of_lt hi]
    have ev (y : Full) :
        realize p (upd (extend (embed ∘ w)) 0 y) ↔
          realize p (upd (embed ∘ v) 0 y) := by
      apply eval_bounded
      intro i hi
      by_cases e : i = 0 <;> simp [upd, e, hv i hi]
    have ht (y : Full) : Request.holds (.disagreement p) (embed ∘ w) y ↔
        ¬ (fullMem y (embed a) ↔ realize p (upd (embed ∘ v) 0 y)) := by
      change ¬ (fullMem y (embed (w (Fin.last p.bound))) ↔ _) ↔ _
      rw [hw, ev y]
    obtain ⟨y, hy⟩ := hb (.disagreement p) w ⟨x, (ht x).mpr hx⟩
    exact (ht (embed y)).mp hy (h y)
  · intro h x
    exact h (embed x)

theorem reflect_representative {b : Ordinal.{0}} (hb : IsClosed b)
    (p : Formula) (v : Nat → Stage b) (h : ∃ a, represents p (embed ∘ v) a) :
    ∃ a : Stage b, represents p (embed ∘ v) (embed a) := by
  let w (i : Fin p.bound) : Stage b := v i.val
  have ht (a : Full) : Request.holds (.representative p) (embed ∘ w) a ↔
      represents p (embed ∘ v) a := by
    exact forall_congr' fun x => iff_congr Iff.rfl (eval_extend p le_rfl (embed ∘ v) 0 x)
  obtain ⟨a, ha⟩ := h
  obtain ⟨x, hx⟩ := hb (.representative p) w ⟨a, (ht a).mpr ha⟩
  exact ⟨x, (ht (embed x)).mp hx⟩

def reflectingOrdinals : Set Ordinal.{0} :=
  {b | Ordinal.omega0 < b ∧ IsSuccPrelimit b ∧ IsClosed b}

theorem reflectingOrdinals_unbounded : ¬ BddAbove reflectingOrdinals := by
  rintro ⟨a, ha⟩
  let b := closingStage (max a Ordinal.omega0)
  have hb : b ∈ reflectingOrdinals :=
    ⟨(le_max_right _ _).trans_lt (lt_closingStage _), closingStage_limit _, closingStage_closed _⟩
  exact ((le_max_left _ _).trans_lt (lt_closingStage _)).not_ge (ha hb)

/-- A representative in an upper reflecting stage belongs to any lower
    reflecting stage containing the relevant parameters. -/
theorem rank_representative_lt {a b : Ordinal.{0}}
    (ha : a ∈ reflectingOrdinals) (hb : b ∈ reflectingOrdinals) (hab : a ≤ b)
    (p : Formula) (v : Nat → Stage b) (y : Stage b)
    (hparams : ∀ j, p.free j → j ≠ 0 → (v j).val.rank < a)
    (hy : ∀ x, mem x y ↔ p.eval mem mem (upd v 0 x)) :
    y.val.rank < a := by
  classical
  let v' (j : Nat) : Stage a :=
    if hr : (v j).val.rank < a then ⟨(v j).val, (v j).property.1, hr⟩
    else universal a (Ordinal.omega0_pos.trans ha.1)
  have hAgree (x : Full) :
      realize p (upd (embed ∘ v) 0 x) ↔ realize p (upd (embed ∘ v') 0 x) := by
    apply eval_free
    intro j hj
    by_cases he : j = 0
    · simp [upd, he]
    · simp [upd, he, v', hparams j hj he, embed]
  have hY := (stage_rep_iff hb.2.2 p v y).mp hy
  obtain ⟨z, hz⟩ := reflect_representative ha.2.2 p v'
    ⟨embed y, fun x => (hY x).trans (hAgree x)⟩
  let z' : Stage b := ⟨z.val, z.property.1, z.property.2.trans_le hab⟩
  have hZ : represents p (embed ∘ v) (embed z') :=
    fun x => (hz x).trans (hAgree x).symm
  have he : y = z' :=
    extensionality y z' fun x => (hY (embed x)).trans (hZ (embed x)).symm
  exact he ▸ z.property.2

end DESTUVPairing.TaggedHierarchy
