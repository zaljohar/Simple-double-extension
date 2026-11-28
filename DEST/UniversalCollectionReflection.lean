import DEST.UniversalCollectionRankSpecification
import DEST.RankCut
import DEST.SemanticAudit
import Mathlib.Logic.Small.Basic

/-! Finite reflection for any fixed class relation on ambient ZFSet.
In particular the shifted first-membership relation can be fixed before
selecting rank stages. This module constructs the reflecting rank stages
by collecting witnesses for a finite list of quantified subformulas.
It does not assert a truth predicate definable in the language of ZF. -/
set_option autoImplicit false
set_option maxHeartbeats 0
namespace DESTUC
namespace RankConstruction
namespace Reflection
open DESTReference DESTStrength
abbrev A := ZFSet.{0}
abbrev O := Ordinal.{0}

def counters : {n : ℕ} → Formula n → List Unary
  | _, .bot => []
  | _, .eq _ _ => []
  | _, .mem1 _ _ => []
  | _, .mem2 _ _ => []
  | _, .imp p q => counters p ++ counters q
  | _, .all p => ⟨_,p⟩ :: counters p

/-- Include both the representative formula and its existential closure.
Only the original finite query list is used to generate these tests. -/
def representativeQueries (qs : List Unary) : List Unary :=
  qs.flatMap (fun q => counters (extensionF q.2) ++ counters (ex (extensionF q.2)))

variable (m : A → A → Prop) (Q : List Unary)

noncomputable def nextBound (o : O) : O :=
  let C := ZFSet.vonNeumann o
  letI : Small.{0} ↥(C : Set A) := ZFSet.small_coe C
  let f := fun t : (Σ q : {q : Unary // q ∈ Q}, Fin q.val.1 → ↥(C : Set A)) =>
    DEST.pick (fun a => ¬ t.1.val.2.eval m m (push a (fun j => (t.2 j).val)))
  Order.succ (max o (ZFSet.rank (ZFSet.range f)))

theorem lt_next (o : O) : o < nextBound m Q o := by
  unfold nextBound
  exact lt_of_le_of_lt (le_max_left _ _) (Order.lt_succ _)

theorem witness_next (o : O) (q : Unary) (hq : q ∈ Q) (p : Fin q.1 → A)
    (hp : ∀ j, p j ∈ ZFSet.vonNeumann o)
    (hex : ∃ a, ¬ q.2.eval m m (push a p)) :
    ∃ a, a ∈ ZFSet.vonNeumann (nextBound m Q o) ∧ ¬ q.2.eval m m (push a p) := by
  let C := ZFSet.vonNeumann o
  letI : Small.{0} ↥(C : Set A) := ZFSet.small_coe C
  let f := fun t : (Σ q : {q : Unary // q ∈ Q}, Fin q.val.1 → ↥(C : Set A)) =>
    DEST.pick (fun a => ¬ t.1.val.2.eval m m (push a (fun j => (t.2 j).val)))
  let a := DEST.pick (fun a => ¬ q.2.eval m m (push a p))
  have ha : a ∈ ZFSet.range f := by
    apply ZFSet.mem_range.mpr
    exact ⟨⟨⟨q,hq⟩,fun j => ⟨p j,hp j⟩⟩,rfl⟩
  refine ⟨a,ZFSet.mem_vonNeumann.mpr ?_,DEST.pick_spec hex⟩
  change ZFSet.rank a < Order.succ (max o (ZFSet.rank (ZFSet.range f)))
  exact (lt_of_lt_of_le (ZFSet.rank_lt_of_mem ha) (le_max_right _ _)).trans (Order.lt_succ _)

noncomputable def bound (start : O) : ℕ → O
  | 0 => Order.succ start
  | n+1 => nextBound m Q (bound start n)

theorem bound_strict (start : O) (n : ℕ) : bound m Q start n < bound m Q start (n+1) :=
  lt_next m Q _

theorem bound_mono (start : O) : Monotone (bound m Q start) := by
  apply monotone_nat_of_le_succ
  intro n
  exact (bound_strict m Q start n).le

noncomputable def closure (start : O) : A :=
  ZFSet.iUnion (fun n : ℕ => ZFSet.vonNeumann (bound m Q start n))

noncomputable def reflectingRank (start : O) : O := (closure m Q start).rank

theorem mem_closure (start : O) (x : A) : x ∈ closure m Q start ↔
    ∃ n, x.rank < bound m Q start n := by
  simp only [closure,ZFSet.mem_iUnion,ZFSet.mem_vonNeumann]

/-- The union constructed by witness collection really is a rank stage,
not just a transitive hull or an arbitrary witness-closed subset. -/
theorem closure_rank (start : O) (x : A) : x ∈ closure m Q start ↔
    x.rank < reflectingRank m Q start := by
  constructor
  · exact ZFSet.rank_lt_of_mem
  · intro hx
    by_contra hn
    have hle : (closure m Q start).rank ≤ x.rank := ZFSet.rank_le_iff.mpr (by
      intro y hy
      obtain ⟨n,hyn⟩ := (mem_closure m Q start y).mp hy
      have hb : bound m Q start n ≤ x.rank := by
        by_contra hbad
        exact hn ((mem_closure m Q start x).mpr ⟨n,lt_of_not_ge hbad⟩)
      exact hyn.trans_le hb)
    exact (not_lt_of_ge hle) hx

theorem bound_le_rank (start : O) (n : ℕ) : bound m Q start n ≤ reflectingRank m Q start := by
  have h : ZFSet.vonNeumann (bound m Q start n) ⊆ closure m Q start := by
    intro x hx
    exact (mem_closure m Q start x).mpr ⟨n,ZFSet.mem_vonNeumann.mp hx⟩
  have hh := ZFSet.rank_mono h
  rw [ZFSet.rank_vonNeumann] at hh
  exact hh

theorem reflectingRank_gt (start : O) : start < reflectingRank m Q start :=
  lt_of_lt_of_le (Order.lt_succ _) (bound_le_rank m Q start 0)

theorem reflectingRank_limit (start d : O) (hd : d < reflectingRank m Q start) :
    ∃ e : O, d < e ∧ e < reflectingRank m Q start := by
  obtain ⟨x,hx,hxd⟩ := ZFSet.lt_rank_iff.mp hd
  obtain ⟨n,hn⟩ := (mem_closure m Q start x).mp hx
  exact ⟨bound m Q start n,lt_of_le_of_lt hxd hn,
    lt_of_lt_of_le (bound_strict m Q start n) (bound_le_rank m Q start (n+1))⟩

theorem tuple_bound (start : O) {n : ℕ} (p : Fin n → A)
    (hp : ∀ j, p j ∈ closure m Q start) :
    ∃ k : ℕ, ∀ j, (p j).rank < bound m Q start k := by
  induction n with
  | zero => exact ⟨0,fun j => Fin.elim0 j⟩
  | succ n ih =>
    obtain ⟨k,hk⟩ := (mem_closure m Q start (p 0)).mp (hp 0)
    obtain ⟨l,hl⟩ := ih (fun j => p j.succ) (fun j => hp j.succ)
    refine ⟨max k l,fun j => ?_⟩
    refine Fin.cases ?_ (fun i => ?_) j
    · exact hk.trans_le (bound_mono m Q start (le_max_left k l))
    · exact (hl i).trans_le (bound_mono m Q start (le_max_right k l))

theorem closure_witness (start : O) (q : Unary) (hq : q ∈ Q) (p : Fin q.1 → A)
    (hp : ∀ j, p j ∈ closure m Q start) (hex : ∃ a, ¬ q.2.eval m m (push a p)) :
    ∃ a, a ∈ closure m Q start ∧ ¬ q.2.eval m m (push a p) := by
  obtain ⟨k,hk⟩ := tuple_bound m Q start p hp
  obtain ⟨a,ha,hbad⟩ := witness_next m Q (bound m Q start k) q hq p
    (fun j => ZFSet.mem_vonNeumann.mpr (hk j)) hex
  exact ⟨a,(mem_closure m Q start a).mpr ⟨k+1,ZFSet.mem_vonNeumann.mp ha⟩,hbad⟩

/-- The finite witness criterion, stated on arbitrary subtypes so it can
also be reused for the countable elementary hull in the next construction. -/
def WitnessClosed (S : Set A) : Prop :=
  ∀ q ∈ Q, ∀ p : Fin q.1 → A, (∀ j, p j ∈ S) →
    (∃ a, ¬ q.2.eval m m (push a p)) → ∃ a ∈ S, ¬ q.2.eval m m (push a p)

def restricted (S : Set A) (a b : ↥S) : Prop := m a.val b.val

/-- Tarski–Vaught induction for the exact finite reference syntax. -/
theorem reflect {S : Set A} (hS : WitnessClosed m Q S) {n : ℕ} (p : Formula n)
    (hp : ∀ q ∈ counters p, q ∈ Q) (v : Fin n → ↥S) :
    p.eval (restricted m S) (restricted m S) v ↔ p.eval m m (fun j => (v j).val) := by
  classical
  induction p with
  | bot => rfl
  | eq i j => simp only [Formula.eval,Subtype.ext_iff]
  | mem1 i j => rfl
  | mem2 i j => rfl
  | imp p q ihp ihq =>
    change (p.eval _ _ v → q.eval _ _ v) ↔ (p.eval m m _ → q.eval m m _)
    rw [ihp (fun r hr => hp r (List.mem_append.mpr (Or.inl hr))) v,
      ihq (fun r hr => hp r (List.mem_append.mpr (Or.inr hr))) v]
  | all p ih =>
    have hsub : ∀ r ∈ counters p, r ∈ Q :=
      fun r hr => hp r (List.mem_cons.mpr (Or.inr hr))
    have henv (a : ↥S) : (fun j => (push a v j).val) = push a.val (fun j => (v j).val) := by
      funext j
      refine Fin.cases ?_ (fun k => ?_) j <;> simp
    constructor
    · intro h a
      by_contra hn
      obtain ⟨b,hb,hbad⟩ := hS ⟨_,p⟩ (hp _ (List.mem_cons.mpr (Or.inl rfl)))
        (fun j => (v j).val) (fun j => (v j).property) ⟨a,hn⟩
      let b' : ↥S := ⟨b,hb⟩
      have hh := (ih hsub (push b' v)).mp (h b')
      rw [henv] at hh
      exact hbad hh
    · intro h a
      apply (ih hsub (push a v)).mpr
      rw [henv]
      exact h a.val

abbrev RankDomain (o : O) := ↥(ZFSet.vonNeumann o : Set A)

theorem reflecting_rank_closed (start : O) :
    WitnessClosed m Q (ZFSet.vonNeumann (reflectingRank m Q start) : Set A) := by
  intro q hq p hp hex
  obtain ⟨a,ha,hbad⟩ := closure_witness m Q start q hq p
    (fun j => (closure_rank m Q start _).mpr (ZFSet.mem_vonNeumann.mp (hp j))) hex
  exact ⟨a,ZFSet.mem_vonNeumann.mpr ((closure_rank m Q start _).mp ha),hbad⟩

theorem rank_reflect (start : O) {n : ℕ} (p : Formula n)
    (hp : ∀ q ∈ counters p, q ∈ Q)
    (v : Fin n → RankDomain (reflectingRank m Q start)) :
    p.eval (restricted m _) (restricted m _) v ↔ p.eval m m (fun j => (v j).val) :=
  reflect m Q (reflecting_rank_closed m Q start) p hp v

/-- Concrete supply of arbitrarily high limit reflecting rank stages. -/
theorem arbitrarily_high (start : O) : ∃ o : O, start < o ∧
    (∀ d < o, ∃ e, d < e ∧ e < o) ∧ WitnessClosed m Q (ZFSet.vonNeumann o : Set A) :=
  ⟨reflectingRank m Q start,reflectingRank_gt m Q start,
    reflectingRank_limit m Q start,reflecting_rank_closed m Q start⟩

/-- A well-ordered family of reflecting stages of any small index type.
At a successor or a limit index we take a rank bound for all earlier stages,
then run the finite reflection construction above that bound. -/
noncomputable def reflectingSequence {I : Type} [LinearOrder I]
    (wf : WellFounded ((· < ·) : I → I → Prop)) (start : O) : I → O :=
  wf.fix (fun i f => reflectingRank m Q (max start
    (ZFSet.rank (ZFSet.range (fun j : {j : I // j < i} =>
      ZFSet.vonNeumann (f j.val j.property))))))

theorem reflectingSequence_eq {I : Type} [LinearOrder I]
    (wf : WellFounded ((· < ·) : I → I → Prop)) (start : O) (i : I) :
    reflectingSequence m Q wf start i = reflectingRank m Q (max start
      (ZFSet.rank (ZFSet.range (fun j : {j : I // j < i} =>
        ZFSet.vonNeumann (reflectingSequence m Q wf start j.val))))) := by
  unfold reflectingSequence
  rw [WellFounded.fix_eq]

theorem reflectingSequence_strict {I : Type} [LinearOrder I]
    (wf : WellFounded ((· < ·) : I → I → Prop)) (start : O) :
    StrictMono (reflectingSequence m Q wf start) := by
  intro i j hij
  let f := fun k : {k : I // k < j} => ZFSet.vonNeumann (reflectingSequence m Q wf start k.val)
  have hi : ZFSet.vonNeumann (reflectingSequence m Q wf start i) ∈ ZFSet.range f :=
    ZFSet.mem_range.mpr ⟨⟨i,hij⟩,rfl⟩
  have hlt := ZFSet.rank_lt_of_mem hi
  rw [ZFSet.rank_vonNeumann] at hlt
  rw [reflectingSequence_eq m Q wf start j]
  exact hlt.trans (lt_of_le_of_lt (le_max_right _ _) (reflectingRank_gt m Q _))

theorem reflectingSequence_closed {I : Type} [LinearOrder I]
    (wf : WellFounded ((· < ·) : I → I → Prop)) (start : O) (i : I) :
    WitnessClosed m Q (ZFSet.vonNeumann (reflectingSequence m Q wf start i) : Set A) := by
  rw [reflectingSequence_eq m Q wf start i]
  exact reflecting_rank_closed m Q _

noncomputable def reflectingCap {I : Type} [LinearOrder I]
    (wf : WellFounded ((· < ·) : I → I → Prop)) (start : O) : O :=
  reflectingRank m Q (max start (ZFSet.rank (ZFSet.range
    (fun i : I => ZFSet.vonNeumann (reflectingSequence m Q wf start i)))))

theorem reflectingSequence_lt_cap {I : Type} [LinearOrder I]
    (wf : WellFounded ((· < ·) : I → I → Prop)) (start : O) (i : I) :
    reflectingSequence m Q wf start i < reflectingCap m Q wf start := by
  have h := ZFSet.rank_lt_of_mem (ZFSet.mem_range_self
    (f := fun j : I => ZFSet.vonNeumann (reflectingSequence m Q wf start j)) i)
  rw [ZFSet.rank_vonNeumann] at h
  exact h.trans (lt_of_le_of_lt (le_max_right _ _) (reflectingRank_gt m Q _))

/-- The exact representative-reflection consequence needed for RankFrame.
Both rank stages use restrictions of ONE fixed relation m. The formulas
asserting representation and existence of a representative are both in
the finite reflection list, so the result does not presume elementarity
of arbitrary initial rank stages. -/
theorem representative_in_smaller_rank (qs : List Unary) (lo hi : O)
    (hlohi : lo ≤ hi)
    (hlo : WitnessClosed m (representativeQueries qs) (ZFSet.vonNeumann lo : Set A))
    (hhi : WitnessClosed m (representativeQueries qs) (ZFSet.vonNeumann hi : Set A))
    (hext : Function.Injective (Trace (restricted m (ZFSet.vonNeumann hi : Set A))))
    (q : Unary) (hq : q ∈ qs) (v : Fin q.1 → RankDomain hi)
    (hv : ∀ j, (v j).val.rank < lo) (a : RankDomain hi)
    (ha : Trace (restricted m _) a = Extension (restricted m _) q v) : a.val.rank < lo := by
  let rlo := restricted m (ZFSet.vonNeumann lo : Set A)
  let rhi := restricted m (ZFSet.vonNeumann hi : Set A)
  let w : Fin q.1 → RankDomain lo := fun j => ⟨(v j).val,ZFSet.mem_vonNeumann.mpr (hv j)⟩
  have hrepQ : ∀ t ∈ counters (extensionF q.2), t ∈ representativeQueries qs := by
    intro t ht
    exact List.mem_flatMap.mpr ⟨q,hq,List.mem_append.mpr (Or.inl ht)⟩
  have hexQ : ∀ t ∈ counters (ex (extensionF q.2)), t ∈ representativeQueries qs := by
    intro t ht
    exact List.mem_flatMap.mpr ⟨q,hq,List.mem_append.mpr (Or.inr ht)⟩
  have hrep : (extensionF q.2).eval rhi rhi (push a v) := by
    apply (DESTSemantic.extension_correct rhi rhi q.2 a v).mpr
    intro x
    change x ∈ Trace rhi a ↔ x ∈ Extension rhi q v
    rw [ha]
  have hExist : (ex (extensionF q.2)).eval m m (fun j => (v j).val) :=
    (reflect m _ hhi _ hexQ v).mp ((eval_ex rhi rhi v _).mpr ⟨a,hrep⟩)
  have hsmall : (ex (extensionF q.2)).eval rlo rlo w :=
    (reflect m _ hlo _ hexQ w).mpr hExist
  obtain ⟨b,hb⟩ := (eval_ex rlo rlo w _).mp hsmall
  let b' : RankDomain hi := ⟨b.val,ZFSet.mem_vonNeumann.mpr
    ((ZFSet.mem_vonNeumann.mp b.property).trans_le hlohi)⟩
  have henv : (fun j => (push b w j).val) = (fun j => (push b' v j).val) := by
    funext j
    refine Fin.cases ?_ (fun k => ?_) j <;> simp [w,b']
  have hamb := (reflect m _ hlo _ hrepQ (push b w)).mp hb
  rw [henv] at hamb
  have hb' : (extensionF q.2).eval rhi rhi (push b' v) :=
    (reflect m _ hhi _ hrepQ (push b' v)).mpr hamb
  have hbtrace : Trace rhi b' = Extension rhi q v := by
    ext x
    exact (DESTSemantic.extension_correct rhi rhi q.2 b' v).mp hb' x
  have he : a = b' := hext (ha.trans hbtrace.symm)
  rw [he]
  exact ZFSet.mem_vonNeumann.mp b.property

end Reflection
end RankConstruction
end DESTUC
