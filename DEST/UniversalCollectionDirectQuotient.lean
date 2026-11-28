import DEST.UniversalCollectionDirectClosure
import DEST.UniversalCollectionRank
import DEST.UniversalCollectionCompactness
import Mathlib.Order.Filter.Basic

/-! Quotient of the selected countable workspace codes. The quotient has
small carriers (quotients of Nat) even though the base rank data live in a
larger universe. Reservoirs are traces of selected extension-valued maps,
not arbitrary external subsets of the quotient. -/
set_option autoImplicit false
set_option maxHeartbeats 0
universe u v w z
open Filter
namespace Ultrafilter
abbrev Large {I : Type u} (W : Ultrafilter I) (p : I → Prop) := ∀ᶠ i in (W : Filter I), p i
end Ultrafilter

namespace DESTUC.RankConstruction.Direct
open DESTReference DESTStrength Filter Base

namespace CodeQuot
variable {I : Type u} (W : Ultrafilter I)

def codeSetoid {A : Type v} (e : ℕ → I → A) : Setoid ℕ where
  r := fun n k => W.Large (fun i => e n i = e k i)
  iseqv := ⟨fun _ => Eventually.of_forall (fun _ => rfl),
    fun h => h.mono (fun _ he => he.symm),
    fun h h' => (h.and h').mono (fun _ hh => hh.1.trans hh.2)⟩

abbrev Q {A : Type v} (e : ℕ → I → A) := Quotient (codeSetoid W e)
def cls {A : Type v} (e : ℕ → I → A) (n : ℕ) : Q W e := Quotient.mk _ n

theorem cls_eq {A : Type v} (e : ℕ → I → A) (n k : ℕ) :
    cls W e n = cls W e k ↔ W.Large (fun i => e n i = e k i) :=
  ⟨@Quotient.exact _ (codeSetoid W e) n k, @Quotient.sound _ (codeSetoid W e) n k⟩

theorem cls_surj {A : Type v} (e : ℕ → I → A) : Function.Surjective (cls W e) := by
  intro x
  refine Quotient.inductionOn x ?_
  intro n
  exact ⟨n,rfl⟩

noncomputable def repr {A : Type v} (e : ℕ → I → A) (x : Q W e) : ℕ :=
  Classical.choose (cls_surj W e x)

theorem cls_repr {A : Type v} (e : ℕ → I → A) (x : Q W e) : cls W e (repr W e x) = x :=
  Classical.choose_spec (cls_surj W e x)

theorem repr_eq {A : Type v} (e : ℕ → I → A) (n : ℕ) :
    W.Large (fun i => e (repr W e (cls W e n)) i = e n i) :=
  (cls_eq W e _ _).mp (cls_repr W e _)

def rel {A : Type v} {B : Type w} (e : ℕ → I → A) (d : ℕ → I → B)
    (p : A → B → Prop) (a : Q W e) (b : Q W d) : Prop :=
  W.Large (fun i => p (e (repr W e a) i) (d (repr W d b) i))

theorem rel_cls {A : Type v} {B : Type w} (e : ℕ → I → A) (d : ℕ → I → B)
    (p : A → B → Prop) (n k : ℕ) :
    rel W e d p (cls W e n) (cls W d k) ↔ W.Large (fun i => p (e n i) (d k i)) := by
  unfold rel
  constructor <;> intro h
  · filter_upwards [h,repr_eq W e n,repr_eq W d k] with i hi h₁ h₂
    simpa only [h₁,h₂] using hi
  · filter_upwards [h,repr_eq W e n,repr_eq W d k] with i hi h₁ h₂
    simpa only [h₁,h₂] using hi

theorem all_fin {n : ℕ} (p : Fin n → I → Prop) (hp : ∀ j, W.Large (p j)) :
    W.Large (fun i => ∀ j, p j i) := by
  induction n with
  | zero => exact Eventually.of_forall (fun _ j => Fin.elim0 j)
  | succ n ih =>
    have htail := ih (fun j => p j.succ) (fun j => hp j.succ)
    filter_upwards [hp 0,htail] with i h₀ ht
    exact Fin.cases h₀ ht

theorem false_not_large : ¬ W.Large (fun _ => False) :=
  fun h => (Ultrafilter.neBot W).ne (Filter.eventually_false_iff_eq_bot.mp h)

noncomputable def order {A : Type v} [LinearOrder A] (e : ℕ → I → A) : LinearOrder (Q W e) := by
  classical
  let r := rel W e e (· < ·)
  letI : IsStrictTotalOrder (Q W e) r := {
    irrefl := by
      intro a ha
      obtain ⟨n,rfl⟩ := cls_surj W e a
      have h := (rel_cls W e e (· < ·) n n).mp ha
      exact false_not_large W (h.mono (fun _ hi => lt_irrefl _ hi))
    trans := by
      intro a b c hab hbc
      obtain ⟨n,rfl⟩ := cls_surj W e a
      obtain ⟨k,rfl⟩ := cls_surj W e b
      obtain ⟨l,rfl⟩ := cls_surj W e c
      apply (rel_cls W e e (· < ·) n l).mpr
      filter_upwards [(rel_cls W e e (· < ·) n k).mp hab,
        (rel_cls W e e (· < ·) k l).mp hbc] with i h₁ h₂
      exact lt_trans h₁ h₂
    trichotomous := by
      intro a b hab hba
      obtain ⟨n,rfl⟩ := cls_surj W e a
      obtain ⟨k,rfl⟩ := cls_surj W e b
      apply (cls_eq W e n k).mpr
      have h₁ := Ultrafilter.eventually_not.mpr (fun h => hab ((rel_cls W e e (· < ·) n k).mpr h))
      have h₂ := Ultrafilter.eventually_not.mpr (fun h => hba ((rel_cls W e e (· < ·) k n).mpr h))
      filter_upwards [h₁,h₂] with i h₁ h₂
      exact le_antisymm (le_of_not_gt h₂) (le_of_not_gt h₁) }
  exact linearOrderOfSTO r

theorem lt_cls {A : Type v} [LinearOrder A] (e : ℕ → I → A) (n k : ℕ) :
    (letI : LinearOrder (Q W e) := order W e; cls W e n < cls W e k) ↔
      W.Large (fun i => e n i < e k i) := rel_cls W e e (· < ·) n k

theorem le_cls {A : Type v} [LinearOrder A] (e : ℕ → I → A) (n k : ℕ) :
    (letI : LinearOrder (Q W e) := order W e; cls W e n ≤ cls W e k) ↔
      W.Large (fun i => e n i ≤ e k i) := by
  letI : LinearOrder (Q W e) := order W e
  rw [← not_lt,lt_cls]
  rw [← Ultrafilter.eventually_not]
  simp only [not_lt]

end CodeQuot

namespace Codes
noncomputable section

variable {I : Type u} [LinearOrder I] {X : Type v} {R : Type w} [LinearOrder R]
  {qs : List Unary} {B : Base I X R qs} {wf : WellFounded ((· < ·) : I → I → Prop)}
  (C : Codes B wf) (hI : ¬ (Set.univ : Set I).Countable)

noncomputable abbrev W := (C.chain hI).ultra
abbrev xe (n : ℕ) := (C.eval n).x
abbrev re (n : ℕ) := (C.eval n).r
abbrev be (n : ℕ) := (C.eval n).b
noncomputable abbrev QX := CodeQuot.Q (C.W hI) C.xe
noncomputable abbrev QR := CodeQuot.Q (C.W hI) C.re
noncomputable abbrev x (n : ℕ) : C.QX hI := CodeQuot.cls (C.W hI) C.xe n
noncomputable abbrev r (n : ℕ) : C.QR hI := CodeQuot.cls (C.W hI) C.re n
noncomputable abbrev ord : LinearOrder (C.QR hI) := CodeQuot.order (C.W hI) C.re
local instance : LinearOrder (C.QR hI) := C.ord hI

noncomputable def m : C.QX hI → C.QX hI → Prop := CodeQuot.rel (C.W hI) C.xe C.xe B.m
noncomputable def rank (a : C.QX hI) : C.QR hI :=
  C.r hI (C.one .rank rfl (CodeQuot.repr (C.W hI) C.xe a))
noncomputable def reservoirSet (k : ℕ) : Set (C.QX hI) := {a |
  (C.W hI).Large (fun i => C.xe (CodeQuot.repr (C.W hI) C.xe a) i ∈ C.be k i)}

@[simp] theorem m_x (n k : ℕ) : C.m hI (C.x hI n) (C.x hI k) ↔
    (C.W hI).Large (fun i => B.m (C.xe n i) (C.xe k i)) := CodeQuot.rel_cls _ _ _ _ _ _
@[simp] theorem x_eq (n k : ℕ) : C.x hI n = C.x hI k ↔
    (C.W hI).Large (fun i => C.xe n i = C.xe k i) := CodeQuot.cls_eq _ _ _ _
@[simp] theorem r_lt (n k : ℕ) : C.r hI n < C.r hI k ↔
    (C.W hI).Large (fun i => C.re n i < C.re k i) := CodeQuot.lt_cls _ _ _ _
@[simp] theorem r_le (n k : ℕ) : C.r hI n ≤ C.r hI k ↔
    (C.W hI).Large (fun i => C.re n i ≤ C.re k i) := CodeQuot.le_cls _ _ _ _

theorem x_surj : Function.Surjective (C.x hI) := CodeQuot.cls_surj _ _
theorem r_surj : Function.Surjective (C.r hI) := CodeQuot.cls_surj _ _

@[simp] theorem mem_reservoir (n k : ℕ) : C.x hI n ∈ C.reservoirSet hI k ↔
    (C.W hI).Large (fun i => C.xe n i ∈ C.be k i) := by
  change (C.W hI).Large (fun i => C.xe (CodeQuot.repr (C.W hI) C.xe (C.x hI n)) i ∈ C.be k i) ↔ _
  constructor <;> intro h
  · filter_upwards [h,CodeQuot.repr_eq (C.W hI) C.xe n] with i hi he
    simpa only [he] using hi
  · filter_upwards [h,CodeQuot.repr_eq (C.W hI) C.xe n] with i hi he
    simpa only [he] using hi

@[simp] theorem rank_eval (n : ℕ) (i : I) : C.re (C.one .rank rfl n) i = B.rank (C.xe n i) := by
  simp [re,xe,one,C.eval_op,operation]

@[simp] theorem rank_x (n : ℕ) : C.rank hI (C.x hI n) = C.r hI (C.one .rank rfl n) := by
  unfold rank
  apply (CodeQuot.cls_eq _ _ _ _).mpr
  filter_upwards [CodeQuot.repr_eq (C.W hI) C.xe n] with i hi
  simp only [rank_eval,hi]

/-- The only quantifier witness selection needed for the original first
language is the explicit counter operation in the countable workspace. -/
theorem los {n : ℕ} (p : Formula n) (e : Fin n → ℕ) :
    p.eval (C.m hI) (C.m hI) (fun j => C.x hI (e j)) ↔
      (C.W hI).Large (fun i => p.eval B.m B.m (fun j => C.xe (e j) i)) := by
  classical
  induction p with
  | bot => exact ⟨False.elim, CodeQuot.false_not_large (C.W hI)⟩
  | eq i j => exact C.x_eq hI _ _
  | mem1 i j => exact C.m_x hI _ _
  | mem2 i j => exact C.m_x hI _ _
  | imp p q ihp ihq =>
    change (p.eval _ _ _ → q.eval _ _ _) ↔ _
    rw [ihp e,ihq e]
    exact Ultrafilter.eventually_imp.symm
  | all p ih =>
    have trans (a : ℕ) := ih (push a e)
    have env (a : ℕ) : (fun j => C.x hI (push a e j)) = push (C.x hI a) (fun j => C.x hI (e j)) := by
      funext j; refine Fin.cases ?_ (fun k => ?_) j <;> simp
    have env' (a : ℕ) (i : I) : (fun j => C.xe (push a e j) i) = push (C.xe a i) (fun j => C.xe (e j) i) := by
      funext j; refine Fin.cases ?_ (fun k => ?_) j <;> simp
    constructor
    · intro h
      by_contra hn
      have hbad := Ultrafilter.eventually_not.mpr hn
      let a := C.opCode (.counter ⟨_,p⟩) e
      have ha := (trans a).mp (by rw [env]; exact h (C.x hI a))
      have hno : (C.W hI).Large (fun i => ¬ p.eval B.m B.m (fun j => C.xe (push a e j) i)) := by
        filter_upwards [hbad] with i hi
        rw [env']
        have hex : ∃ b, ¬ p.eval B.m B.m (push b (fun j => C.xe (e j) i)) := not_forall.mp hi
        simpa [a,xe,C.eval_op,operation] using B.selectX_spec hex
      exact CodeQuot.false_not_large _ ((ha.and hno).mono (fun _ hh => hh.2 hh.1))
    · intro h a
      obtain ⟨k,rfl⟩ := C.x_surj hI a
      rw [← env]
      apply (trans k).mpr
      filter_upwards [h] with i hi
      rw [env']
      exact hi (C.xe k i)

/-- A pointwise upper bound by a maximum gives the same bound in the
quotient. No maximum-valued function need be added to the family. -/
theorem le_max_of_large (a b c : ℕ)
    (h : (C.W hI).Large (fun i => C.re a i ≤ max (C.re b i) (C.re c i))) :
    C.r hI a ≤ max (C.r hI b) (C.r hI c) := by
  rcases le_total (C.r hI b) (C.r hI c) with hbc | hcb
  · rw [max_eq_right hbc]
    apply (C.r_le hI _ _).mpr
    filter_upwards [h,(C.r_le hI _ _).mp hbc] with i hi hc
    simpa only [max_eq_right hc] using hi
  · rw [max_eq_left hcb]
    apply (C.r_le hI _ _).mpr
    filter_upwards [h,(C.r_le hI _ _).mp hcb] with i hi hc
    simpa only [max_eq_left hc] using hi

/-- Pointwise equality of traces produces equality of their quotient traces. -/
theorem trace_of_large (a k : ℕ)
    (h : (C.W hI).Large (fun i => Trace B.m (C.xe a i) = C.be k i)) :
    Trace (C.m hI) (C.x hI a) = C.reservoirSet hI k := by
  ext x
  obtain ⟨n,rfl⟩ := C.x_surj hI x
  change C.m hI (C.x hI n) (C.x hI a) ↔ C.x hI n ∈ C.reservoirSet hI k
  rw [m_x,mem_reservoir]
  constructor <;> intro hh <;> filter_upwards [h,hh] with i he hi
  · change C.xe n i ∈ Trace B.m (C.xe a i) at hi
    rwa [he] at hi
  · change C.xe n i ∈ Trace B.m (C.xe a i)
    rwa [he]

noncomputable def stageCode (n : ℕ) := C.one .liftStage rfl (C.run hI n).code
@[simp] theorem stage_eval (n : ℕ) (i : I) : C.re (C.stageCode hI n) i = B.beta ((C.eval (C.run hI n).code).idx i) := by
  simp [stageCode,one,re,C.eval_op,operation]
@[simp] theorem seed_x0 (i : I) : C.xe (C.seedCode 0) i = B.universal := by simp [xe,C.eval_seed,seed]
@[simp] theorem seed_x1 (i : I) : C.xe (C.seedCode 1) i = B.omega := by simp [xe,C.eval_seed,seed]
@[simp] theorem seed_xnum (n : ℕ) (i : I) : C.xe (C.seedCode (n+2)) i = B.num n := by simp [xe,C.eval_seed,seed]
@[simp] theorem seed_r0 (i : I) : C.re (C.seedCode 0) i = B.cap := by simp [re,C.eval_seed,seed]
@[simp] theorem seed_r1 (i : I) : C.re (C.seedCode 1) i = B.low := by simp [re,C.eval_seed,seed]

/-- The actual rank frame: every field of the unchanged specification is
supplied by the same filter and same quotient of selected codes. -/
noncomputable def frame : RankFrame (C.QX hI) (C.QR hI) qs := by
  classical
  refine {
    m := C.m hI
    D := Set.range (C.reservoirSet hI)
    rank := C.rank hI
    cap := C.r hI (C.seedCode 0)
    low := C.r hI (C.seedCode 1)
    stage := fun n => C.r hI (C.stageCode hI n)
    universal := C.x hI (C.seedCode 0)
    num := fun n => C.x hI (C.seedCode (n+2))
    omega := C.x hI (C.seedCode 1)
    countableD := Set.countable_range _
    ext := ?_
    rank_lt := ?_
    stage_lt := ?_
    low_lt := ?_
    descending := ?_
    cap_limit := ?_
    rank_cofinal := ?_
    universal_rank := ?_
    universal_trace := ?_
    small_trace := ?_
    trace_mem := ?_
    singleton_mem := ?_
    extension_mem := ?_
    bounded_rep := ?_
    reflected_rep := ?_
    power_mem := ?_
    power_rank := ?_
    naturals := ?_ }
  · intro a b he
    obtain ⟨n,rfl⟩ := C.x_surj hI a
    obtain ⟨k,rfl⟩ := C.x_surj hI b
    by_contra hn
    have hne := Ultrafilter.eventually_not.mpr (fun h => hn ((C.x_eq hI n k).mpr h))
    let j := C.two .badExt rfl n k
    have hbad : (C.W hI).Large (fun i => ¬ (B.m (C.xe j i) (C.xe n i) ↔ B.m (C.xe j i) (C.xe k i))) := by
      filter_upwards [hne] with i hi
      have hex : ∃ x, ¬ (B.m x (C.xe n i) ↔ B.m x (C.xe k i)) := by
        by_contra hn
        apply hi
        apply B.ext
        ext x
        exact Classical.byContradiction (fun h => hn ⟨x,h⟩)
      simpa [j,two,xe,C.eval_op,operation] using B.selectX_spec hex
    have hsame : C.m hI (C.x hI j) (C.x hI n) ↔ C.m hI (C.x hI j) (C.x hI k) := by
      change C.x hI j ∈ Trace (C.m hI) (C.x hI n) ↔ C.x hI j ∈ Trace (C.m hI) (C.x hI k)
      rw [he]
    rw [m_x,m_x] at hsame
    have hall := Ultrafilter.eventually_imp.mpr hsame.mp
    have hall' := Ultrafilter.eventually_imp.mpr hsame.mpr
    exact CodeQuot.false_not_large _ (by filter_upwards [hbad,hall,hall'] with i hi h₁ h₂; exact hi ⟨h₁,h₂⟩)
  · intro a
    obtain ⟨n,rfl⟩ := C.x_surj hI a
    rw [rank_x,r_lt]
    exact Eventually.of_forall (fun i => by simpa using B.rank_lt (C.xe n i))
  · intro n
    rw [r_lt]
    exact Eventually.of_forall (fun i => by simpa using B.stage_lt ((C.eval (C.run hI n).code).idx i))
  · intro n
    rw [r_lt]
    exact Eventually.of_forall (fun i => by simpa using B.low_lt ((C.eval (C.run hI n).code).idx i))
  · intro n
    rw [r_lt]
    filter_upwards [(C.chain hI).large_ultra (C.descending_large hI n)] with i hi
    simpa using B.beta_strict hi
  · intro d hd
    obtain ⟨n,rfl⟩ := C.r_surj hI d
    rw [r_lt] at hd
    let k := C.one .capUp rfl n
    have he : (C.W hI).Large (fun i => C.re n i < C.re k i ∧ C.re k i < B.cap) := by
      filter_upwards [hd] with i hi
      have hex := B.cap_limit (C.re n i) (by simpa using hi)
      simpa [k,re,one,C.eval_op,operation] using B.selectR_spec hex
    exact ⟨C.r hI k,(C.r_lt hI _ _).mpr (he.mono (fun _ hh => hh.1)),
      (C.r_lt hI _ _).mpr (he.mono (fun i hh => by simpa using hh.2))⟩
  · intro d hd
    obtain ⟨n,rfl⟩ := C.r_surj hI d
    rw [r_lt] at hd
    let k := C.one .rankUp rfl n
    refine ⟨C.x hI k,?_⟩
    rw [rank_x,r_le]
    filter_upwards [hd] with i hi
    have hex := B.rank_cofinal (C.re n i) (by simpa using hi)
    rw [C.rank_eval]
    simpa only [k,xe,one,C.eval_op,operation] using B.selectX_spec hex
  · rw [rank_x,r_le]
    exact Eventually.of_forall (fun i => by simpa using B.universal_rank)
  · intro a
    obtain ⟨n,rfl⟩ := C.x_surj hI a
    rw [m_x]
    exact Eventually.of_forall (fun i => by simpa using B.universal_trace (C.xe n i))
  · intro a ha x hm
    obtain ⟨n,rfl⟩ := C.x_surj hI a
    obtain ⟨k,rfl⟩ := C.x_surj hI x
    rw [rank_x,rank_x]
    apply C.le_max_of_large hI
    have hne := Ultrafilter.eventually_not.mpr (fun h => ha ((C.x_eq hI n (C.seedCode 0)).mpr h))
    filter_upwards [hne,(C.m_x hI k n).mp hm] with i hne hm
    simpa using B.small_trace (C.xe n i) (by simpa using hne) (C.xe k i) hm
  · intro a
    obtain ⟨n,rfl⟩ := C.x_surj hI a
    refine ⟨C.one .trace rfl n,(C.trace_of_large hI n _ (Eventually.of_forall (fun i => ?_))).symm⟩
    simp [be,xe,one,C.eval_op,operation]
  · intro a
    obtain ⟨n,rfl⟩ := C.x_surj hI a
    refine ⟨C.one .singleton rfl n,?_⟩
    ext x
    obtain ⟨k,rfl⟩ := C.x_surj hI x
    rw [mem_reservoir,Set.mem_singleton_iff,x_eq]
    simp [be,xe,one,C.eval_op,operation]
  · intro q hq p
    let e : Fin q.1 → ℕ := fun j => CodeQuot.repr (C.W hI) C.xe (p j)
    have he : (fun j => C.x hI (e j)) = p := funext (fun j => CodeQuot.cls_repr _ _ _)
    refine ⟨C.opCode (.extension q) e,?_⟩
    ext x
    obtain ⟨n,rfl⟩ := C.x_surj hI x
    rw [mem_reservoir,← he]
    change _ ↔ q.2.eval (C.m hI) (C.m hI) (push (C.x hI n) (fun j => C.x hI (e j)))
    have henv : (fun j => C.x hI (push n e j)) = push (C.x hI n) (fun j => C.x hI (e j)) := by
      funext j; refine Fin.cases ?_ (fun k => ?_) j <;> simp
    rw [← henv,C.los hI]
    have henv' (i : I) : (fun j => C.xe (push n e j) i) = push (C.xe n i) (fun j => C.xe (e j) i) := by
      funext j; refine Fin.cases ?_ (fun k => ?_) j <;> simp
    simp [be,xe,C.eval_op,operation,Extension,henv']
  · intro E hE d hd hb
    obtain ⟨k,rfl⟩ := hE
    obtain ⟨n,rfl⟩ := C.r_surj hI d
    have hbound : (C.W hI).Large (fun i => ∀ x ∈ C.be k i, B.rank x < C.re n i) := by
      by_contra hn
      have hbad := Ultrafilter.eventually_not.mpr hn
      let j := C.two .badBound rfl k n
      have hh : (C.W hI).Large (fun i => C.xe j i ∈ C.be k i ∧ ¬ B.rank (C.xe j i) < C.re n i) := by
        filter_upwards [hbad] with i hi
        have hex : ∃ x, x ∈ C.be k i ∧ ¬ B.rank x < C.re n i := by
          obtain ⟨x, hx⟩ := not_forall.mp hi
          exact ⟨x, not_imp.mp hx⟩
        simpa [j,two,xe,be,re,C.eval_op,operation] using B.selectX_spec hex
      have hm := (C.mem_reservoir hI j k).mpr (hh.mono (fun _ h => h.1))
      have hlt := hb (C.x hI j) hm
      rw [rank_x,r_lt] at hlt
      exact CodeQuot.false_not_large _ (by filter_upwards [hlt,hh] with i hi hj; exact hj.2 (by simpa using hi))
    let a := C.two .bounded rfl k n
    have hrep : (C.W hI).Large (fun i => Trace B.m (C.xe a i) = C.be k i ∧
      B.rank (C.xe a i) ≤ max (C.re n i) B.low) := by
      filter_upwards [hbound,(C.r_lt hI _ _).mp hd] with i hh hi
      have hex := B.bounded_rep (C.be k i) (C.re n i) (by simpa using hi) hh
      simpa [a,two,xe,be,re,C.eval_op,operation] using B.selectX_spec hex
    refine ⟨C.x hI a,C.trace_of_large hI a k (hrep.mono (fun _ h => h.1)),?_⟩
    rw [rank_x]
    exact C.le_max_of_large hI _ _ _ (hrep.mono (fun i h => by simpa using h.2))
  · intro t q hq p hp a ha
    obtain ⟨n,rfl⟩ := C.x_surj hI a
    let e : Fin q.1 → ℕ := fun j => CodeQuot.repr (C.W hI) C.xe (p j)
    have he : (fun j => C.x hI (e j)) = p := funext (fun j => CodeQuot.cls_repr _ _ _)
    have hparams : (C.W hI).Large (fun i => ∀ j, B.rank (C.xe (e j) i) < B.beta ((C.eval (C.run hI t).code).idx i)) := by
      apply CodeQuot.all_fin
      intro j
      have h := hp j
      rw [← he,rank_x,r_lt] at h
      exact h.mono (fun i hi => by simpa using hi)
    have hrep : (extensionF q.2).eval (C.m hI) (C.m hI) (push (C.x hI n) (fun j => C.x hI (e j))) := by
      rw [he]
      apply (DESTSemantic.extension_correct _ _ q.2 _ _).mpr
      intro x
      change x ∈ Trace (C.m hI) (C.x hI n) ↔ x ∈ Extension (C.m hI) q p
      rw [ha]
    have env : (fun j => C.x hI (push n e j)) = push (C.x hI n) (fun j => C.x hI (e j)) := by
      funext j; refine Fin.cases ?_ (fun k => ?_) j <;> simp
    have hl := (C.los hI (extensionF q.2) (push n e)).mp (by rwa [env])
    rw [rank_x,r_lt]
    filter_upwards [hparams,hl] with i hpar hqeval
    have env' : (fun j => C.xe (push n e j) i) = push (C.xe n i) (fun j => C.xe (e j) i) := by
      funext j; refine Fin.cases ?_ (fun k => ?_) j <;> simp
    rw [env'] at hqeval
    have htrace : Trace B.m (C.xe n i) = Extension B.m q (fun j => C.xe (e j) i) := by
      ext x
      exact (DESTSemantic.extension_correct _ _ q.2 _ _).mp hqeval x
    simpa using B.reflected_rep ((C.eval (C.run hI t).code).idx i) q hq _ hpar _ htrace
  · intro a
    obtain ⟨n,rfl⟩ := C.x_surj hI a
    refine ⟨C.one .power rfl n,?_⟩
    ext b
    obtain ⟨k,rfl⟩ := C.x_surj hI b
    rw [mem_reservoir]
    change _ ↔ DESTOriginal.Sub (C.m hI) (C.x hI k) (C.x hI n)
    let e : Fin 2 → ℕ := fun i => if i.val = 0 then k else n
    have hh := C.los hI (DESTUC.subF (0 : Fin 2) 1) e
    simpa [DESTUC.subF_correct,e,be,xe,one,C.eval_op,operation] using hh.symm
  · intro a ha b hb
    obtain ⟨n,rfl⟩ := C.x_surj hI a
    obtain ⟨k,rfl⟩ := C.x_surj hI b
    have hne := Ultrafilter.eventually_not.mpr (fun h => ha ((C.x_eq hI n (C.seedCode 0)).mpr h))
    let e : Fin 2 → ℕ := fun i => if i.val = 0 then k else n
    have hh := C.los hI (DESTUC.subF (0 : Fin 2) 1) e
    have hsub : (C.W hI).Large (fun i => DESTOriginal.Sub B.m (C.xe k i) (C.xe n i)) := by
      apply hh.mp
      simpa [DESTUC.subF_correct,e] using hb
    rw [rank_x,rank_x]
    apply C.le_max_of_large hI
    filter_upwards [hne,hsub] with i hi hj
    simpa using B.power_rank (C.xe n i) (by simpa using hi) (C.xe k i) hj
  · constructor
    · intro a ha
      obtain ⟨n,rfl⟩ := C.x_surj hI a
      have hl := (C.m_x hI n (C.seedCode (0+2))).mp ha
      exact CodeQuot.false_not_large _ (hl.mono (fun i hi => B.naturals.zero _ (by simpa using hi)))
    · intro n a
      obtain ⟨k,rfl⟩ := C.x_surj hI a
      rw [m_x,x_eq,m_x]
      have hpoint (i : I) : B.m (C.xe k i) (C.xe (C.seedCode (n+1+2)) i) ↔
        C.xe k i = C.xe (C.seedCode (n+2)) i ∨ B.m (C.xe k i) (C.xe (C.seedCode (n+2)) i) := by
        simpa using B.naturals.succ n (C.xe k i)
      rw [← Ultrafilter.eventually_or]
      exact ⟨fun h => h.mono (fun i => (hpoint i).mp),fun h => h.mono (fun i => (hpoint i).mpr)⟩
    · intro a
      obtain ⟨k,rfl⟩ := C.x_surj hI a
      rw [m_x]
      constructor
      · intro h
        obtain ⟨n,hn⟩ := C.nat_large hI k
        refine ⟨n,(C.x_eq hI _ _).mpr ?_⟩
        filter_upwards [h,(C.chain hI).large_ultra hn] with i hi hj
        have hr := B.natTest_recover (C.xe k) i (by simpa using hi)
        rw [hj] at hr
        simpa using hr
      · rintro ⟨n,hn⟩
        filter_upwards [(C.x_eq hI _ _).mp hn] with i hi
        rw [C.seed_x1]
        apply (B.naturals.omega _).mpr
        exact ⟨n,by simpa using hi⟩

end
end Codes
end DESTUC.RankConstruction.Direct

namespace DESTUC
open RankConstruction.Direct

/-- The direct selected-function construction supplies rank frames for
every finite list, including the empty list. -/
theorem rankFramesExist : RankFramesExist := by
  classical
  intro qs
  let I := Set ℕ
  obtain ⟨ord,hord⟩ := exists_wellFoundedLT I
  letI : LinearOrder I := ord
  let wf : WellFounded (@LT.lt I ord.toLT) := hord
  obtain ⟨cap,⟨B⟩⟩ := ordinary_base I wf qs
  obtain ⟨C⟩ := codes_exist B wf
  let hI : ¬ (Set.univ : Set I).Countable := index_uncountable
  have hX : Countable (C.QX hI) := Function.Surjective.countable (C.x_surj hI)
  exact ⟨C.QX hI,C.QR hI,hX,C.ord hI,⟨C.frame hI⟩⟩

theorem consistent_UV_UP_UC2 : DESTUC.Consistent :=
  consistent_of_rank_frames rankFramesExist

theorem model_UV_UP_UC2 : ∃ (X : Type) (m r : X → X → Prop), Nonempty X ∧ DESTUC.Theory m r :=
  model_of_rank_frames rankFramesExist
end DESTUC
