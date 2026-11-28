import DEST.UniversalCollectionDirectBase
import DEST.UniversalCollectionRefinement
import Mathlib.Order.Filter.Ultrafilter.Defs

/-! Select a countable family of actual maps by closure under the explicitly
listed pointwise operations. Supports and index maps are in the same
workspace, so thinning does not add a map outside the selected family. -/
set_option autoImplicit false
set_option maxHeartbeats 0
universe u v w z
namespace DESTUC.RankConstruction.Direct
open DESTReference DESTStrength Filter

namespace FiniteHull
variable {W : Type u} {J : Type v} [Countable J]
  (arity : J → ℕ) (op : (j : J) → (Fin (arity j) → W) → W) (seed : Set W)

def step (S : Set W) : Set W := S ∪ Set.range (fun t : Σ j : J, Fin (arity j) → ↥S =>
  op t.1 (fun k => (t.2 k).val))

def stage : ℕ → Set W
  | 0 => seed
  | n+1 => step arity op (stage n)

def hull : Set W := ⋃ n, stage arity op seed n

theorem countable_stage (hs : seed.Countable) (n : ℕ) : (stage arity op seed n).Countable := by
  induction n with
  | zero => exact hs
  | succ n ih =>
    letI : Countable ↥(stage arity op seed n) := ih
    exact ih.union (Set.countable_range _)

theorem countable_hull (hs : seed.Countable) : (hull arity op seed).Countable :=
  Set.countable_iUnion (countable_stage arity op seed hs)

theorem mono_stage : Monotone (stage arity op seed) := by
  apply monotone_nat_of_le_succ
  intro n x hx
  exact Or.inl hx

theorem seed_sub : seed ⊆ hull arity op seed := fun _ hx => Set.mem_iUnion.mpr ⟨0,hx⟩

theorem tuple_stage {n : ℕ} (p : Fin n → W) (hp : ∀ j, p j ∈ hull arity op seed) :
    ∃ k, ∀ j, p j ∈ stage arity op seed k := by
  induction n with
  | zero => exact ⟨0,fun j => Fin.elim0 j⟩
  | succ n ih =>
    obtain ⟨k,hk⟩ := Set.mem_iUnion.mp (hp 0)
    obtain ⟨l,hl⟩ := ih (fun j => p j.succ) (fun j => hp j.succ)
    refine ⟨max k l,fun j => ?_⟩
    refine Fin.cases ?_ (fun i => ?_) j
    · exact mono_stage arity op seed (le_max_left _ _) hk
    · exact mono_stage arity op seed (le_max_right _ _) (hl i)

theorem closed (j : J) (p : Fin (arity j) → W) (hp : ∀ k, p k ∈ hull arity op seed) :
    op j p ∈ hull arity op seed := by
  obtain ⟨n,hn⟩ := tuple_stage arity op seed p hp
  exact Set.mem_iUnion.mpr ⟨n+1,Or.inr ⟨⟨j,fun k => ⟨p k,hn k⟩⟩,rfl⟩⟩
end FiniteHull

structure Workspace (I : Type u) (X : Type v) (R : Type w) where
  x : I → X
  r : I → R
  b : I → Set X
  support : Set I
  idx : I → I

local instance (n : ℕ) : Countable (Formula n) :=
  Function.Injective.countable (f := @CountableHull.encode n) CountableHull.encode_injective

inductive Op where
  | rank | trace | singleton | power | rankUp | capUp | bounded | badBound | badExt | badSub
  | extension (q : Unary) | counter (q : Unary)
  | fiber | thin | liftStage
  deriving Countable

abbrev Op.arity : Op → ℕ
  | .extension q | .counter q => q.1
  | .bounded | .badBound | .badExt | .badSub | .fiber => 2
  | _ => 1

variable {I : Type u} [LinearOrder I] {X : Type v} {R : Type w} [LinearOrder R]
  {qs : List Unary} (B : Base I X R qs)
  (wf : WellFounded ((· < ·) : I → I → Prop))

namespace Base

noncomputable def seed (n : ℕ) : Workspace I X R where
  x := fun _ => match n with | 0 => B.universal | 1 => B.omega | k+2 => B.num k
  r := fun _ => if n = 0 then B.cap else B.low
  b := fun _ => ∅
  support := Set.univ
  idx := id

noncomputable def selectX (P : X → Prop) : X := by
  classical
  exact if h : ∃ a, P a then Classical.choose h else B.universal

theorem selectX_spec {P : X → Prop} (h : ∃ a, P a) : P (B.selectX P) := by
  classical
  rw [selectX,dif_pos h]
  exact Classical.choose_spec h

noncomputable def selectR (P : R → Prop) : R := by
  classical
  exact if h : ∃ a, P a then Classical.choose h else B.low

theorem selectR_spec {P : R → Prop} (h : ∃ a, P a) : P (B.selectR P) := by
  classical
  rw [selectR,dif_pos h]
  exact Classical.choose_spec h

noncomputable def natTest (f : I → X) (i : I) : ℕ := by
  classical
  exact if h : ∃ n, B.num n = f i then Classical.choose h else 0

theorem natTest_recover (f : I → X) (i : I) (h : B.m (f i) B.omega) :
    B.num (B.natTest f i) = f i := by
  classical
  have he := (B.naturals.omega _).mp h
  rw [natTest,dif_pos he]
  exact Classical.choose_spec he

noncomputable def fiberStep (s t : Workspace I X R) : Workspace I X R := by
  classical
  exact if h : ¬ s.support.Countable then
    {s with support := Classical.choose (fiber_uncountable s.support h (B.natTest t.x))} else s

theorem fiberStep_spec (s t : Workspace I X R) (h : ¬ s.support.Countable) :
    ¬ (B.fiberStep s t).support.Countable ∧ (B.fiberStep s t).support ⊆ s.support ∧
    (∃ n, ∀ i ∈ (B.fiberStep s t).support, B.natTest t.x i = n) ∧
    (B.fiberStep s t).idx = s.idx := by
  classical
  rw [fiberStep,dif_pos h]
  have hh := Classical.choose_spec (fiber_uncountable s.support h (B.natTest t.x))
  exact ⟨hh.1,hh.2.1,hh.2.2,rfl⟩

noncomputable def thinStep (s : Workspace I X R) : Workspace I X R := by
  classical
  exact if h : ¬ s.support.Countable ∧ StrictMonoOn s.idx s.support then
    let hT := thin_uncountable wf s.support h.1 s.idx h.2
    {s with support := Classical.choose hT, idx := Classical.choose (Classical.choose_spec hT)}
    else s

theorem thinStep_spec (s : Workspace I X R) (h : ¬ s.support.Countable ∧ StrictMonoOn s.idx s.support) :
    ¬ (thinStep wf s).support.Countable ∧ (thinStep wf s).support ⊆ s.support ∧
    StrictMonoOn (thinStep wf s).idx (thinStep wf s).support ∧
    ∀ i ∈ (thinStep wf s).support, (thinStep wf s).idx i < s.idx i := by
  classical
  rw [thinStep,dif_pos h]
  exact Classical.choose_spec (Classical.choose_spec (thin_uncountable wf s.support h.1 s.idx h.2))

/-- Each operation is a concrete map of a finite tuple of workspace elements.
The negative witness operations are essential: universal quantification in
an external countable quotient must not silently become pointwise universal. -/
noncomputable def operation : (o : Op) → (Fin o.arity → Workspace I X R) → Workspace I X R
  | .rank, p => {B.seed 0 with r := fun i => B.rank ((p 0).x i)}
  | .trace, p => {B.seed 0 with b := fun i => Trace B.m ((p 0).x i)}
  | .singleton, p => {B.seed 0 with b := fun i => {(p 0).x i}}
  | .power, p => {B.seed 0 with b := fun i => {x | DESTOriginal.Sub B.m x ((p 0).x i)}}
  | .rankUp, p => {B.seed 0 with x := fun i => B.selectX (fun a => (p 0).r i ≤ B.rank a)}
  | .capUp, p => {B.seed 0 with r := fun i => B.selectR (fun d => (p 0).r i < d ∧ d < B.cap)}
  | .bounded, p => {B.seed 0 with x := fun i => B.selectX (fun a =>
      Trace B.m a = (p 0).b i ∧ B.rank a ≤ max ((p 1).r i) B.low)}
  | .badBound, p => {B.seed 0 with x := fun i => B.selectX (fun a =>
      a ∈ (p 0).b i ∧ ¬ B.rank a < (p 1).r i)}
  | .badExt, p => {B.seed 0 with x := fun i => B.selectX (fun a =>
      ¬ (B.m a ((p 0).x i) ↔ B.m a ((p 1).x i)))}
  | .badSub, p => {B.seed 0 with x := fun i => B.selectX (fun a =>
      B.m a ((p 0).x i) ∧ ¬ B.m a ((p 1).x i))}
  | .extension q, p => {B.seed 0 with b := fun i => Extension B.m q (fun j => (p j).x i)}
  | .counter q, p => {B.seed 0 with x := fun i => B.selectX (fun a =>
      ¬ q.2.eval B.m B.m (push a (fun j => (p j).x i)))}
  | .fiber, p => B.fiberStep (p 0) (p 1)
  | .thin, p => thinStep wf (p 0)
  | .liftStage, p => {B.seed 0 with r := fun i => B.beta ((p 0).idx i)}

end Base
open Base

structure Codes where
  eval : ℕ → Workspace I X R
  seedCode : ℕ → ℕ
  opCode : (o : Op) → (Fin o.arity → ℕ) → ℕ
  eval_seed : ∀ n, eval (seedCode n) = B.seed n
  eval_op : ∀ o p, eval (opCode o p) = B.operation wf o (fun j => eval (p j))

/-- No local resource is postulated: the countable closure supplies a code
for every operation on any previously selected tuple. -/
theorem codes_exist : Nonempty (Codes B wf) := by
  classical
  let S := FiniteHull.hull Op.arity (B.operation wf) (Set.range B.seed)
  have hc : S.Countable := FiniteHull.countable_hull _ _ _ (Set.countable_range _)
  have hs (n : ℕ) : B.seed n ∈ S := FiniteHull.seed_sub _ _ _ ⟨n,rfl⟩
  letI : Countable ↥S := hc
  letI : Nonempty ↥S := ⟨⟨B.seed 0,hs 0⟩⟩
  obtain ⟨e,he⟩ := exists_surjective_nat ↥S
  let code (x : ↥S) := Classical.choose (he x)
  have hcode (x : ↥S) : e (code x) = x := Classical.choose_spec (he x)
  let opVal (o : Op) (p : Fin o.arity → ℕ) : ↥S :=
    ⟨B.operation wf o (fun j => (e (p j)).val),FiniteHull.closed _ _ _ o _ (fun j => (e (p j)).property)⟩
  exact ⟨{
    eval := fun n => (e n).val
    seedCode := fun n => code ⟨B.seed n,hs n⟩
    opCode := fun o p => code (opVal o p)
    eval_seed := fun n => congrArg Subtype.val (hcode ⟨B.seed n,hs n⟩)
    eval_op := fun o p => congrArg Subtype.val (hcode (opVal o p)) }⟩

namespace Codes
variable {B wf} (C : Codes B wf)

def one (o : Op) (h : o.arity = 1) (n : ℕ) : ℕ := C.opCode o (fun _ => n)
def two (o : Op) (h : o.arity = 2) (n k : ℕ) : ℕ := C.opCode o (fun i => if i.val = 0 then n else k)

structure State where
  code : ℕ
  large : ¬ (C.eval code).support.Countable
  increasing : StrictMonoOn (C.eval code).idx (C.eval code).support

noncomputable def initial (hI : ¬ (Set.univ : Set I).Countable) : C.State :=
  ⟨C.seedCode 0,by simpa only [C.eval_seed,seed] using hI,
    by rw [C.eval_seed]; exact fun _ _ _ _ h => h⟩

noncomputable def advance (s : C.State) (n : ℕ) : C.State := by
  let c := C.two .fiber rfl s.code n
  have he : C.eval c = B.fiberStep (C.eval s.code) (C.eval n) := by
    simp [c,two,C.eval_op,operation]
  have hf := B.fiberStep_spec (C.eval s.code) (C.eval n) s.large
  have hgood : ¬ (C.eval c).support.Countable ∧ StrictMonoOn (C.eval c).idx (C.eval c).support := by
    rw [he]
    exact ⟨hf.1,by rw [hf.2.2.2]; exact fun _ hx _ hy h => s.increasing (hf.2.1 hx) (hf.2.1 hy) h⟩
  let d := C.one .thin rfl c
  have hd : C.eval d = thinStep wf (C.eval c) := by simp [d,one,C.eval_op,operation]
  have ht := thinStep_spec wf (C.eval c) hgood
  exact ⟨d,by rw [hd]; exact ht.1,by rw [hd]; exact ht.2.2.1⟩

theorem advance_spec (s : C.State) (n : ℕ) :
    (C.eval (C.advance s n).code).support ⊆ (C.eval s.code).support ∧
    (∃ k, ∀ i ∈ (C.eval (C.advance s n).code).support, B.natTest (C.eval n).x i = k) ∧
    (∀ i ∈ (C.eval (C.advance s n).code).support, (C.eval (C.advance s n).code).idx i < (C.eval s.code).idx i) := by
  let c := C.two .fiber rfl s.code n
  have he : C.eval c = B.fiberStep (C.eval s.code) (C.eval n) := by simp [c,two,C.eval_op,operation]
  have hf := B.fiberStep_spec (C.eval s.code) (C.eval n) s.large
  have hgood : ¬ (C.eval c).support.Countable ∧ StrictMonoOn (C.eval c).idx (C.eval c).support := by
    rw [he]
    exact ⟨hf.1,by rw [hf.2.2.2]; exact fun _ hx _ hy h => s.increasing (hf.2.1 hx) (hf.2.1 hy) h⟩
  have ht := thinStep_spec wf (C.eval c) hgood
  have hd : C.eval (C.advance s n).code = thinStep wf (C.eval c) := by
    change C.eval (C.one .thin rfl c) = _
    simp [one,C.eval_op,operation]
  rw [hd]
  obtain ⟨k,hk⟩ := hf.2.2.1
  refine ⟨?_,⟨k,?_⟩,?_⟩
  · intro i hi
    have hh := ht.2.1 hi
    rw [he] at hh
    exact hf.2.1 hh
  · intro i hi
    have hh := ht.2.1 hi
    rw [he] at hh
    exact hk i hh
  · intro i hi
    simpa only [he,hf.2.2.2] using ht.2.2.2 i hi

noncomputable def run (hI : ¬ (Set.univ : Set I).Countable) : ℕ → C.State
  | 0 => C.initial hI
  | n+1 => C.advance (run hI n) n

noncomputable def chain (hI : ¬ (Set.univ : Set I).Countable) : Chain I where
  support := fun n => (C.eval (C.run hI n).code).support
  inhabited_support := fun n => by
    by_contra hn
    apply (C.run hI n).large
    have he : (C.eval (C.run hI n).code).support = ∅ := Set.not_nonempty_iff_eq_empty.mp hn
    rw [he]
    exact Set.countable_empty
  step := fun n => (C.advance_spec (C.run hI n) n).1

theorem nat_large (hI : ¬ (Set.univ : Set I).Countable) (n : ℕ) :
    ∃ k, (C.chain hI).Large (fun i => B.natTest (C.eval n).x i = k) := by
  obtain ⟨k,hk⟩ := (C.advance_spec (C.run hI n) n).2.1
  exact ⟨k,n+1,hk⟩

theorem descending_large (hI : ¬ (Set.univ : Set I).Countable) (n : ℕ) :
    (C.chain hI).Large (fun i => (C.eval (C.run hI (n+1)).code).idx i < (C.eval (C.run hI n).code).idx i) :=
  ⟨n+1,(C.advance_spec (C.run hI n) n).2.2⟩
end Codes

end DESTUC.RankConstruction.Direct

namespace DESTUC.RankConstruction.Chain
variable {I : Type u} (C : Chain I)

def asFilter : Filter I where
  sets := {S | C.Large (fun i => i ∈ S)}
  univ_sets := C.of_all (fun _ => Set.mem_univ _)
  sets_of_superset := fun hp h => C.upward hp (fun _ hi => h hi)
  inter_sets := fun hp hq => C.both hp hq

instance : C.asFilter.NeBot := ⟨fun he => by
  have hm : (∅ : Set I) ∈ C.asFilter := by rw [he]; simp
  exact C.not_false (C.upward hm (fun _ h => h))⟩

noncomputable def ultra : Ultrafilter I := Ultrafilter.of C.asFilter

theorem large_ultra {p : I → Prop} (h : C.Large p) : ∀ᶠ i in (C.ultra : Filter I), p i :=
  Ultrafilter.of_le C.asFilter h
end DESTUC.RankConstruction.Chain
