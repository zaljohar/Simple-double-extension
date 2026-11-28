import DEST.UniversalCollectionRankSpecification
import Mathlib.Order.Monotone.Basic

/-! Countable refinement and ordinal thinning, independently of a set theory
encoding. The local resource fields are the statements to be realized in a
countable elementary substructure of the ordinary ambient hierarchy. -/
set_option autoImplicit false
set_option maxHeartbeats 0
universe u
namespace DESTUC
namespace RankConstruction

/-- A descending sequence of nonempty supports. Eventual truth on these
supports is a proper filter, even though their intersection may be empty. -/
structure Chain (I : Type u) where
  support : ℕ → Set I
  inhabited_support : ∀ n, (support n).Nonempty
  step : ∀ n, support (n+1) ⊆ support n

namespace Chain
variable {I : Type u} (C : Chain I)

def Large (p : I → Prop) : Prop := ∃ n, ∀ i ∈ C.support n, p i

theorem nested {n k : ℕ} (h : n ≤ k) : C.support k ⊆ C.support n := by
  induction k with
  | zero =>
    have e : n = 0 := by omega
    subst n
    exact fun _ hx => hx
  | succ k ih =>
    by_cases hk : n ≤ k
    · exact fun _ hx => ih hk (C.step k hx)
    · have e : n = k+1 := by omega
      subst n
      exact fun _ hx => hx

theorem of_all {p : I → Prop} (h : ∀ i, p i) : C.Large p := ⟨0, fun i _ => h i⟩

theorem upward {p q : I → Prop} (hp : C.Large p) (h : ∀ i, p i → q i) : C.Large q := by
  obtain ⟨n, hn⟩ := hp
  exact ⟨n, fun i hi => h i (hn i hi)⟩

theorem both {p q : I → Prop} (hp : C.Large p) (hq : C.Large q) :
    C.Large (fun i => p i ∧ q i) := by
  obtain ⟨n, hn⟩ := hp
  obtain ⟨k, hk⟩ := hq
  exact ⟨max n k, fun i hi => ⟨hn i (C.nested (le_max_left n k) hi),
    hk i (C.nested (le_max_right n k) hi)⟩⟩

theorem not_false : ¬ C.Large (fun _ => False) := by
  rintro ⟨n, hn⟩
  obtain ⟨i, hi⟩ := C.inhabited_support n
  exact hn i hi

theorem incompatible {p : I → Prop} (hp : C.Large p) (hn : C.Large (fun i => ¬ p i)) : False :=
  C.not_false (C.upward (C.both hp hn) (fun _ h => h.2 h.1))

theorem implication {p q : I → Prop}
    (hd : C.Large p ∨ C.Large (fun i => ¬ p i)) :
    C.Large (fun i => p i → q i) ↔ (C.Large p → C.Large q) := by
  constructor
  · intro h hp
    exact C.upward (C.both h hp) (fun _ hh => hh.1 hh.2)
  · intro h
    rcases hd with hp | hn
    · exact C.upward (h hp) (fun _ hq _ => hq)
    · exact C.upward hn (fun _ hnp hpp => (hnp hpp).elim)

theorem congr_large {p q : I → Prop} (h : C.Large (fun i => p i ↔ q i)) :
    C.Large p ↔ C.Large q := by
  constructor
  · intro hp
    exact C.upward (C.both h hp) (fun _ hh => hh.1.mp hh.2)
  · intro hq
    exact C.upward (C.both h hq) (fun _ hh => hh.1.mpr hh.2)

end Chain

/-- Local resources on the internal ordinal domain *before* the ultrapower.
No descending sequence of ordinals and no RankFrame is assumed here.
`large` means internally unbounded, not externally uncountable. `events`
and `natTests` enumerate internal subsets and internal natural-valued maps.
The enumeration field expresses increasing enumeration of an internally
unbounded set, thinning to successor indices and internal reindexing. -/
structure RefinementBasis (I : Type u) [LinearOrder I] where
  large : Set I → Prop
  events : ℕ → Set I
  natTests : ℕ → I → ℕ
  ordinalFunctions : Set (I → I)
  next : I → I
  next_mono : StrictMono next
  next_gt : ∀ i, i < next i
  wf : WellFounded ((· < ·) : I → I → Prop)
  start : Set I
  start_large : large start
  id_internal : (fun i => i) ∈ ordinalFunctions
  nonempty : ∀ S, large S → S.Nonempty
  split : ∀ S, large S → ∀ n, ∃ T, large T ∧ T ⊆ S ∧
    (T ⊆ events n ∨ ∀ i ∈ T, i ∉ events n)
  fiber : ∀ S, large S → ∀ n, ∃ T k, large T ∧ T ⊆ S ∧
    ∀ i ∈ T, natTests n i = k
  enumerate : ∀ S, large S → ∃ e g : I → I,
    StrictMono e ∧ Set.range e = S ∧ large (Set.range (fun i => e (next i))) ∧
    g ∈ ordinalFunctions ∧ ∀ i, g (e (next i)) = i

namespace RefinementBasis
variable {I : Type u} [LinearOrder I] (B : RefinementBasis I)

include B in
/-- Every strictly increasing endomap of a well-ordered ordinal domain
is pointwise above the identity. This is used only in the base model. -/
theorem increasing_ge_id (f : I → I) (hf : StrictMono f) (i : I) : i ≤ f i := by
  refine B.wf.induction (C := fun x => x ≤ f x) i ?_
  intro x ih
  by_contra hn
  have hlt : f x < x := lt_of_not_ge hn
  have hg : f x ≤ f (f x) := ih (f x) hlt
  exact (not_lt_of_ge hg) (hf hlt)

/-- Produce a new *internal function*, not a descending sequence of actual
ordinals. Its values are lower only on a refined unbounded support. -/
theorem thin_descending (S : Set I) (hS : B.large S) (f : I → I)
    (hf : StrictMonoOn f S) : ∃ T g, B.large T ∧ T ⊆ S ∧
      g ∈ B.ordinalFunctions ∧ StrictMonoOn g T ∧ ∀ i ∈ T, g i < f i := by
  obtain ⟨e,g,he,heS,hlarge,hg,hindex⟩ := B.enumerate S hS
  let T : Set I := Set.range (fun i => e (B.next i))
  have hmem (i : I) : e i ∈ S := by
    rw [← heS]
    exact ⟨i,rfl⟩
  have hsub : T ⊆ S := by
    rintro x ⟨i,rfl⟩
    exact hmem _
  have hmono : StrictMono (fun i => f (e i)) := by
    intro i j hij
    exact hf (hmem i) (hmem j) (he hij)
  have htmono : StrictMono (fun i => e (B.next i)) := by
    intro i j hij
    exact he (B.next_mono hij)
  refine ⟨T,g,hlarge,hsub,hg,?_,?_⟩
  · rintro x ⟨i,rfl⟩ y ⟨j,rfl⟩ hxy
    rw [hindex i,hindex j]
    by_contra hn
    have hji : j ≤ i := le_of_not_gt hn
    exact (not_lt_of_ge (htmono.monotone hji)) hxy
  · rintro x ⟨i,rfl⟩
    rw [hindex i]
    exact lt_of_lt_of_le (B.next_gt i) (B.increasing_ge_id _ hmono (B.next i))

structure State where
  support : Set I
  index : I → I
  large_support : B.large support
  internal_index : index ∈ B.ordinalFunctions
  increasing : StrictMonoOn index support

/-- One refinement handles a Boolean decision, one natural-valued test,
and one strict inequality. All three requirements survive further thinning. -/
theorem advance (n : ℕ) (s : B.State) : ∃ t : B.State,
    t.support ⊆ s.support ∧
    (t.support ⊆ B.events n ∨ ∀ i ∈ t.support, i ∉ B.events n) ∧
    (∃ k, ∀ i ∈ t.support, B.natTests n i = k) ∧
    (∀ i ∈ t.support, t.index i < s.index i) := by
  obtain ⟨S,hS,hsub,hd⟩ := B.split s.support s.large_support n
  obtain ⟨T,k,hT,hTS,hk⟩ := B.fiber S hS n
  have hmono : StrictMonoOn s.index T := fun _ hi _ hj hij =>
    s.increasing (hsub (hTS hi)) (hsub (hTS hj)) hij
  obtain ⟨W,g,hW,hWT,hg,hinc,hlt⟩ := B.thin_descending T hT s.index hmono
  refine ⟨⟨W,g,hW,hg,hinc⟩,fun _ hi => hsub (hTS (hWT hi)),?_,⟨k,?_⟩,hlt⟩
  · rcases hd with hy | hn
    · exact Or.inl (fun _ hi => hy (hTS (hWT hi)))
    · exact Or.inr (fun i hi => hn i (hTS (hWT hi)))
  · exact fun i hi => hk i (hWT hi)

noncomputable def initial : B.State :=
  ⟨B.start,id,B.start_large,B.id_internal,fun _ _ _ _ h => h⟩

noncomputable def run : ℕ → B.State
  | 0 => B.initial
  | n+1 => Classical.choose (B.advance n (run n))

theorem run_step (n : ℕ) :
    (B.run (n+1)).support ⊆ (B.run n).support ∧
    ((B.run (n+1)).support ⊆ B.events n ∨ ∀ i ∈ (B.run (n+1)).support, i ∉ B.events n) ∧
    (∃ k, ∀ i ∈ (B.run (n+1)).support, B.natTests n i = k) ∧
    (∀ i ∈ (B.run (n+1)).support, (B.run (n+1)).index i < (B.run n).index i) :=
  Classical.choose_spec (B.advance n (B.run n))

noncomputable def chain : Chain I where
  support := fun n => (B.run n).support
  inhabited_support := fun n => B.nonempty _ (B.run n).large_support
  step := fun n => (B.run_step n).1

theorem decides (n : ℕ) : B.chain.Large (fun i => i ∈ B.events n) ∨
    B.chain.Large (fun i => i ∉ B.events n) := by
  rcases (B.run_step n).2.1 with hp | hn
  · exact Or.inl ⟨n+1,fun _ hi => hp hi⟩
  · exact Or.inr ⟨n+1,hn⟩

theorem constant_nat (n : ℕ) : ∃ k : ℕ, B.chain.Large (fun i => B.natTests n i = k) := by
  obtain ⟨k,hk⟩ := (B.run_step n).2.2.1
  exact ⟨k,n+1,hk⟩

theorem descending_modulo (n : ℕ) :
    B.chain.Large (fun i => (B.run (n+1)).index i < (B.run n).index i) :=
  ⟨n+1,(B.run_step n).2.2.2⟩

theorem all_indices_internal (n : ℕ) : (B.run n).index ∈ B.ordinalFunctions :=
  (B.run n).internal_index

end RefinementBasis
end RankConstruction
end DESTUC
