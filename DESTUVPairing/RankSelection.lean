import DESTUVPairing.RankIntervals
import Mathlib.Data.Nat.Pairing
import Mathlib.Basic.Countable.Basic
import Mathlib.Order.Filter.Ultrafilter.Defs

set_option autoImplicit false
set_option maxHeartbeats 0

namespace DESTUVPairing.RankSelection

open Filter RankIntervals
open scoped Ordinal

universe u v w

variable {I : Type v} {R : Type u} {A : Type w} [LinearOrder R] [WellFoundedLT R]

structure Setup (I : Type v) (R : Type u) (A : Type w) where
  measure : A → R
  color : A → Option Nat
  boundary : R → A
  boundary_measure : ∀ r, measure (boundary r) = r
  boundary_color : ∀ r, color (boundary r) = none
  seed : A
  named : Nat → A
  operation : Nat → List A → A

structure Entry (I : Type v) (A : Type w) where
  fn : I → A
  low : Bool
  color : Option Nat

def Entry.valid (s : Setup I R A) (J : I → Set R) (e : Entry I A) : Prop :=
  ∀ i z, z ∈ J i → s.color (e.fn i) = e.color ∧
    (if e.low then s.measure (e.fn i) < z else z ≤ s.measure (e.fn i))

structure State (s : Setup I R A) where
  candidates : I → Set R
  wide : UnboundedLengths candidates
  small : ∀ i, length (candidates i) < ω₁
  entries : List (Entry I A)
  valid : ∀ e ∈ entries, e.valid s candidates

private theorem choose_entry (s : Setup I R A) {J : I → Set R} (hJ : UnboundedLengths J)
    (f : I → A) :
    ∃ (K : I → Set R) (e : Entry I A),
      UnboundedLengths K ∧ (∀ i, K i ⊆ J i) ∧ e.fn = f ∧ e.valid s K := by
  obtain ⟨a, ha⟩ := restrict_fiber hJ (s.color ∘ f)
  rcases rank_split ha (s.measure ∘ f) with h | h
  · refine ⟨_, ⟨f, true, a⟩, h, fun _ _ hz => hz.1.1, rfl, ?_⟩
    exact fun _ _ hz => ⟨hz.1.2, hz.2⟩
  · refine ⟨_, ⟨f, false, a⟩, h, fun _ _ hz => hz.1.1, rfl, ?_⟩
    exact fun _ _ hz => ⟨hz.1.2, hz.2⟩

structure Extension (s : Setup I R A) (old : State s) (first second : I → A) where
  next : State s
  lo : I → R
  hi : I → R
  firstEntry : Entry I A
  secondEntry : Entry I A
  first_eq : firstEntry.fn = first
  second_eq : secondEntry.fn = second
  entries_eq : next.entries = old.entries ++
    [firstEntry, secondEntry, ⟨s.boundary ∘ lo, true, none⟩, ⟨s.boundary ∘ hi, false, none⟩]
  refine_candidates : ∀ i z, z ∈ next.candidates i → z ∈ old.candidates i
  boundary_between : ∀ i z, z ∈ next.candidates i → lo i < z ∧ z < hi i
  boundary_witness : ∀ i, (next.candidates i).Nonempty →
    lo i ∈ old.candidates i ∧ hi i ∈ old.candidates i ∧ ∃ z ∈ old.candidates i, hi i < z

private theorem extension_exists (s : Setup I R A) (old : State s) (first second : I → A) :
    Nonempty (Extension s old first second) := by
  let : Nonempty R := ⟨s.measure s.seed⟩
  obtain ⟨J, e, hJ, hJo, he, heValid⟩ := choose_entry s old.wide first
  obtain ⟨K, f, hK, hKJ, hf, hfValid⟩ := choose_entry s hJ second
  have hKo (i : I) : K i ⊆ old.candidates i := (hKJ i).trans (hJo i)
  obtain ⟨L, lo, hi, hL, hLK, endpoints⟩ :=
    refine_interval hK (fun i => (length_mono (hKo i)).trans_lt (old.small i))
  have hLo (i : I) : L i ⊆ old.candidates i := fun _ hz => hKo i (hLK _ _ hz).1
  have hLow : (⟨s.boundary ∘ lo, true, none⟩ : Entry I A).valid s L :=
    fun i z hz => ⟨s.boundary_color _, by
      change s.measure (s.boundary (lo i)) < z
      rw [s.boundary_measure]
      exact (hLK i z hz).2.1⟩
  have hHigh : (⟨s.boundary ∘ hi, false, none⟩ : Entry I A).valid s L :=
    fun i z hz => ⟨s.boundary_color _, by
      change z ≤ s.measure (s.boundary (hi i))
      rw [s.boundary_measure]
      exact (hLK i z hz).2.2.le⟩
  let next : State s :=
    ⟨L, hL, fun i => (length_mono (hLo i)).trans_lt (old.small i),
      old.entries ++ [e, f, ⟨s.boundary ∘ lo, true, none⟩, ⟨s.boundary ∘ hi, false, none⟩], by
        intro g hg
        rcases List.mem_append.mp hg with hg | hg
        · exact fun i z hz => old.valid g hg i z (hLo i hz)
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
          rcases hg with rfl | rfl | rfl | rfl
          · exact fun i z hz => heValid i z (hKJ i (hLK i z hz).1)
          · exact fun i z hz => hfValid i z (hLK i z hz).1
          · exact hLow
          · exact hHigh⟩
  refine ⟨⟨next, lo, hi, e, f, he, hf, rfl, fun i _ hz => hLo i hz,
    fun i z hz => (hLK i z hz).2, ?_⟩⟩
  intro i hi'
  obtain ⟨hlo, hhi, z, hz, ht⟩ := endpoints i hi'
  exact ⟨hKo i hlo, hKo i hhi, z, hKo i hz, ht⟩

noncomputable def schedule : Nat → Nat × List Nat :=
  Classical.choose (exists_surjective_nat (Nat × List Nat))

theorem schedule_surjective : Function.Surjective schedule :=
  Classical.choose_spec (exists_surjective_nat (Nat × List Nat))

def get (s : Setup I R A) (entries : List (Entry I A)) (i : Nat) : I → A :=
  (entries[i]?.map Entry.fn).getD (fun _ => s.seed)

def execute (s : Setup I R A) (old : State s) (task : Nat × List Nat) : I → A :=
  fun i => s.operation task.1 (task.2.map fun k => get s old.entries k i)

noncomputable def extend (s : Setup I R A) (old : State s) (n : Nat) :
    Extension s old (fun _ => s.named n) (execute s old (schedule (Nat.unpair n).1)) :=
  Classical.choice (extension_exists s old _ _)

noncomputable def run (s : Setup I R A) (initial : State s) : Nat → State s
  | 0 => initial
  | n + 1 => (extend s (run s initial n) n).next

noncomputable abbrev result (s : Setup I R A) (initial : State s) (n : Nat) :=
  extend s (run s initial n) n

theorem entries_prefix (s : Setup I R A) (initial : State s) {m n : Nat} (h : m ≤ n) :
    (run s initial m).entries <+: (run s initial n).entries := by
  induction n, h using Nat.le_induction with
  | base => exact List.prefix_rfl
  | succ n h ih =>
    refine ih.trans ?_
    change _ <+: (result s initial n).next.entries
    rw [(result s initial n).entries_eq]
    exact List.prefix_append _ _

theorem length_run_ge (s : Setup I R A) (initial : State s) (n : Nat) :
    n ≤ (run s initial n).entries.length := by
  induction n with
  | zero => omega
  | succ n ih =>
    change n + 1 ≤ (result s initial n).next.entries.length
    rw [(result s initial n).entries_eq, List.length_append]
    simp only [List.length_cons, List.length_nil]
    omega

def Sections (s : Setup I R A) (initial : State s) : Set (I → A) :=
  {f | ∃ n, ∃ e ∈ (run s initial n).entries, e.fn = f}

theorem sections_countable (s : Setup I R A) (initial : State s) :
    (Sections s initial).Countable := by
  have h : Sections s initial = ⋃ n, Entry.fn '' {e | e ∈ (run s initial n).entries} := by
    ext f
    simp [Sections]
  rw [h]
  exact Set.countable_iUnion fun n => (List.finite_toSet (run s initial n).entries).countable.image _

theorem sections_include_constants (s : Setup I R A) (initial : State s) (n : Nat) :
    (fun _ => s.named n) ∈ Sections s initial := by
  refine ⟨n + 1, (result s initial n).firstEntry, ?_, (result s initial n).first_eq⟩
  change _ ∈ (result s initial n).next.entries
  rw [(result s initial n).entries_eq]
  simp

theorem sections_include_boundaries (s : Setup I R A) (initial : State s) (n : Nat) :
    s.boundary ∘ (result s initial n).lo ∈ Sections s initial ∧
      s.boundary ∘ (result s initial n).hi ∈ Sections s initial := by
  constructor
  · refine ⟨n + 1, ⟨s.boundary ∘ (result s initial n).lo, true, none⟩, ?_, rfl⟩
    change _ ∈ (result s initial n).next.entries
    rw [(result s initial n).entries_eq]
    simp
  · refine ⟨n + 1, ⟨s.boundary ∘ (result s initial n).hi, false, none⟩, ?_, rfl⟩
    change _ ∈ (result s initial n).next.entries
    rw [(result s initial n).entries_eq]
    simp

private theorem index_section (s : Setup I R A) (initial : State s)
    {f : I → A} (hf : f ∈ Sections s initial) :
    ∃ n k, ∀ m ≥ n, get s (run s initial m).entries k = f := by
  obtain ⟨n, e, he, rfl⟩ := hf
  obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp he
  obtain ⟨hLen, hItem⟩ := List.getElem?_eq_some_iff.mp hk
  refine ⟨n, k, fun m hm => ?_⟩
  have hp := entries_prefix s initial hm
  have hLen' := hLen.trans_le hp.length_le
  have hNew : (run s initial m).entries[k]? = some e :=
    List.getElem?_eq_some_iff.mpr ⟨hLen', (hp.getElem hLen).symm.trans hItem⟩
  simp [get, hNew]

private theorem list_indices (s : Setup I R A) (initial : State s)
    (fs : List (I → A)) (hf : ∀ f ∈ fs, f ∈ Sections s initial) :
    ∃ (n : Nat) (ks : List Nat), ∀ m ≥ n, ks.map (get s (run s initial m).entries) = fs := by
  induction fs with
  | nil => exact ⟨0, [], fun _ _ => rfl⟩
  | cons f fs ih =>
    obtain ⟨n, k, hk⟩ := index_section s initial (hf f (by simp))
    obtain ⟨n', ks, hks⟩ := ih (fun g hg => hf g (List.mem_cons_of_mem _ hg))
    exact ⟨max n n', k :: ks, fun m hm => by
      simp only [List.map_cons, hk m ((le_max_left n n').trans hm),
        hks m ((le_max_right n n').trans hm)]⟩

theorem sections_closed (s : Setup I R A) (initial : State s)
    (op : Nat) (fs : List (I → A)) (hf : ∀ f ∈ fs, f ∈ Sections s initial) :
    (fun i => s.operation op (fs.map fun f => f i)) ∈ Sections s initial := by
  obtain ⟨n, ks, hks⟩ := list_indices s initial fs hf
  obtain ⟨k, hk⟩ := schedule_surjective (op, ks)
  let m := Nat.pair k n
  let step := result s initial m
  have htask : schedule (Nat.unpair m).1 = (op, ks) := by simp [m, hk]
  refine ⟨m + 1, step.secondEntry, ?_, ?_⟩
  · change _ ∈ step.next.entries
    rw [step.entries_eq]
    simp
  · rw [step.second_eq, htask]
    funext i
    dsimp only [execute]
    have hMapped := congrArg (fun ys : List (I → A) => ys.map (fun f => f i))
      (hks m (Nat.right_le_pair k n))
    simpa only [List.map_map, Function.comp_def] using congrArg (s.operation op) hMapped

theorem candidates_antitone (s : Setup I R A) (initial : State s) {m n : Nat}
    (h : m ≤ n) (i : I) : (run s initial n).candidates i ⊆ (run s initial m).candidates i := by
  induction n, h using Nat.le_induction with
  | base => exact fun _ hz => hz
  | succ n h ih => exact fun z hz => ih ((result s initial n).refine_candidates i z hz)

def support (s : Setup I R A) (initial : State s) (n : Nat) : Set I :=
  {i | ((run s initial n).candidates i).Nonempty}

theorem support_antitone (s : Setup I R A) (initial : State s) :
    Antitone (support s initial) :=
  fun _ _ h _ hi => hi.mono (candidates_antitone s initial h _)

theorem support_nonempty (s : Setup I R A) (initial : State s) (n : Nat) :
    (support s initial n).Nonempty := by
  have h0 : (0 : Ordinal.{u}) < ω₁ :=
    (Ordinal.one_lt_omega0.trans Ordinal.omega0_lt_omega_one).trans_le' zero_le_one
  obtain ⟨i, hi⟩ := (run s initial n).wide 0 h0
  refine ⟨i, ?_⟩
  by_contra hn
  change ¬ ((run s initial n).candidates i).Nonempty at hn
  have he : (run s initial n).candidates i = ∅ := Set.not_nonempty_iff_eq_empty.mp hn
  rw [he] at hi
  simp [length] at hi

noncomputable def tail (s : Setup I R A) (initial : State s) : Filter I :=
  ⨅ n, 𝓟 (support s initial n)

theorem tail_neBot (s : Setup I R A) (initial : State s) : (tail s initial).NeBot := by
  apply iInf_neBot_of_directed'
  · intro a b
    exact ⟨max a b,
      principal_mono.mpr (support_antitone s initial (le_max_left _ _)),
      principal_mono.mpr (support_antitone s initial (le_max_right _ _))⟩
  · exact fun n => principal_neBot_iff.mpr (support_nonempty s initial n)

noncomputable def filter (s : Setup I R A) (initial : State s) : Ultrafilter I :=
  let : (tail s initial).NeBot := tail_neBot s initial
  Ultrafilter.of (tail s initial)

theorem eventually_support (s : Setup I R A) (initial : State s) (n : Nat) :
    ∀ᶠ i in filter s initial, i ∈ support s initial n := by
  let : (tail s initial).NeBot := tail_neBot s initial
  exact le_principal_iff.mp ((Ultrafilter.of_le (tail s initial)).trans (iInf_le _ n))

def Low (s : Setup I R A) (initial : State s) (f : I → A) : Prop :=
  ∃ n, ∃ e ∈ (run s initial n).entries, e.fn = f ∧ e.low = true

def High (s : Setup I R A) (initial : State s) (f : I → A) : Prop :=
  ∃ n, ∃ e ∈ (run s initial n).entries, e.fn = f ∧ e.low = false

theorem classified (s : Setup I R A) (initial : State s) {f : I → A}
    (hf : f ∈ Sections s initial) : Low s initial f ∨ High s initial f := by
  obtain ⟨n, e, he, rfl⟩ := hf
  cases h : e.low
  · exact Or.inr ⟨n, e, he, rfl, h⟩
  · exact Or.inl ⟨n, e, he, rfl, h⟩

theorem eventually_color (s : Setup I R A) (initial : State s) {f : I → A}
    (hf : f ∈ Sections s initial) :
    ∃ c, ∀ᶠ i in filter s initial, s.color (f i) = c := by
  obtain ⟨n, e, he, rfl⟩ := hf
  refine ⟨e.color, (eventually_support s initial n).mono ?_⟩
  rintro i ⟨z, hz⟩
  exact ((run s initial n).valid e he i z hz).1

theorem low_lt_high (s : Setup I R A) (initial : State s) {f g : I → A}
    (hf : Low s initial f) (hg : High s initial g) :
    ∀ᶠ i in filter s initial, s.measure (f i) < s.measure (g i) := by
  obtain ⟨m, f, hfm, rfl, hF⟩ := hf
  obtain ⟨n, g, hgn, rfl, hG⟩ := hg
  refine (eventually_support s initial (max m n)).mono ?_
  rintro i ⟨z, hz⟩
  have hf' := ((run s initial m).valid f hfm i z
    (candidates_antitone s initial (le_max_left _ _) i hz)).2
  have hg' := ((run s initial n).valid g hgn i z
    (candidates_antitone s initial (le_max_right _ _) i hz)).2
  simp only [hF, ite_true] at hf'
  simp only [hG, Bool.false_eq_true, ite_false] at hg'
  exact hf'.trans_le hg'

theorem before_later_lower_boundary (s : Setup I R A) (initial : State s)
    {f : I → A} (h : Low s initial f) :
    ∃ n, ∀ m ≥ n, ∀ᶠ i in filter s initial, s.measure (f i) < (result s initial m).lo i := by
  obtain ⟨n, e, he, rfl, hl⟩ := h
  refine ⟨n, fun m hm => (eventually_support s initial (m + 1)).mono ?_⟩
  intro i hi
  have hb := (result s initial m).boundary_witness i hi
  have h' := ((run s initial n).valid e he i _ (candidates_antitone s initial hm i hb.1)).2
  simpa only [hl, ite_true] using h'

theorem smaller_high_boundary (s : Setup I R A) (initial : State s)
    {f : I → A} (h : High s initial f) :
    ∃ n, ∀ᶠ i in filter s initial, (result s initial n).hi i < s.measure (f i) := by
  obtain ⟨n, e, he, rfl, hl⟩ := h
  refine ⟨n, (eventually_support s initial (n + 1)).mono ?_⟩
  intro i hi
  obtain ⟨_, _, z, hz, ht⟩ := (result s initial n).boundary_witness i hi
  have h' := ((run s initial n).valid e he i z hz).2
  simp only [hl, Bool.false_eq_true, ite_false] at h'
  exact ht.trans_le h'

theorem lower_boundary_low (s : Setup I R A) (initial : State s) (n : Nat) :
    Low s initial (s.boundary ∘ (result s initial n).lo) := by
  refine ⟨n + 1, ⟨s.boundary ∘ (result s initial n).lo, true, none⟩, ?_, rfl, rfl⟩
  change _ ∈ (result s initial n).next.entries
  rw [(result s initial n).entries_eq]
  simp

theorem upper_boundary_high (s : Setup I R A) (initial : State s) (n : Nat) :
    High s initial (s.boundary ∘ (result s initial n).hi) := by
  refine ⟨n + 1, ⟨s.boundary ∘ (result s initial n).hi, false, none⟩, ?_, rfl, rfl⟩
  change _ ∈ (result s initial n).next.entries
  rw [(result s initial n).entries_eq]
  simp

theorem boundaries_preserve (s : Setup I R A) (initial : State s) (n : Nat) :
    ∀ᶠ i in filter s initial,
      (result s initial n).lo i ∈ initial.candidates i ∧
        (result s initial n).hi i ∈ initial.candidates i := by
  refine (eventually_support s initial (n + 1)).mono ?_
  intro i hi
  have h := (result s initial n).boundary_witness i hi
  exact ⟨candidates_antitone s initial (Nat.zero_le n) i h.1,
    candidates_antitone s initial (Nat.zero_le n) i h.2.1⟩

end DESTUVPairing.RankSelection
