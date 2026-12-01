import MLEST.Pool

namespace MLEST
universe u
variable {A : Type u}

/-- Finite subsets really are definable at every comprehension level. -/
def finiteFormula : List A → Formula A
  | [] => .neg (.eq (.var 0) (.var 0))
  | a :: l => .disj (.eq (.var 0) (.par a)) (finiteFormula l)

theorem finiteFormula_below (n : Nat) (l : List A) : (finiteFormula l).belowLevel n := by
  induction l with
  | nil => trivial
  | cons a l ih => exact ⟨trivial,ih⟩

theorem finiteFormula_sat (m : Membership A) (l : List A) (x : A) :
    (finiteFormula l).sat m x ↔ x ∈ l := by
  induction l with
  | nil => simp [finiteFormula,Formula.sat,Formula.eval,Term.eval]
  | cons a l ih =>
    change (x = a ∨ (finiteFormula l).sat m x) ↔ x ∈ a::l
    rw [ih,List.mem_cons]

def FiniteRepAt (m : Membership A) (k : Nat) : Prop :=
  ∀ s : Set A, Covered s → ∃ a, Rep m k a (fun y => y ∈ s)

theorem finiteRep_of_comp {m : Membership A} {k : Nat} (h : CompAt m k) :
    FiniteRepAt m k := by
  classical
  intro s hs
  obtain ⟨l,hl⟩ := hs
  let t := l.filter (fun x => decide (x ∈ s))
  have ht : ∀ x, x ∈ t ↔ x ∈ s := by
    intro x
    constructor
    · intro hx
      have h : x ∈ l ∧ x ∈ s := by simpa [t,List.mem_filter] using hx
      exact h.2
    · intro hx
      have h : x ∈ l ∧ x ∈ s := ⟨hl x hx,hx⟩
      simpa [t,List.mem_filter] using h
  obtain ⟨a,ha⟩ := h (finiteFormula t) (finiteFormula_below k t)
  exact ⟨a,fun y => (ha y).trans ((finiteFormula_sat m t y).trans (ht y))⟩

/-- Replacing a higher relation does not change any earlier axiom. -/
theorem AtLevel.congr {m m' : Membership A} {k : Nat} (hk : 2 ≤ k)
    (h : ∀ i, 1 ≤ i → i ≤ k → m' i = m i) (T : AtLevel m k) : AtLevel m' k := by
  have h1 := h k (by omega) le_rfl
  have h0 := h (k-1) (by omega) (by omega)
  have hU : ∀ a, U m' k a ↔ U m k a := by
    intro a
    simp [U,h0,h1]
  have hS : ∀ (p : Formula A), p.belowLevel k → ∀ a, p.sat m' a ↔ p.sat m a := by
    intro p hp a
    apply Formula.eval_congr (n := k) (p := p) (e := fun _ => a) (hp := hp)
    intro i hi hik x y
    rw [h i hi (by omega)]
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · simpa [Ext,h1] using T.ext
  · intro p hp
    obtain ⟨a,ha⟩ := T.comp p hp
    refine ⟨a,?_⟩
    intro y
    rw [h1]
    exact (ha y).trans (hS p hp y).symm
  · intro p hp hg a ha hn
    apply (hU a).mpr
    apply T.uniformity p hp ((Formula.good_congr hU p).mp hg) a
    · intro y
      have hh := ha y
      rw [h1] at hh
      exact hh.trans (hS p hp y)
    · simpa [h1] using hn
  · simpa [UVAt,U,h0,h1] using T.uv
  · simpa [UPAt,U,Rep,Sub,h0,h1] using T.up
  · simpa [UCAt,U,h0,h1] using T.uc

theorem induction_congr {m m' : Membership A} (h : m' 1 = m 1)
    (T : IndL1 m) : IndL1 m' := by
  have hn : ∀ a, NatObj m' a ↔ NatObj m a := by
    intro a
    simp [NatObj,Ord,Trans,Sub,Zero,Succ,h]
  have hz : ∀ a, Zero m' a ↔ Zero m a := by intro a; simp [Zero,h]
  have hsucc : ∀ a b, Succ m' a b ↔ Succ m a b := by intro a b; simp [Succ,h]
  intro p hp z hz' hbase hstep a ha
  have hs : ∀ b, p.sat m' b ↔ p.sat m b := by
    intro b
    apply Formula.eval_congr (n := 2) (p := p) (e := fun _ => b) (hp := hp)
    intro i hi hi2 x y
    have he : i = 1 := by omega
    subst i
    rw [h]
  apply (hs a).mpr
  apply T p hp z ((hz z).mp hz') ((hs z).mp hbase) _ a ((hn a).mp ha)
  intro b c hb hbc hpb
  exact (hs c).mp (hstep b c ((hn b).mpr hb) ((hsucc b c).mpr hbc) ((hs b).mpr hpb))

/-- No full-language induction or standardness is imposed on later stages. -/
structure FiniteStage (d : Nat) where
  A : Type
  inhabited : Nonempty A
  enum : Enumeration A
  m : Membership A
  ext1 : Ext m 1
  levels : ∀ n, 2 ≤ n → n ≤ d → AtLevel m n
  finiteSets : ∀ n, 1 ≤ n → n ≤ d → FiniteRepAt m n
  universal : ∃ v, ∀ x, m 1 x v
  induction : IndL1 m

/-- The elementary enlargement is the model-theoretic construction.
    It supplies a possibly different countable carrier of the old depth,
    with the finite-image properties in EnlargementData for its next level. -/
structure StepInput (d : Nat) where
  previous : FiniteStage d
  small : Set previous.A
  enlargement : EnlargementData previous.m (d+1) small

/-- Everything after obtaining the elementary enlargement is handled here. -/
theorem advance {d : Nat} (hd : 1 ≤ d) (I : StepInput d) : Nonempty (FiniteStage (d+1)) := by
  classical
  let S := I.previous
  have hdn : 2 ≤ d+1 := by omega
  let F := frame_of_enlargement S.m (d+1) hdn I.small I.enlargement
  obtain ⟨m',hbelow,hnew⟩ := extend_at_level S.m (d+1) hdn (finitePool S.m (d+1) I.small) F
  have h1 := hbelow 1 (by omega)
  refine ⟨{ A := S.A
            inhabited := S.inhabited
            enum := S.enum
            m := m'
            ext1 := ?_
            levels := ?_
            finiteSets := ?_
            universal := ?_
            induction := induction_congr h1 S.induction }⟩
  · simpa [Ext,h1] using S.ext1
  · intro n hn hnd
    by_cases he : n = d+1
    · subst n
      exact hnew
    · have hle : n ≤ d := by omega
      exact AtLevel.congr hn (fun i _ hi => hbelow i (by omega)) (S.levels n hn hle)
  · intro n hn hnd
    by_cases he : n = d+1
    · subst n
      exact finiteRep_of_comp hnew.comp
    · have hle : n ≤ d := by omega
      simpa [FiniteRepAt,Rep,hbelow n (by omega)] using S.finiteSets n hn hle
  · simpa [h1] using S.universal

/-- Interfaces for the construction, proved in later modules. -/
def BaseObligation : Prop := Nonempty (FiniteStage 1)
def EnlargementObligation : Prop :=
  ∀ d, 1 ≤ d → FiniteStage d → Nonempty (StepInput d)
def LimitObligation : Prop :=
  (∀ d, 1 ≤ d → Nonempty (FiniteStage d)) → ModelExists

theorem finite_models_conditional (base : BaseObligation) (enlarge : EnlargementObligation) :
    ∀ d, 1 ≤ d → Nonempty (FiniteStage d) := by
  intro d hd
  induction d with
  | zero => omega
  | succ d ih =>
    by_cases he : d = 0
    · subst d
      exact base
    · have h : 1 ≤ d := by omega
      obtain ⟨S⟩ := ih h
      obtain ⟨I⟩ := enlarge d h S
      exact advance h I

/-- Reusable conditional assembly lemma. -/
theorem model_exists_conditional (base : BaseObligation) (enlarge : EnlargementObligation)
    (limit : LimitObligation) : ModelExists :=
  limit (finite_models_conditional base enlarge)

end MLEST
