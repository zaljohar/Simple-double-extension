import DESTUVPairing.Language
import Mathlib.SetTheory.ZFC.VonNeumann

set_option autoImplicit false
set_option maxHeartbeats 0

namespace DESTUVPairing.TaggedHierarchy

open Order
open scoped ZFSet Ordinal

universe u

abbrev atom : ZFSet.{u} := ∅
abbrev marker : ZFSet.{u} := {atom}

def Good (x : ZFSet.{u}) : Prop :=
  x.Hereditarily (fun y => y = atom ∨ y = marker ∨ marker ∈ y) ∧ x ≠ marker

theorem atom_ne_marker : (atom : ZFSet.{u}) ≠ marker := by
  intro h
  have hm : (atom : ZFSet.{u}) ∈ marker := by simp
  rw [← h] at hm
  exact ZFSet.notMem_empty _ hm

theorem marker_hereditary :
    (marker : ZFSet.{u}).Hereditarily (fun y => y = atom ∨ y = marker ∨ marker ∈ y) := by
  refine ZFSet.hereditarily_iff.mpr ⟨Or.inr (Or.inl rfl), ?_⟩
  intro y hy
  obtain rfl := ZFSet.mem_singleton.mp hy
  exact ZFSet.hereditarily_iff.mpr ⟨Or.inl rfl, by simp⟩

theorem good_atom : Good (atom : ZFSet.{u}) :=
  ⟨ZFSet.hereditarily_iff.mpr ⟨Or.inl rfl, by simp⟩, atom_ne_marker⟩

theorem marker_mem_of_good {x : ZFSet.{u}} (hx : Good x) (h : x ≠ atom) :
    marker ∈ x := by
  rcases hx.1.self with e | e | hm
  · exact (h e).elim
  · exact (hx.2 e).elim
  · exact hm

theorem good_mem {x y : ZFSet.{u}} (hx : Good x) (hy : y ∈ x) (hm : y ≠ marker) :
    Good y :=
  ⟨hx.1.mem hy, hm⟩

def code (s : ZFSet.{u}) : ZFSet.{u} := insert marker s

theorem code_ne_atom (s : ZFSet.{u}) : code s ≠ atom := by
  intro h
  have hm : (marker : ZFSet.{u}) ∈ code s := ZFSet.mem_insert _ _
  rw [h] at hm
  exact ZFSet.notMem_empty _ hm

theorem good_code (s : ZFSet.{u}) (hs : ∀ y ∈ s, Good y) : Good (code s) := by
  refine ⟨ZFSet.hereditarily_iff.mpr ⟨Or.inr (Or.inr (ZFSet.mem_insert _ _)), ?_⟩, ?_⟩
  · intro y hy
    rcases ZFSet.mem_insert_iff.mp hy with rfl | hy
    · exact marker_hereditary
    · exact (hs y hy).1
  · intro h
    have hm : (marker : ZFSet.{u}) ∈ code s := ZFSet.mem_insert _ _
    rw [h] at hm
    exact ZFSet.mem_irrefl marker hm

def membership (a b : ZFSet.{u}) : Prop := b = atom ∨ a ∈ b

theorem mem_code {a s : ZFSet.{u}} (ha : Good a) :
    membership a (code s) ↔ a ∈ s := by
  unfold membership
  rw [or_iff_right (code_ne_atom s)]
  simp [code, ZFSet.mem_insert_iff, ha.2]

def Stage (b : Ordinal.{u}) := {x : ZFSet.{u} // Good x ∧ x.rank < b}

instance (b : Ordinal.{u}) : Small.{u} (Stage b) :=
  small_of_injective (f := fun x : Stage b =>
    (⟨x.val, ZFSet.mem_vonNeumann.mpr x.property.2⟩ : ↥(V_ b)))
    (fun _ _ h => Subtype.ext (congrArg (fun z : ↥(V_ b) => z.val) h))

def mem {b : Ordinal.{u}} (a c : Stage b) : Prop := membership a.val c.val

def universal (b : Ordinal.{u}) (hb : 0 < b) : Stage b :=
  ⟨atom, good_atom, by simpa using hb⟩

theorem mem_universal {b : Ordinal.{u}} (hb : 0 < b) (x : Stage b) :
    mem x (universal b hb) :=
  Or.inl rfl

theorem extensionality {b : Ordinal.{u}} (x y : Stage b)
    (h : ∀ z, mem z x ↔ mem z y) : x = y := by
  classical
  by_cases hx : x.val = atom
  · have hy : y.val = atom :=
      (h y).mp (Or.inl hx) |>.resolve_right (ZFSet.mem_irrefl _)
    exact Subtype.ext (hx.trans hy.symm)
  · have hy : y.val ≠ atom := fun hy => (h x).mpr (Or.inl hy) |>.elim hx (ZFSet.mem_irrefl _)
    apply Subtype.ext
    apply ZFSet.ext
    intro z
    by_cases hm : z = marker
    · subst z
      exact iff_of_true (marker_mem_of_good x.property.1 hx) (marker_mem_of_good y.property.1 hy)
    · constructor
      · intro hz
        let z' : Stage b :=
          ⟨z, good_mem x.property.1 hz hm, (ZFSet.rank_lt_of_mem hz).trans x.property.2⟩
        exact ((h z').mp (Or.inr hz)).resolve_left hy
      · intro hz
        let z' : Stage b :=
          ⟨z, good_mem y.property.1 hz hm, (ZFSet.rank_lt_of_mem hz).trans y.property.2⟩
        exact ((h z').mpr (Or.inr hz)).resolve_left hx

theorem rank_subset {b : Ordinal.{u}} {x y : Stage b}
    (_hx : x.val ≠ atom) (hy : y.val ≠ atom) (h : Sub mem x y) :
    x.val.rank ≤ y.val.rank := by
  apply ZFSet.rank_mono
  intro z hz
  by_cases hm : z = marker
  · subst z
    exact marker_mem_of_good y.property.1 hy
  · let z' : Stage b :=
      ⟨z, good_mem x.property.1 hz hm, (ZFSet.rank_lt_of_mem hz).trans x.property.2⟩
    exact (h z' (Or.inr hz)).resolve_left hy

/-- Bounded separation works for every predicate on the stage. -/
theorem bounded_rep {b : Ordinal.{u}} (hb : IsSuccPrelimit b) (hb₂ : 2 < b)
    (S : Set (Stage b)) (t : Ordinal.{u}) (ht : t < b)
    (h : ∀ x ∈ S, x.val.rank ≤ t) :
    ∃ a : Stage b, E mem a = S ∧ a.val ≠ atom ∧ a.val.rank ≤ max 2 (t + 1) := by
  let s := (V_ (t + 1)).sep fun z => ∃ x ∈ S, x.val = z
  have hs : ∀ z ∈ s, Good z := by
    intro z hz
    obtain ⟨x, _, rfl⟩ := (ZFSet.mem_sep.mp hz).2
    exact x.property.1
  have hRank : (code s).rank ≤ max 2 (t + 1) := by
    rw [code, ZFSet.rank_insert]
    have hmm : succ (marker : ZFSet.{u}).rank = 2 := by
      simp [one_add_one_eq_two]
    exact max_le_max (le_of_eq hmm) (ZFSet.subset_vonNeumann.mp ZFSet.sep_subset)
  let a : Stage b := ⟨code s, good_code s hs, hRank.trans_lt (max_lt hb₂ (hb.succ_lt ht))⟩
  refine ⟨a, ?_, code_ne_atom s, hRank⟩
  ext x
  change membership x.val (code s) ↔ x ∈ S
  rw [mem_code x.property.1, ZFSet.mem_sep]
  refine ⟨?_, fun hx => ⟨ZFSet.mem_vonNeumann.mpr (lt_add_one_iff.mpr (h x hx)), x, hx, rfl⟩⟩
  rintro ⟨_, y, hy, he⟩
  rwa [← Subtype.ext he]

/-- Codes for all objects below a rank give a cofinal supply of ordinary objects. -/
noncomputable def tower (o : Ordinal.{u}) : ZFSet.{u} :=
  code ((V_ o).sep Good)

theorem good_tower (o : Ordinal.{u}) : Good (tower o) :=
  good_code _ fun _ hz => (ZFSet.mem_sep.mp hz).2

theorem rank_code (s : ZFSet.{u}) : (code s).rank = max 2 s.rank := by
  rw [code, ZFSet.rank_insert]
  simp [one_add_one_eq_two]

theorem rank_tower (o : Ordinal.{u}) : (tower o).rank = max 2 o := by
  refine (wellFounded_lt : WellFounded ((· < ·) : Ordinal.{u} → Ordinal.{u} → Prop)).induction (C := fun a => (tower a).rank = max 2 a) o ?_
  intro o ih
  apply le_antisymm
  · rw [tower, rank_code]
    exact max_le_max le_rfl (ZFSet.subset_vonNeumann.mp ZFSet.sep_subset)
  · apply max_le
    · rw [tower, rank_code]
      exact le_max_left _ _
    · by_cases h : o ≤ 2
      · rw [tower, rank_code]
        exact h.trans (le_max_left _ _)
      · apply le_of_forall_lt
        intro a ha
        have hm : tower a ∈ tower o := by
          apply ZFSet.mem_insert_of_mem
          exact ZFSet.mem_sep.mpr
            ⟨ZFSet.mem_vonNeumann.mpr (by
            rw [ih a ha]
            exact max_lt (lt_of_not_ge h) ha),
              good_tower a⟩
        exact (le_max_right _ _).trans_lt (ih a ha ▸ ZFSet.rank_lt_of_mem hm)

noncomputable def numeral : Nat → ZFSet.{u}
  | 0 => code ∅
  | n + 1 => insert (numeral n) (numeral n)

theorem numeral_ne_atom (n : Nat) : (numeral n : ZFSet.{u}) ≠ atom := by
  cases n with
  | zero => exact code_ne_atom ∅
  | succ n =>
    intro h
    have hm : numeral n ∈ (numeral (n + 1) : ZFSet.{u}) := ZFSet.mem_insert _ _
    rw [h] at hm
    exact ZFSet.notMem_empty _ hm

theorem good_numeral (n : Nat) : Good (numeral n : ZFSet.{u}) := by
  induction n with
  | zero => exact good_code ∅ (by simp)
  | succ n ih =>
    change Good (insert (numeral n) (numeral n))
    have hm := marker_mem_of_good ih (numeral_ne_atom n)
    have hm' : (marker : ZFSet.{u}) ∈ insert (numeral n) (numeral n) :=
      ZFSet.mem_insert_of_mem _ hm
    refine ⟨ZFSet.hereditarily_iff.mpr ⟨Or.inr (Or.inr hm'), ?_⟩, ?_⟩
    · intro y hy
      rcases ZFSet.mem_insert_iff.mp hy with h | h
      · rw [h]; exact ih.1
      · exact ih.1.mem h
    · intro h
      rw [h] at hm'
      exact ZFSet.mem_irrefl _ hm'

theorem rank_numeral_lt (n : Nat) : (numeral n : ZFSet.{u}).rank < Ordinal.omega0 := by
  induction n with
  | zero =>
    change (code (∅ : ZFSet.{u})).rank < _
    rw [rank_code, ZFSet.rank_empty, max_eq_left (by simp)]
    exact Ordinal.ofNat_lt_omega0 2
  | succ n ih =>
    change (insert (numeral n) (numeral n)).rank < _
    rw [ZFSet.rank_insert]
    exact max_lt (Ordinal.isSuccLimit_omega0.isSuccPrelimit.succ_lt ih) ih

noncomputable def natural (b : Ordinal.{u}) (hb : Ordinal.omega0 < b) (n : Nat) : Stage b :=
  ⟨numeral n, good_numeral n, (rank_numeral_lt n).trans hb⟩

theorem stage_zero {b : Ordinal.{u}} (hb : Ordinal.omega0 < b) :
    Zero mem (natural b hb 0) := by
  intro x
  change ¬ membership x.val (code ∅)
  rw [mem_code x.property.1]
  exact ZFSet.notMem_empty _

theorem stage_succ {b : Ordinal.{u}} (hb : Ordinal.omega0 < b) (n : Nat) :
    Succ mem (natural b hb n) (natural b hb (n + 1)) := by
  intro x
  change membership x.val (numeral (n + 1)) ↔ membership x.val (numeral n) ∨ x = natural b hb n
  simp only [membership, numeral_ne_atom, false_or]
  change x.val ∈ insert (numeral n) (numeral n) ↔ x.val ∈ numeral n ∨ x = natural b hb n
  rw [ZFSet.mem_insert_iff, or_comm]
  exact or_congr_right ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩

noncomputable def omegaCode : ZFSet.{u} := code (ZFSet.range numeral)

theorem good_omegaCode : Good (omegaCode : ZFSet.{u}) :=
  good_code _ (fun _ hz => by obtain ⟨n, rfl⟩ := ZFSet.mem_range.mp hz; exact good_numeral n)

theorem rank_omegaCode_le : (omegaCode : ZFSet.{u}).rank ≤ Ordinal.omega0 := by
  rw [omegaCode, rank_code, ZFSet.rank_range]
  exact max_le (Ordinal.ofNat_lt_omega0 2).le (Ordinal.iSup_le fun n =>
    (Ordinal.isSuccLimit_omega0.isSuccPrelimit.succ_lt (rank_numeral_lt n)).le)

noncomputable def omegaObject (b : Ordinal.{u}) (hb : Ordinal.omega0 < b) : Stage b :=
  ⟨omegaCode, good_omegaCode, rank_omegaCode_le.trans_lt hb⟩

theorem stage_omega {b : Ordinal.{u}} (hb : Ordinal.omega0 < b) (x : Stage b) :
    mem x (omegaObject b hb) ↔ ∃ n, natural b hb n = x := by
  change membership x.val (code (ZFSet.range numeral)) ↔ _
  rw [mem_code x.property.1, ZFSet.mem_range]
  exact exists_congr fun _ => ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩

end DESTUVPairing.TaggedHierarchy
