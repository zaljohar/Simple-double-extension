import DEST.Original
import DEST.OriginalClosedSpecification
import DEST.HCMatching

set_option autoImplicit false
set_option maxHeartbeats 0

namespace DESTHC
open DESTReference
abbrev A := DEST.A

noncomputable def vn : ℕ → A
  | 0 => ∅
  | n+1 => insert (vn n) (vn n)

noncomputable def omegaSet : A := ZFSet.range vn

/-- Countable collections of ambient sets are actual ZF sets. -/
theorem countable_represented (S : Set A) (h : S.Countable) :
    ∃ a : A, ∀ y : A, y ∈ a ↔ y ∈ S := by
  classical
  by_cases hs : S.Nonempty
  · obtain ⟨f,hf⟩ := h.exists_eq_range hs
    refine ⟨ZFSet.range f,?_⟩
    intro y
    rw [hf,ZFSet.mem_range] <;> rfl
  · refine ⟨∅,?_⟩
    intro y
    constructor
    · intro hy; exact (ZFSet.notMem_empty y hy).elim
    · intro hy; exact (hs ⟨y,hy⟩).elim

/-- H_{omega_1}: a set is HC iff it belongs to a countable transitive
collection of ambient ZF sets. The collection is expressed as a Lean Set. -/
def H : Set A := {x | ∃ T : Set A, T.Countable ∧ x ∈ T ∧
  ∀ a ∈ T, ∀ b : A, b ∈ a → b ∈ T}

abbrev Carrier := ↥H

theorem H_trans {a b : A} (ha : a ∈ H) (hb : b ∈ a) : b ∈ H := by
  obtain ⟨T,hT,ha,ht⟩ := ha
  exact ⟨T,hT,ht a ha b hb,ht⟩

/-- Assembly of a countable family of HC sets into one HC set. -/
theorem H_assemble {a : A} (hc : ({x : A | x ∈ a} : Set A).Countable)
    (hh : ∀ b : A, b ∈ a → b ∈ H) : a ∈ H := by
  classical
  let I := {b : A // b ∈ a}
  letI : Countable I := hc
  have hw (b : I) := hh b.val b.property
  let T (b : I) : Set A := Classical.choose (hw b)
  have hT (b : I) := Classical.choose_spec (hw b)
  let W : Set A := ⋃ b : I, T b
  have hW : W.Countable := Set.countable_iUnion (fun b => (hT b).1)
  refine ⟨insert a W,hW.insert a,by simp,?_⟩
  intro x hx y hy
  rcases Set.mem_insert_iff.mp hx with rfl | hx
  · exact Or.inr (Set.mem_iUnion.mpr ⟨⟨y,hy⟩,(hT ⟨y,hy⟩).2.1⟩)
  · obtain ⟨b,hb⟩ := Set.mem_iUnion.mp hx
    exact Or.inr (Set.mem_iUnion.mpr ⟨b,(hT b).2.2 x hb y hy⟩)

theorem vn_H (n : ℕ) : vn n ∈ H := by
  induction n with
  | zero =>
    apply H_assemble
    · simpa [vn] using (Set.countable_empty : (∅ : Set A).Countable)
    · intro b hb; exact (ZFSet.notMem_empty b hb).elim
  | succ n ih =>
    obtain ⟨T,hT,hn,ht⟩ := ih
    refine ⟨insert (vn (n+1)) T,hT.insert _,by simp,?_⟩
    intro a ha b hb
    rcases Set.mem_insert_iff.mp ha with rfl | ha
    · change b ∈ insert (vn n) (vn n) at hb
      rcases ZFSet.mem_insert_iff.mp hb with rfl | hb
      · exact Or.inr hn
      · exact Or.inr (ht _ hn _ hb)
    · exact Or.inr (ht a ha b hb)

theorem omega_H : omegaSet ∈ H := by
  apply H_assemble
  · have he : ({x : A | x ∈ omegaSet} : Set A) = Set.range vn := by
      ext x; exact ZFSet.mem_range
    rw [he]; exact Set.countable_range _
  · intro b hb
    obtain ⟨n,rfl⟩ := ZFSet.mem_range.mp hb
    exact vn_H n

noncomputable def numeral (n : ℕ) : Carrier := ⟨vn n,vn_H n⟩
noncomputable def omegaObj : Carrier := ⟨omegaSet,omega_H⟩
instance : Nonempty Carrier := ⟨numeral 0⟩

def mem₁ (x a : Carrier) : Prop := x.val ∈ a.val
def firstExt (a : Carrier) : Set Carrier := {x | mem₁ x a}

theorem firstExt_injective : Function.Injective firstExt := by
  intro a b h
  apply Subtype.ext
  apply ZFSet.ext
  intro x
  constructor
  · intro hx
    let y : Carrier := ⟨x,H_trans a.property hx⟩
    have hy : y ∈ firstExt a := hx
    rw [h] at hy
    exact hy
  · intro hx
    let y : Carrier := ⟨x,H_trans b.property hx⟩
    have hy : y ∈ firstExt b := hx
    rw [← h] at hy
    exact hy

theorem first_wf : WellFounded mem₁ :=
  InvImage.wf (fun x : Carrier => x.val) ZFSet.mem_wf

theorem first_irrefl (x : Carrier) : ¬ mem₁ x x := ZFSet.mem_irrefl _

/-- The key closure theorem: every countable subset of the whole carrier,
not merely a trace on an elementary substructure, has a representative. -/
theorem countable_ext (S : Set Carrier) (hS : S.Countable) :
    ∃ a : Carrier, firstExt a = S := by
  classical
  let B : Set A := Subtype.val '' S
  have hB : B.Countable := hS.image _
  obtain ⟨a,ha⟩ := countable_represented B hB
  have hha : a ∈ H := by
    apply H_assemble
    · have he : ({x : A | x ∈ a} : Set A) = B := Set.ext ha
      rw [he]; exact hB
    · intro b hb
      obtain ⟨x,_,rfl⟩ := (ha b).mp hb
      exact x.property
  refine ⟨⟨a,hha⟩,?_⟩
  ext x
  change x.val ∈ a ↔ x ∈ S
  rw [ha]
  constructor
  · rintro ⟨y,hy,hxy⟩
    exact (Subtype.ext hxy : y = x) ▸ hy
  · intro hx; exact ⟨x,hx,rfl⟩

theorem H_uncountable : ¬ Countable Carrier := by
  intro hc
  letI : Countable Carrier := hc
  obtain ⟨a,ha⟩ := countable_ext Set.univ Set.countable_univ
  have hm : a ∈ firstExt a := by rw [ha]; exact Set.mem_univ _
  exact first_irrefl a hm

theorem omega_exact (a : Carrier) : mem₁ a omegaObj ↔ ∃ n : ℕ, numeral n = a := by
  change a.val ∈ ZFSet.range vn ↔ _
  rw [ZFSet.mem_range]
  constructor
  · rintro ⟨n,hn⟩; exact ⟨n,Subtype.ext hn⟩
  · rintro ⟨n,hn⟩; exact ⟨n,congrArg Subtype.val hn⟩

theorem numeral_zero (a : Carrier) : ¬ mem₁ a (numeral 0) := ZFSet.notMem_empty a.val

theorem numeral_succ (a : Carrier) (n : ℕ) :
    mem₁ a (numeral (n+1)) ↔ a = numeral n ∨ mem₁ a (numeral n) := by
  change a.val ∈ insert (vn n) (vn n) ↔ _
  rw [ZFSet.mem_insert_iff]
  constructor
  · rintro (h|h)
    · exact Or.inl (Subtype.ext h)
    · exact Or.inr h
  · rintro (h|h)
    · exact Or.inl (congrArg Subtype.val h)
    · exact Or.inr h

theorem omega_inductive : DESTOriginal.InductiveSet mem₁ (numeral 0) omegaObj := by
  refine ⟨(omega_exact _).mpr ⟨0,rfl⟩,?_⟩
  intro a ha
  obtain ⟨n,rfl⟩ := (omega_exact a).mp ha
  exact ⟨numeral (n+1),(omega_exact _).mpr ⟨n+1,rfl⟩,fun y => numeral_succ y n⟩

theorem natural_exact (a : Carrier) :
    DESTOriginal.Natural mem₁ (numeral 0) a ↔ ∃ n : ℕ, numeral n = a := by
  constructor
  · intro h; exact (omega_exact a).mp (h omegaObj omega_inductive)
  · rintro ⟨n,rfl⟩ t ht
    induction n with
    | zero => exact ht.1
    | succ n ih =>
      obtain ⟨s,hs,he⟩ := ht.2 (numeral n) ih
      have h : s = numeral (n+1) := firstExt_injective (Set.ext (fun y =>
        (he y).trans (numeral_succ y n).symm))
      exact h ▸ hs

end DESTHC
