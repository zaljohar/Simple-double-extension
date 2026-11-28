import DEST.HCDefinitions
import Mathlib.Logic.Small.List

set_option autoImplicit false
set_option maxHeartbeats 0
namespace DESTHC

/-- Each HC object has a pointed membership relation coded on the naturals.
This establishes smallness of the entire carrier in the ambient ZFSet
universe, not just existence of a larger Lean type. -/
structure PointedCode (a : Carrier) where
  T : Set A
  root : a.val ∈ T
  trans : ∀ x ∈ T, ∀ y : A, y ∈ x → y ∈ T
  idx : T → ℕ
  inj : Function.Injective idx

noncomputable def pointed (a : Carrier) : PointedCode a := by
  classical
  have ha : ∃ T : Set A, T.Countable ∧ a.val ∈ T ∧
      ∀ x ∈ T, ∀ y : A, y ∈ x → y ∈ T := a.property
  let T := Classical.choose ha
  have h := Classical.choose_spec ha
  letI : Countable ↥T := h.1
  let ex := Countable.exists_injective_nat ↥T
  exact ⟨T,h.2.1,h.2.2,Classical.choose ex,Classical.choose_spec ex⟩

def edges {a : Carrier} (c : PointedCode a) : Set (ℕ × ℕ) :=
  {p | ∃ x y : c.T, c.idx x = p.1 ∧ c.idx y = p.2 ∧ x.val ∈ y.val}

noncomputable def HCcode (a : Carrier) : ℕ × Set (ℕ × ℕ) :=
  ((pointed a).idx ⟨a.val,(pointed a).root⟩,edges (pointed a))

theorem code_injective : Function.Injective HCcode := by
  classical
  intro a b h
  let c := pointed a
  let d := pointed b
  have hr : edges c = edges d := congrArg Prod.snd h
  have hroot : c.idx ⟨a.val,c.root⟩ = d.idx ⟨b.val,d.root⟩ := congrArg Prod.fst h
  have main (z : A) : ∀ x : c.T, x.val = z → ∀ y : d.T,
      c.idx x = d.idx y → x.val = y.val := by
    refine ZFSet.mem_wf.induction
      (C := fun z : A => ∀ x : c.T, x.val = z → ∀ y : d.T,
        c.idx x = d.idx y → x.val = y.val) z ?_
    intro z ih x hx y hxy
    apply ZFSet.ext
    intro v
    constructor
    · intro hv
      let t : c.T := ⟨v,c.trans x.val x.property v hv⟩
      have he : (c.idx t,c.idx x) ∈ edges c := ⟨t,x,rfl,rfl,hv⟩
      rw [hr] at he
      obtain ⟨t',y',ht',hy',hm⟩ := he
      have yy : y' = y := d.inj (hy'.trans hxy)
      have hvz : v ∈ z := hx ▸ hv
      have hv' : v = t'.val := ih v hvz t rfl t' ht'.symm
      rw [yy] at hm
      exact hv'.symm ▸ hm
    · intro hv
      let t : d.T := ⟨v,d.trans y.val y.property v hv⟩
      have he : (d.idx t,d.idx y) ∈ edges d := ⟨t,y,rfl,rfl,hv⟩
      rw [← hr] at he
      obtain ⟨t',x',ht',hx',hm⟩ := he
      have xx : x' = x := c.inj (hx'.trans hxy.symm)
      rw [xx] at hm
      have hvz : t'.val ∈ z := hx ▸ hm
      have hv' : t'.val = v := ih t'.val hvz t' rfl t ht'
      exact hv' ▸ hm
  exact Subtype.ext (main a.val ⟨a.val,c.root⟩ rfl ⟨b.val,d.root⟩ hroot)

noncomputable instance carrierSmall : Small.{0} Carrier := small_of_injective code_injective

/-- The actual ZF set H_{omega_1}. -/
noncomputable def Hset : A := ZFSet.range (fun x : Carrier => x.val)

theorem mem_Hset (x : A) : x ∈ Hset ↔ x ∈ H := by
  change x ∈ ZFSet.range (fun x : Carrier => x.val) ↔ _
  rw [ZFSet.mem_range]
  constructor
  · rintro ⟨y,rfl⟩; exact y.property
  · intro hx; exact ⟨⟨x,hx⟩,rfl⟩

theorem Hset_not_H : Hset ∉ H := by
  intro h
  exact ZFSet.mem_irrefl Hset ((mem_Hset Hset).mpr h)

/-- Translate a subset of the carrier into an ordinary ZF set by Separation. -/
noncomputable def extensionSet (S : Set Carrier) : A :=
  ZFSet.sep (fun a => ∃ x : Carrier, x.val = a ∧ x ∈ S) Hset

theorem mem_extensionSet (S : Set Carrier) (x : Carrier) :
    x.val ∈ extensionSet S ↔ x ∈ S := by
  rw [extensionSet,ZFSet.mem_sep]
  constructor
  · rintro ⟨_,y,hy,hS⟩; exact (Subtype.ext hy : y = x) ▸ hS
  · intro hx; exact ⟨(mem_Hset _).mpr x.property,x,rfl,hx⟩

/-- U is an ordinary HC set in the ambient universe. -/
noncomputable def Uset : A := extensionSet U

theorem Uset_H : Uset ∈ H := by
  obtain ⟨a,ha⟩ := U_represented
  have he : Uset = a.val := by
    apply ZFSet.ext
    intro x
    constructor
    · intro hx
      have hx' : x ∈ ZFSet.sep (fun a => ∃ y : Carrier, y.val = a ∧ y ∈ U) Hset := hx
      have hH : x ∈ H := (mem_Hset x).mp ((ZFSet.mem_sep.mp hx').1)
      let y : Carrier := ⟨x,hH⟩
      have hU := (mem_extensionSet U y).mp hx
      have hm : y ∈ firstExt a := ha.symm ▸ hU
      exact hm
    · intro hx
      let y : Carrier := ⟨x,H_trans a.property hx⟩
      have hm : y ∈ firstExt a := hx
      exact (mem_extensionSet U y).mpr (ha ▸ hm)
  rw [he]; exact a.property

/-- The reservoir is also an ordinary set, obtained by collecting the
extensions of the small type of formula/finite-parameter codes. -/
noncomputable def Dset : A :=
  ZFSet.range (fun t : DEST.Formula × List Carrier => extensionSet (extn t.1 t.2))

theorem mem_Dset (e : A) : e ∈ Dset ↔ ∃ S : Set Carrier, S ∈ D ∧ extensionSet S = e := by
  change e ∈ ZFSet.range (fun t : DEST.Formula × List Carrier => extensionSet (extn t.1 t.2)) ↔ _
  rw [ZFSet.mem_range]
  constructor
  · rintro ⟨t,ht⟩; exact ⟨extn t.1 t.2,⟨t,rfl⟩,ht⟩
  · rintro ⟨S,⟨t,rfl⟩,h⟩; exact ⟨t,h⟩

end DESTHC
