import MLEST.Countability
import Mathlib.ModelTheory.Ultraproducts
import Mathlib.Order.Filter.Ultrafilter.Basic

noncomputable section

namespace MLEST.Reference
open FirstOrder FirstOrder.Language Filter
open scoped Filter

noncomputable abbrev UF : Ultrafilter Nat := Filter.hyperfilter Nat
abbrev Product (A : Nat → Type) := (↑UF : Filter Nat).Product A
abbrev Power (A : Type) := Product (fun _ => A)

noncomputable def representative {A : Nat → Type} (x : Product A) : (i : Nat) → A i :=
  Quotient.out x

def mk {A : Nat → Type} (x : (i : Nat) → A i) : Product A := @Quotient.mk' _ (Filter.productSetoid (↑UF : Filter Nat) A) x

@[simp] theorem mk_representative {A : Nat → Type} (x : Product A) : mk (representative x) = x := by
  exact Quotient.out_eq x

@[simp] theorem mk_eq {A : Nat → Type} (x y : (i : Nat) → A i) :
    mk x = mk y ↔ ∀ᶠ i in (↑UF : Filter Nat), x i = y i := by
  change Quotient.mk (Filter.productSetoid (↑UF : Filter Nat) A) x = Quotient.mk _ y ↔ _
  exact Quotient.eq

theorem eventual_tail (k : Nat) : ∀ᶠ i in (↑UF : Filter Nat), k ≤ i :=
  Nat.hyperfilter_le_atTop (Filter.eventually_ge_atTop k)

-- Łoś's theorem for any parameter valuation, using quotient representatives.
theorem product_valid {A : Nat → Type} [∀ i, Nonempty (A i)] [∀ i, L.Structure (A i)]
    {α : Type} (p : L.Formula α)
    (h : ∀ᶠ i in (↑UF : Filter Nat), ∀ w : α → A i, p.Realize w)
    (w : α → Product A) : p.Realize w := by
  have hw : (fun a => mk (representative (w a))) = w := by funext a; simp
  rw [← hw]
  apply (Ultraproduct.realize_formula_cast (u := UF) p (fun a => representative (w a))).mpr
  exact h.mono (fun i hi => hi _)

def diagonal {A : Type} (a : A) : Power A := mk (fun _ => a)

theorem diagonal_inj {A : Type} : Function.Injective (@diagonal A) := by
  intro a b h
  have h' : ∀ᶠ _ : Nat in (↑UF : Filter Nat), a = b := (mk_eq _ _).mp h
  obtain ⟨_,he⟩ := h'.exists
  exact he

noncomputable def diagonalEmbedding (A : Type) [Nonempty A] [L.Structure A] :
    L.ElementaryEmbedding A (Power A) where
  toFun := diagonal
  map_formula' _ p w := by
    change p.Realize (fun a => mk (fun _ : Nat => w a)) ↔ p.Realize w
    refine (Ultraproduct.realize_formula_cast (u := UF) p (fun a _ => w a)).trans ?_
    exact ⟨fun h => by obtain ⟨_,hh⟩ := h.exists; exact hh,fun h => Filter.Eventually.of_forall (fun _ => h)⟩

-- Uniform finite conjunction in a filter.
theorem eventual_all_lt {P : Nat → Nat → Prop} (k : Nat)
    (h : ∀ j < k, ∀ᶠ i in (↑UF : Filter Nat), P j i) :
    ∀ᶠ i in (↑UF : Filter Nat), ∀ j < k, P j i := by
  induction k with
  | zero => exact Filter.Eventually.of_forall (by omega)
  | succ k ih =>
    filter_upwards [ih (fun j hj => h j (by omega)),h k (by omega)] with i hi hk
    intro j hj
    by_cases he : j = k
    · simpa [he] using hk
    · exact hi j (by omega)

-- A unary realization with one replaceable free variable. The formula may
-- have arbitrary other parameters, including nonconstant ultrapower points.
def HoldsAt {A α : Type} [L.Structure A] (p : L.Formula α) (w : α → A) (j : α) (a : A) : Prop :=
  p.Realize (overwrite w j a)

theorem holds_cast {A α : Type} [Nonempty A] [L.Structure A]
    (p : L.Formula α) (w : α → Power A) (j : α) (x : Nat → A) :
    HoldsAt p w j (mk x) ↔
      ∀ᶠ i in (↑UF : Filter Nat), HoldsAt p (fun a => representative (w a) i) j (x i) := by
  classical
  let q : α → Nat → A := overwrite (fun a => representative (w a)) j x
  have hq : (fun a => mk (q a)) = overwrite w j (mk x) := by
    funext a; by_cases ha : a = j <;> simp [q,overwrite,ha]
  unfold HoldsAt
  rw [← hq]
  refine (Ultraproduct.realize_formula_cast (u := UF) p q).trans ?_
  have hw (i : Nat) : (fun a => q a i) = overwrite (fun a => representative (w a) i) j (x i) := by
    funext a; by_cases ha : a = j <;> simp [q,overwrite,ha]
  simp only [hw]

-- Countable avoidance in a nonprincipal ultrapower. This is a direct
-- diagonal argument, not an assumption of saturation.
theorem ultrapower_avoid {A α : Type} [Nonempty A] [L.Structure A]
    (p : L.Formula α) (w : α → Power A) (j : α)
    (h : Fresh (HoldsAt p w j)) (c : Nat → Power A) :
    ∃ z, HoldsAt p w j z ∧ ∀ k, z ≠ c k := by
  classical
  have hz : ∀ k : Nat, ∃ z, HoldsAt p w j z ∧ ∀ t < k, z ≠ c t := by
    intro k
    obtain ⟨z,hz,hn⟩ := h ((List.range k).map c)
    exact ⟨z,hz,fun t ht he => hn (List.mem_map.mpr ⟨t,List.mem_range.mpr ht,he.symm⟩)⟩
  choose z hzs hzn using hz
  let G : Nat → Nat → Prop := fun k i =>
    HoldsAt p (fun a => representative (w a) i) j (representative (z k) i) ∧
      ∀ t < k, representative (z k) i ≠ representative (c t) i
  have heG (k : Nat) : ∀ᶠ i in (↑UF : Filter Nat), G k i := by
    have hp := (holds_cast p w j (representative (z k))).mp (by simpa using hzs k)
    have hneq : ∀ t < k, ∀ᶠ i in (↑UF : Filter Nat), representative (z k) i ≠ representative (c t) i := by
      intro t ht
      apply Ultrafilter.eventually_not.mpr
      intro he
      apply hzn k t ht
      simpa using (mk_eq (representative (z k)) (representative (c t))).mpr he
    filter_upwards [hp,eventual_all_lt k hneq] with i hi hn
    exact ⟨hi,hn⟩
  let ks (i : Nat) : Finset Nat := (Finset.range (i+1)).filter (fun k => G k i)
  let a : A := Classical.choice inferInstance
  let x : Nat → A := fun i => if hi : (ks i).Nonempty then
    representative (z ((ks i).max' hi)) i else a
  have hlarge (k : Nat) : ∀ᶠ i in (↑UF : Filter Nat), k ∈ ks i := by
    filter_upwards [eventual_tail k,heG k] with i hi hg
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),hg⟩
  refine ⟨mk x, (holds_cast p w j x).mpr ?_,?_⟩
  · filter_upwards [hlarge 0] with i hi
    have hn : (ks i).Nonempty := ⟨0,hi⟩
    have hm := Finset.mem_filter.mp (Finset.max'_mem (ks i) hn)
    simpa [x,hn] using hm.2.1
  · intro t he
    have hEq := (mk_eq x (representative (c t))).mp (by simpa using he)
    have hNe : ∀ᶠ i in (↑UF : Filter Nat), x i ≠ representative (c t) i := by
      filter_upwards [hlarge (t+1)] with i hi
      have hn : (ks i).Nonempty := ⟨t+1,hi⟩
      have hle : t+1 ≤ (ks i).max' hn := Finset.le_max' (ks i) _ hi
      have hm := Finset.mem_filter.mp (Finset.max'_mem (ks i) hn)
      simpa [x,hn] using hm.2.2 t (by omega)
    obtain ⟨i,hi,hn⟩ := (hEq.and hNe).exists
    exact hn hi

-- The countable diagonal is marked by the auxiliary binary symbol 0.
-- The marker is an external predicate, NOT a new object-theory axiom.
def marked {A : Type} (m : Membership (Power A)) : Membership (Power A) :=
  fun n x y => if n = 0 then x ∈ Set.range (@diagonal A) else m n x y

theorem core_congr {A : Type} {m m' : Membership A} {d : Nat}
    (h : ∀ i, 1 ≤ i → m' i = m i) (C : Core m d) : Core m' d := by
  refine ⟨?_,?_,?_,?_,induction_congr (h 1 le_rfl) C.induction⟩
  · simpa [Ext,h 1 le_rfl] using C.ext1
  · intro n hn hd
    exact AtLevel.congr hn (fun i hi _ => h i hi) (C.levels n hn hd)
  · intro n hn hd
    simpa [FiniteRepAt,Rep,h n hn] using C.finiteSets n hn hd
  · simpa [h 1 le_rfl] using C.universal

theorem finite_not_covered_infinite {A : Type} (h : ¬ Covered (Set.univ : Set A)) : Infinite A := by
  apply not_finite_iff_infinite.mp
  intro hf
  letI : Finite A := hf
  letI : Fintype A := Fintype.ofFinite A
  exact h ⟨Finset.univ.toList,fun x _ => by simp⟩

-- We will use a countable elementary substructure of the marked ultrapower.
-- The diagonal is included, and the marker allows outside witnesses to be
-- pulled back by elementarity. This avoids iterating elementary diagrams.
end MLEST.Reference
