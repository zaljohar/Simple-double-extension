import DESTUVPairing.RankSelection
import Mathlib.ModelTheory.Skolem
import Mathlib.ModelTheory.Ultraproducts

set_option autoImplicit false
set_option maxHeartbeats 0

namespace DESTUVPairing.RankSelection

open Filter FirstOrder FirstOrder.Language

universe u v w

variable {I : Type v} {R : Type u} {A : Type w} [LinearOrder R] [WellFoundedLT R]
variable {L : Language.{0, 0}} [L.Structure A] [Nonempty A]
variable (s : Setup I R A) (initial : State s)

local notation "Ground" => (fun _ : I => A)
local notation "U" => filter s initial
local notation "P" => Filter.Product (U : Filter I) Ground

noncomputable def selectedCarrier : Set P :=
  (fun f : I → A => (f : P)) '' Sections s initial

omit [Nonempty A] in
theorem selectedCarrier_countable : (selectedCarrier s initial).Countable :=
  (sections_countable s initial).image _

/-- Realization of the selected ground functions as a substructure of the ultraproduct. -/
noncomputable def selectedSubstructure
    (ops : ∀ n (f : L.Functions n), ∃ k, ∀ x : Fin n → A,
      s.operation k (List.ofFn x) = Structure.funMap f x) :
    L.Substructure P where
  carrier := selectedCarrier s initial
  fun_mem {n} f x hx := by
    have hrep (i : Fin n) : ∃ w ∈ Sections s initial, (w : P) = x i := hx i
    choose w hw he using hrep
    obtain ⟨k, hk⟩ := ops n f
    have hfun :
        (fun i => Structure.funMap f (fun j => w j i)) ∈ Sections s initial := by
      have hs := sections_closed s initial k (List.ofFn w) (by
        intro z hz
        obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hz
        exact hw j)
      convert hs using 1
      funext i
      rw [List.map_ofFn]
      exact (hk (fun j => w j i)).symm
    refine ⟨_, hfun, ?_⟩
    exact (Ultraproduct.funMap_cast (M := Ground) (u := U) f w).symm.trans
      (congrArg (Structure.funMap f) (funext he))

/-- Closing the selected sections under the coordinatewise Skolem functions
    makes the selected substructure elementary in the ultraproduct. -/
theorem selected_isElementary
    (ops : ∀ n (f : L.Functions n), ∃ k, ∀ x : Fin n → A,
      s.operation k (List.ofFn x) = Structure.funMap f x)
    (skolem : ∀ n (φ : L.BoundedFormula Empty (n + 1)), ∃ k, ∀ x : Fin n → A,
      s.operation k (List.ofFn x) =
        Classical.epsilon (fun a => φ.Realize default (Fin.snoc x a))) :
    (selectedSubstructure s initial ops).IsElementary := by
  classical
  apply (selectedSubstructure s initial ops).isElementary_of_exists
  intro n φ x a ha
  have hrep (j : Fin n) : ∃ w ∈ Sections s initial, (w : P) = (x j).val :=
    (x j).property
  choose w hw he using hrep
  have ha' : ∃ g : I → A, (g : P) = a := Quotient.exists_rep a
  obtain ⟨g, rfl⟩ := ha'
  let z (i : I) : A := Classical.epsilon (fun a => φ.Realize default (Fin.snoc (fun j => w j i) a))
  obtain ⟨k, hk⟩ := skolem n φ
  have hz : z ∈ Sections s initial := by
    have hs := sections_closed s initial k (List.ofFn w) (by
      intro f hf
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hf
      exact hw j)
    convert hs using 1
    funext i
    rw [List.map_ofFn]
    exact (hk (fun j => w j i)).symm
  refine ⟨⟨(z : P), z, hz, rfl⟩, ?_⟩
  have point_snoc (f : I → A) :
      Fin.snoc (Subtype.val ∘ x) (f : P) =
        fun j => (((Fin.snoc w f : Fin (n + 1) → I → A) j) : P) := by
    funext j
    refine Fin.lastCases ?_ (fun k => ?_) j
    · simp only [@Fin.snoc_last n (fun _ => I → A)]
      exact @Fin.snoc_last n (fun _ => P) (f : P) (Subtype.val ∘ x)
    · simp only [@Fin.snoc_castSucc n (fun _ => I → A)]
      exact Eq.trans (α := P) (@Fin.snoc_castSucc n (fun _ => P)
        (f : P) (Subtype.val ∘ x) k) (he k).symm
  have section_snoc (f : I → A) (i : I) :
      (fun j => (Fin.snoc w f : Fin (n + 1) → I → A) j i) = Fin.snoc (fun j => w j i) (f i) := by
    funext j
    refine Fin.lastCases ?_ (fun k => ?_) j <;> simp
  have hreal (f : I → A) :
      φ.Realize default (Fin.snoc (Subtype.val ∘ x) (f : P)) ↔
        ∀ᶠ i in U, φ.Realize default (Fin.snoc (fun j => w j i) (f i)) := by
    refine (Iff.of_eq (congrArg (φ.Realize (M := P) default) (point_snoc f))).trans ?_
    have ht := Ultraproduct.boundedFormula_realize_cast
      (M := Ground) (u := U) φ (fun i : Empty => i.elim) (Fin.snoc w f)
    have hp : (fun i : Empty => ((i.elim : I → A) : P)) = default := Subsingleton.elim _ _
    have ha (i : I) : (fun j : Empty => (j.elim : I → A) i) = default := Subsingleton.elim _ _
    have hLeft : φ.Realize default (fun j => ((Fin.snoc w f : Fin (n + 1) → I → A) j : P)) ↔
        φ.Realize (fun i : Empty => ((i.elim : I → A) : P))
          (fun j => ((Fin.snoc w f : Fin (n + 1) → I → A) j : P)) :=
      Iff.of_eq (congrArg (fun val : Empty → P =>
        φ.Realize val (fun j => ((Fin.snoc w f : Fin (n + 1) → I → A) j : P))) hp.symm)
    apply hLeft.trans (ht.trans ?_)
    apply eventually_congr
    exact Eventually.of_forall fun i =>
      Iff.of_eq (congrArg₂ (fun (v : Empty → A) (xs : Fin (n + 1) → A) => φ.Realize v xs)
        (ha i) (section_snoc f i))
  apply (hreal z).mpr
  exact ((hreal g).mp ha).mono fun i hi =>
    Classical.epsilon_spec (p := fun a => φ.Realize default (Fin.snoc (fun j => w j i) a)) ⟨g i, hi⟩

end DESTUVPairing.RankSelection
