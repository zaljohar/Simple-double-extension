import MLEST.Ultrapower

noncomputable section

namespace MLEST.Reference
open FirstOrder FirstOrder.Language

@[simp] theorem map_comp {A B C : Type} (f : A → B) (g : B → C) (p : MLEST.Formula A) :
    mapFormula g (mapFormula f p) = mapFormula (g ∘ f) p := by
  have ht : ∀ t : MLEST.Term A, mapTerm g (mapTerm f t) = mapTerm (g ∘ f) t := by
    intro t; cases t <;> rfl
  induction p <;> simp_all [mapFormula,ht]

theorem map_fixed {A : Type} (f : A → A) (p : MLEST.Formula A)
    (h : p.good (fun x => f x = x)) : mapFormula f p = p := by
  have ht : ∀ t : MLEST.Term A, t.good (fun x => f x = x) → mapTerm f t = t := by
    intro t ht; cases t <;> simp_all [mapTerm,MLEST.Term.good]
  induction p <;> simp_all [mapFormula,MLEST.Formula.good,ht]

@[simp] theorem map_finite {A B : Type} (f : A → B) (l : List A) :
    mapFormula f (finiteFormula l) = finiteFormula (l.map f) := by
  induction l <;> simp_all [finiteFormula,mapFormula,mapTerm]

-- Transport of the original syntax along genuine elementary maps.
theorem elem_sat {A B : Type} [L.Structure A] [L.Structure B]
    (f : L.ElementaryEmbedding A B) (p : MLEST.Formula A) (a : A) :
    (mapFormula f p).sat (membershipOf B) (f a) ↔ p.sat (membershipOf A) a := by
  let w : A ⊕ Nat → A := Sum.elim id (fun _ => a)
  have hw : w ∘ prm = id := rfl
  have hf : (f ∘ w) ∘ prm = f := rfl
  have hwa : w (v 0) = a := rfl
  simpa only [unary_realize, hw, hf, map_id, Function.comp_apply, hwa] using
    f.map_formula (unary p 0) w

theorem elem_all_sat {A B : Type} [Nonempty A] [L.Structure A] [L.Structure B]
    (f : L.ElementaryEmbedding A B) (p : MLEST.Formula A) :
    (∀ a, (mapFormula f p).sat (membershipOf B) a) ↔ ∀ a, p.sat (membershipOf A) a := by
  let w : A ⊕ Nat → A := ownVal
  have hw : w ∘ prm = id := ownVal_prm
  have hf : (f ∘ w) ∘ prm = f := rfl
  simpa only [aQ, allF_realize, unary_realize, overwrite_prm, overwrite_v,
    ↓reduceIte, eq_self, hw, hf, map_id] using f.map_formula (aQ 0 (unary p 0)) w

theorem elem_exists_sat {A B : Type} [Nonempty A] [L.Structure A] [L.Structure B]
    (f : L.ElementaryEmbedding A B) (p : MLEST.Formula A) :
    (∃ a, (mapFormula f p).sat (membershipOf B) a) ↔ ∃ a, p.sat (membershipOf A) a := by
  let w : A ⊕ Nat → A := ownVal
  have hw : w ∘ prm = id := ownVal_prm
  have hf : (f ∘ w) ∘ prm = f := rfl
  simpa only [eQ, exF_realize, unary_realize, overwrite_prm, overwrite_v,
    ↓reduceIte, eq_self, hw, hf, map_id] using f.map_formula (eQ 0 (unary p 0)) w

-- A generic elementary copy, with the exact preservation required in the
-- positive language. These fields are constructed below, not assumptions
-- of the final endpoint.
structure Copy {A B : Type} (m : Membership A) (m' : Membership B) (n : Nat) where
  f : A → B
  inj : Function.Injective f
  sat : ∀ p : MLEST.Formula A, p.belowLevel n → ∀ a,
    (mapFormula f p).sat m' (f a) ↔ p.sat m a
  all : ∀ p : MLEST.Formula A, p.belowLevel n →
    (∀ a, p.sat m a) → ∀ b, (mapFormula f p).sat m' b

theorem Copy.finiteProtected {A B : Type} [Nonempty A] {m : Membership A} {m' : Membership B}
    {n : Nat} (C : Copy m m' n) (s : Set B) (hs : Covered s)
    (hp : Protected m' n (Set.range C.f) s) : s ⊆ Set.range C.f := by
  classical
  obtain ⟨p,hbelow,hgood,he⟩ := hp
  let r : B → A := fun b => if h : b ∈ Set.range C.f then Classical.choose h else Classical.choice inferInstance
  have hr : ∀ b ∈ Set.range C.f, C.f (r b) = b := by
    intro b hb
    simp only [r,dif_pos hb]
    exact Classical.choose_spec hb
  let q := mapFormula r p
  have hq : mapFormula C.f q = p := by
    unfold q
    rw [map_comp]
    apply map_fixed
    exact (Formula.good_mono (fun b hb => hr b hb) p hgood)
  have hbq : q.belowLevel n := (map_below _ _ _).mpr hbelow
  obtain ⟨l,hl⟩ := hs
  obtain ⟨xs,hxs⟩ := preimage_list C.inj l
  let t := xs.filter (fun x => decide (q.sat m x))
  have ht : ∀ x, q.sat m x ↔ x ∈ t := by
    intro x
    constructor
    · intro hx
      have hfx : C.f x ∈ s := (he _).mp (by rw [← hq]; exact (C.sat q hbq x).mpr hx)
      simp [t,hxs x (hl _ hfx),hx]
    · intro hx
      have hx' : x ∈ xs ∧ q.sat m x := by simpa [t,List.mem_filter] using hx
      exact hx'.2
  let b := MLEST.Formula.iff q (finiteFormula t)
  have hb : b.belowLevel n := ⟨hbq,finiteFormula_below n t⟩
  have hall : ∀ x, b.sat m x := fun x => (ht x).trans (finiteFormula_sat m t x).symm
  have hbig := C.all b hb hall
  intro y hy
  have hh : p.sat m' y ↔ y ∈ t.map C.f := by
    have h' := hbig y
    change (mapFormula C.f q).sat m' y ↔ (mapFormula C.f (finiteFormula t)).sat m' y at h'
    rw [hq,map_finite,finiteFormula_sat] at h'
    exact h'
  obtain ⟨a,_,ha⟩ := List.mem_map.mp (hh.mp ((he y).mpr hy))
  exact ⟨a,ha⟩

theorem Copy.finiteRep {A B : Type} {m : Membership A} {m' : Membership B} {n : Nat}
    (hn : 2 ≤ n) (C : Copy m m' n) (H : FiniteRepAt m (n-1))
    (s : Set B) (hs : Covered s) (hsub : s ⊆ Set.range C.f) :
    ∃ a ∈ Set.range C.f, oldMap m' n a = s := by
  classical
  obtain ⟨l,hl⟩ := hs
  obtain ⟨xs,hxs⟩ := preimage_list C.inj l
  let s₀ : Set A := {x | C.f x ∈ s}
  have hc : Covered s₀ := ⟨xs,fun x hx => hxs x (hl _ hx)⟩
  obtain ⟨a,ha⟩ := H s₀ hc
  let t := xs.filter (fun x => decide (C.f x ∈ s))
  have ht : ∀ x, C.f x ∈ s ↔ x ∈ t := by
    intro x
    constructor
    · intro hx; simp [t,hxs x (hl _ hx),hx]
    · intro hx
      have hx' : x ∈ xs ∧ C.f x ∈ s := by simpa [t,List.mem_filter] using hx
      exact hx'.2
  let p : MLEST.Formula A := .iff (.mem (n-1) (.var 0) (.par a)) (finiteFormula t)
  have hp : p.belowLevel n := ⟨⟨by omega,by omega⟩,finiteFormula_below n t⟩
  have hall : ∀ x, p.sat m x := fun x => (ha x).trans ((ht x).trans (finiteFormula_sat m t x).symm)
  refine ⟨C.f a,⟨a,rfl⟩,?_⟩
  ext y
  have hh := C.all p hp hall y
  change m' (n-1) y (C.f a) ↔ (mapFormula C.f (finiteFormula t)).sat m' y at hh
  rw [map_finite,finiteFormula_sat] at hh
  apply hh.trans
  constructor
  · intro hy
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hy
    exact (ht x).mpr hx
  · intro hy
    obtain ⟨x,rfl⟩ := hsub hy
    exact List.mem_map.mpr ⟨x,(ht x).mp hy,rfl⟩

theorem common_universal {A : Type} {m : Membership A} {d : Nat} (C : Core m d)
    (v : A) (hv : ∀ x, m 1 x v) : ∀ k, 1 ≤ k → k ≤ d → ∀ x, m k x v := by
  intro k
  induction k with
  | zero => omega
  | succ k ih =>
    intro hk hkd
    by_cases he : k = 0
    · simpa [he] using hv
    have hk' : 1 ≤ k := by omega
    have hprev := ih hk' (by omega)
    obtain ⟨w,hw,hu⟩ := (C.levels (k+1) (by omega) hkd).uv
    have hext : Ext m k := by
      by_cases h : k = 1
      · simpa [h] using C.ext1
      · exact (C.levels k (by omega) (by omega)).ext
    have heq : w = v := hext _ _ (fun y => ⟨fun _ => hprev y,fun _ => by simpa using hw y⟩)
    subst w
    exact fun x => (hu x).mp (by simpa using hprev x)

end MLEST.Reference
