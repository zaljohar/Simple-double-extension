import MLEST.Assembly

namespace MLEST
namespace Base

abbrev B := Nat ⊕ Nat

def numeral (k : Nat) : B := Sum.inl k
def v : B := Sum.inr 0
def w : B := Sum.inr 1

def initial (k : Nat) : Set B := {x | ∃ i, i < k ∧ numeral i = x}
def N : Set B := Set.range numeral

theorem numeral_inj : Function.Injective numeral := by
  intro a b h
  exact Sum.inl.inj h

@[simp] theorem num_mem (i k : Nat) : numeral i ∈ initial k ↔ i < k := by
  constructor
  · rintro ⟨j,hj,hji⟩
    exact numeral_inj hji ▸ hj
  · intro h
    exact ⟨i,h,rfl⟩

theorem initial_inj : Function.Injective initial := by
  intro a b h
  by_contra hn
  rcases lt_or_gt_of_ne hn with hab | hba
  · have hb : numeral a ∈ initial b := (num_mem a b).mpr hab
    rw [← h] at hb
    exact (Nat.lt_irrefl a) ((num_mem a a).mp hb)
  · have ha : numeral b ∈ initial a := (num_mem b a).mpr hba
    rw [h] at ha
    exact (Nat.lt_irrefl b) ((num_mem b b).mp ha)

theorem initial_finite (k : Nat) : Covered (initial k) := by
  refine ⟨(List.range k).map numeral,?_⟩
  intro x hx
  obtain ⟨i,hi,rfl⟩ := hx
  exact List.mem_map.mpr ⟨i,List.mem_range.mpr hi,rfl⟩

theorem natFresh : Fresh (fun _ : Nat => True) := by
  intro l
  have h : ∃ k : Nat, ∀ i ∈ l, i < k := by
    induction l with
    | nil => exact ⟨0,by simp⟩
    | cons a l ih =>
      obtain ⟨k,hk⟩ := ih
      refine ⟨max (a+1) k,?_⟩
      intro i hi
      rcases List.mem_cons.mp hi with rfl | hi
      · exact lt_of_lt_of_le (Nat.lt_succ_self i) (le_max_left _ _)
      · exact lt_of_lt_of_le (hk i hi) (le_max_right _ _)
  obtain ⟨k,hk⟩ := h
  exact ⟨k,trivial,fun hm => (Nat.lt_irrefl k) (hk k hm)⟩

theorem N_not_finite : ¬ Covered N := by
  rintro ⟨l,hl⟩
  obtain ⟨i,_,_,hi⟩ := fresh_avoid_image numeral_inj natFresh [] l
  exact hi (hl (numeral i) ⟨i,rfl⟩)

theorem univ_not_finite : ¬ Covered (Set.univ : Set B) := by
  rintro ⟨l,hl⟩
  exact N_not_finite ⟨l,fun x _ => hl x (by trivial)⟩

theorem N_ne_univ : N ≠ (Set.univ : Set B) := by
  intro he
  have hv : v ∈ (Set.univ : Set B) := by trivial
  rw [← he] at hv
  obtain ⟨i,hi⟩ := hv
  cases hi

/-- Enumeration from an injection into Nat, including the empty case. -/
noncomputable def enumerationOfCountable (X : Type) [Countable X] : Enumeration X := by
  classical
  let f : X → Nat := Classical.choose (Countable.exists_injective_nat X)
  have hf : Function.Injective f := Classical.choose_spec (Countable.exists_injective_nat X)
  let g : Nat → Option X := fun n =>
    if h : ∃ x, f x = n then some (Classical.choose h) else none
  refine ⟨g,?_⟩
  intro x
  let h : ∃ y, f y = f x := ⟨x,rfl⟩
  refine ⟨f x,?_⟩
  have hx : Classical.choose h = x := hf (Classical.choose_spec h)
  simp [g,h,hx]

abbrev Rest := {s : Set B // Covered s ∧ ∀ k, s ≠ initial k}

def fromList (l : List B) : Set B := {x | x ∈ l}

theorem finite_from_list {s : Set B} (hs : Covered s) : ∃ l, fromList l = s := by
  classical
  obtain ⟨l,hl⟩ := hs
  let t := l.filter (fun x => decide (x ∈ s))
  refine ⟨t,?_⟩
  ext x
  change x ∈ t ↔ x ∈ s
  constructor
  · intro hx
    have h : x ∈ l ∧ x ∈ s := by simpa [t,List.mem_filter] using hx
    exact h.2
  · intro hx
    have h : x ∈ l ∧ x ∈ s := ⟨hl x hx,hx⟩
    simpa [t,List.mem_filter] using h

noncomputable def restEnum : Enumeration Rest := by
  let e := (enumerationOfCountable (List B)).restrict
    (fun l => ∀ k, fromList l ≠ initial k)
  let f : {l : List B // ∀ k, fromList l ≠ initial k} → Rest := fun l =>
    ⟨fromList l.val,⟨l.val,fun _ h => h⟩,l.property⟩
  apply e.image f
  intro s
  obtain ⟨l,hl⟩ := finite_from_list s.property.1
  have h : ∀ k, fromList l ≠ initial k := fun k he => s.property.2 k (hl.symm.trans he)
  exact ⟨⟨l,h⟩,Subtype.ext hl⟩

def restSingleton (k : Nat) : Rest :=
  ⟨{Sum.inr (k+2)},covered_singleton _,by
    intro i he
    have h : Sum.inr (k+2) ∈ ({Sum.inr (k+2)} : Set B) := by simp
    rw [he] at h
    obtain ⟨j,_,hj⟩ := h
    cases hj⟩

theorem restSingleton_inj : Function.Injective restSingleton := by
  intro i j h
  have he := congrArg Subtype.val h
  have hm : Sum.inr (i+2) ∈ ({Sum.inr (i+2)} : Set B) := by simp
  change ({Sum.inr (i+2)} : Set B) = {Sum.inr (j+2)} at he
  rw [he] at hm
  have hh : (Sum.inr (i+2) : B) = Sum.inr (j+2) := by simpa using hm
  have hn := Sum.inr.inj hh
  omega

theorem restFresh : Fresh (fun _ : Rest => True) := by
  intro l
  obtain ⟨k,_,_,hk⟩ := fresh_avoid_image restSingleton_inj natFresh [] l
  exact ⟨restSingleton k,trivial,hk⟩

theorem rest_bij : ∃ f : Nat → Rest, Function.Bijective f := by
  obtain ⟨f,hf,_⟩ := matching_exists (fun (_ : Nat) (_ : Rest) => True)
    (fun _ => restFresh) (fun _ => natFresh) (enumerationOfCountable Nat) restEnum
  exact ⟨f,hf⟩

def E (f : Nat → Rest) : B → Set B
  | Sum.inl k => initial k
  | Sum.inr 0 => Set.univ
  | Sum.inr 1 => N
  | Sum.inr (k+2) => (f k).val

theorem E_inj {f : Nat → Rest} (hf : Function.Injective f) : Function.Injective (E f) := by
  intro a b h
  cases a with
  | inl i =>
    cases b with
    | inl j => exact congrArg Sum.inl (initial_inj h)
    | inr j =>
      cases j with
      | zero => exact False.elim (univ_not_finite ((congrArg Covered h).mp (initial_finite i)))
      | succ j =>
        cases j with
        | zero => exact False.elim (N_not_finite ((congrArg Covered h).mp (initial_finite i)))
        | succ j => exact False.elim ((f j).property.2 i h.symm)
  | inr i =>
    cases b with
    | inl j =>
      cases i with
      | zero => exact False.elim (univ_not_finite ((congrArg Covered h.symm).mp (initial_finite j)))
      | succ i =>
        cases i with
        | zero => exact False.elim (N_not_finite ((congrArg Covered h.symm).mp (initial_finite j)))
        | succ i => exact False.elim ((f i).property.2 j h)
    | inr j =>
      cases i with
      | zero =>
        cases j with
        | zero => rfl
        | succ j =>
          cases j with
          | zero => exact False.elim (N_ne_univ h.symm)
          | succ j => exact False.elim (univ_not_finite ((congrArg Covered h.symm).mp ((f j).property.1)))
      | succ i =>
        cases i with
        | zero =>
          cases j with
          | zero => exact False.elim (N_ne_univ h)
          | succ j =>
            cases j with
            | zero => rfl
            | succ j => exact False.elim (N_not_finite ((congrArg Covered h.symm).mp ((f j).property.1)))
        | succ i =>
          cases j with
          | zero => exact False.elim (univ_not_finite ((congrArg Covered h).mp ((f i).property.1)))
          | succ j =>
            cases j with
            | zero => exact False.elim (N_not_finite ((congrArg Covered h).mp ((f i).property.1)))
            | succ j =>
              have hh : f i = f j := Subtype.ext h
              have hn := hf hh
              subst j
              rfl

theorem E_finite_rep {f : Nat → Rest} (hf : Function.Surjective f)
    (s : Set B) (hs : Covered s) : ∃ a, E f a = s := by
  classical
  by_cases h : ∃ k, s = initial k
  · obtain ⟨k,hk⟩ := h
    exact ⟨numeral k,hk.symm⟩
  · let t : Rest := ⟨s,hs,fun k he => h ⟨k,he⟩⟩
    obtain ⟨k,hk⟩ := hf t
    exact ⟨Sum.inr (k+2),congrArg Subtype.val hk⟩

def m (f : Nat → Rest) : Membership B := fun _ x y => x ∈ E f y

@[simp] theorem num_relation (f : Nat → Rest) (i k : Nat) :
    m f 1 (numeral i) (numeral k) ↔ i < k := num_mem i k

theorem member_num {f : Nat → Rest} {x : B} {k : Nat} :
    m f 1 x (numeral k) → ∃ i, i < k ∧ numeral i = x := fun h => h

theorem num_zero (f : Nat → Rest) : Zero (m f) (numeral 0) := by
  intro x hx
  obtain ⟨i,hi,_⟩ := member_num hx
  omega

theorem num_succ (f : Nat → Rest) (k : Nat) : Succ (m f) (numeral k) (numeral (k+1)) := by
  intro x
  constructor
  · intro hx
    obtain ⟨i,hi,he⟩ := member_num hx
    by_cases h : i = k
    · exact Or.inr (he.symm.trans (congrArg numeral h))
    · exact Or.inl ⟨i,by omega,he⟩
  · rintro (hx | rfl)
    · obtain ⟨i,hi,he⟩ := member_num hx
      exact ⟨i,by omega,he⟩
    · exact ⟨k,by omega,rfl⟩

theorem num_trans (f : Nat → Rest) (k : Nat) : Trans (m f) (numeral k) := by
  intro x y hxy hy
  obtain ⟨j,hj,rfl⟩ := member_num hy
  obtain ⟨i,hi,he⟩ := member_num hxy
  exact ⟨i,lt_trans hi hj,he⟩

theorem num_ord (f : Nat → Rest) (k : Nat) : Ord (m f) (numeral k) := by
  refine ⟨num_trans f k,?_,?_,?_,?_⟩
  · intro x hx
    obtain ⟨i,_,rfl⟩ := member_num hx
    exact num_trans f i
  · intro x hx hxx
    obtain ⟨i,_,rfl⟩ := member_num hx
    exact Nat.lt_irrefl i ((num_relation f i i).mp hxx)
  · intro x y hx hy
    obtain ⟨i,_,rfl⟩ := member_num hx
    obtain ⟨j,_,rfl⟩ := member_num hy
    rcases lt_trichotomy i j with hij | he | hji
    · exact Or.inr (Or.inl ((num_relation f i j).mpr hij))
    · exact Or.inl (congrArg numeral he)
    · exact Or.inr (Or.inr ((num_relation f j i).mpr hji))
  · intro s hs hnon
    classical
    have he : ∃ i, m f 1 (numeral i) s := by
      obtain ⟨x,hx⟩ := hnon
      obtain ⟨i,_,rfl⟩ := member_num (hs x hx)
      exact ⟨i,hx⟩
    let i := Nat.find he
    have hi : m f 1 (numeral i) s := Nat.find_spec he
    refine ⟨numeral i,hi,?_⟩
    intro y hy hyn
    obtain ⟨j,hj,rfl⟩ := member_num hyn
    have hle : i ≤ j := Nat.find_min' he hy
    omega

theorem num_nat (f : Nat → Rest) (k : Nat) : NatObj (m f) (numeral k) := by
  have hz : ∀ j, Zero (m f) (numeral j) ∨ ∃ b, Succ (m f) b (numeral j) := by
    intro j
    cases j with
    | zero => exact Or.inl (num_zero f)
    | succ j => exact Or.inr ⟨numeral j,num_succ f j⟩
  refine ⟨num_ord f k,hz k,?_⟩
  intro x hx
  obtain ⟨i,_,rfl⟩ := member_num hx
  exact hz i

/-- Membership in a finite ordinal preserves the finite-ordinal formula. -/
theorem nat_member {m : Membership B} {a b : B} (ha : NatObj m a) (hb : m 1 b a) : NatObj m b := by
  have ht : ∀ x, m 1 x b → m 1 x a := fun x hx => ha.1.1 x b hx hb
  refine ⟨⟨ha.1.2.1 b hb,?_,?_,?_,?_⟩,ha.2.2 b hb,?_⟩
  · intro x hx
    exact ha.1.2.1 x (ht x hx)
  · intro x hx
    exact ha.1.2.2.1 x (ht x hx)
  · intro x y hx hy
    exact ha.1.2.2.2.1 x y (ht x hx) (ht y hy)
  · intro s hs hnon
    exact ha.1.2.2.2.2 s (fun x hx => ht x (hs x hx)) hnon
  · intro x hx
    exact ha.2.2 x (ht x hx)

theorem zero_unique {f : Nat → Rest} (hf : Function.Injective f) {a : B}
    (ha : Zero (m f) a) : a = numeral 0 := by
  apply E_inj hf
  ext x
  exact iff_of_false (ha x) (num_zero f x)

theorem succ_unique {f : Nat → Rest} (hf : Function.Injective f) {a : B} {k : Nat}
    (ha : Succ (m f) (numeral k) a) : a = numeral (k+1) := by
  apply E_inj hf
  ext x
  exact (ha x).trans ((num_succ f k x).symm)

/-- Induction on the external size of a finite extension. -/
theorem finite_nat_complete {f : Nat → Rest} (hf : Function.Injective f) (n : Nat) :
    ∀ (s : Finset B), s.card ≤ n → ∀ a, NatObj (m f) a →
      (∀ x, m f 1 x a → x ∈ s) → ∃ k, numeral k = a := by
  classical
  induction n with
  | zero =>
    intro s hs a ha hcover
    have hzero : Zero (m f) a := by
      intro x hx
      have hmem := hcover x hx
      have hcard : 0 < s.card := Finset.card_pos.mpr ⟨x,hmem⟩
      omega
    exact ⟨0,(zero_unique hf hzero).symm⟩
  | succ n ih =>
    intro s hs a ha hcover
    rcases ha.2.1 with hz | ⟨b,hb⟩
    · exact ⟨0,(zero_unique hf hz).symm⟩
    · have hba : m f 1 b a := (hb b).mpr (Or.inr rfl)
      have hbs : b ∈ s := hcover b hba
      have hbn := nat_member ha hba
      have hnot : ¬ m f 1 b b := ha.1.2.2.1 b hba
      have hcard : (s.erase b).card < s.card := Finset.card_erase_lt_of_mem hbs
      have hc : (s.erase b).card ≤ n := by omega
      have hsub : ∀ x, m f 1 x b → x ∈ s.erase b := by
        intro x hx
        apply Finset.mem_erase.mpr
        refine ⟨?_,hcover x ((hb x).mpr (Or.inl hx))⟩
        intro he
        exact hnot (he ▸ hx)
      obtain ⟨k,hk⟩ := ih (s.erase b) hc b hbn hsub
      rw [← hk] at hb
      exact ⟨k+1,(succ_unique hf hb).symm⟩

theorem v_not_nat (f : Nat → Rest) : ¬ NatObj (m f) v := by
  intro h
  have hv : m f 1 v v := by trivial
  exact h.1.2.2.1 v hv hv

theorem w_not_nat (f : Nat → Rest) : ¬ NatObj (m f) w := by
  intro h
  rcases h.2.1 with hz | ⟨b,hb⟩
  · exact hz (numeral 0) ⟨0,rfl⟩
  · have hmem : m f 1 b w := (hb b).mpr (Or.inr rfl)
    obtain ⟨k,rfl⟩ := hmem
    have hn : m f 1 (numeral (k+1)) w := ⟨k+1,rfl⟩
    rcases (hb (numeral (k+1))).mp hn with hlt | he
    · have hh := (num_relation f (k+1) k).mp hlt
      omega
    · have hh := numeral_inj he
      omega

theorem nat_complete {f : Nat → Rest} (hf : Function.Injective f) {a : B}
    (ha : NatObj (m f) a) : ∃ k, numeral k = a := by
  classical
  have hfinite : Covered (E f a) := by
    cases a with
    | inl k => exact initial_finite k
    | inr k =>
      cases k with
      | zero => exact False.elim (v_not_nat f ha)
      | succ k =>
        cases k with
        | zero => exact False.elim (w_not_nat f ha)
        | succ k => exact (f k).property.1
  obtain ⟨l,hl⟩ := hfinite
  exact finite_nat_complete hf l.toFinset.card l.toFinset le_rfl a ha
    (fun x hx => List.mem_toFinset.mpr (hl x hx))

theorem base_induction {f : Nat → Rest} (hf : Function.Injective f) : IndL1 (m f) := by
  intro p _ z hz h0 hs a ha
  have he := zero_unique hf hz
  have hnum : ∀ k, p.sat (m f) (numeral k) := by
    intro k
    induction k with
    | zero => simpa [he] using h0
    | succ k ih => exact hs (numeral k) (numeral (k+1)) (num_nat f k) (num_succ f k) ih
  obtain ⟨k,rfl⟩ := nat_complete hf ha
  exact hnum k

/-- Intended discharge of the initial-stage obligation; uncompiled. -/
theorem base_exists : BaseObligation := by
  obtain ⟨f,hf⟩ := rest_bij
  refine ⟨{ A := B
            inhabited := ⟨v⟩
            enum := enumerationOfCountable B
            m := m f
            ext1 := ?_
            levels := ?_
            finiteSets := ?_
            universal := ⟨v,fun _ => trivial⟩
            induction := base_induction hf.1 }⟩
  · intro a b h
    apply E_inj hf.1
    ext x
    exact h x
  · intro n hn hle
    omega
  · intro n hn hle s hs
    obtain ⟨a,ha⟩ := E_finite_rep hf.2 s hs
    exact ⟨a,fun y => by change y ∈ E f a ↔ y ∈ s; rw [ha]⟩

end Base
end MLEST
