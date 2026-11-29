import DESTUVPairing.RankFrame
import DEST.Matching

set_option autoImplicit false
set_option maxHeartbeats 0
namespace DESTUVPairing
variable {X R : Type} [LinearOrder R] {active : Set Formula}
variable (h : RankFrame X R active)

abbrev Outside := {a : X // a ∉ h.U}
abbrev Free := {S : Set X // Definable h.m S ∧ ¬ Fixed h.m h.U S}

def Allowed (a : Outside h) (S : Free h) : Prop :=
  E h.m a.val ≠ S.val ∧ (Protected h.m h.U active S.val → a.val ∈ S.val)

private theorem fresh (l : List (Outside h)) : ∃ a : Outside h, a ∉ l := by
  obtain ⟨a,ha,hl⟩ := h.outside_fresh (l.map Subtype.val)
  exact ⟨⟨a,ha⟩, fun hm => hl (List.mem_map.mpr ⟨_,hm,rfl⟩)⟩

private theorem E_inj : Function.Injective (E h.m) := fun _ _ e => h.ext1 _ _ e

private def freeSingleton (a : Outside h) : Free h :=
  ⟨{a.val},def_singleton h.m a.val,singleton_free h a.val a.property⟩

private theorem singleton_inj : Function.Injective (fun a : Outside h => ({a.val} : Set X)) := by
  intro a b he
  change ({a.val} : Set X) = {b.val} at he
  apply Subtype.ext
  have hm : a.val ∈ ({b.val} : Set X) := by rw [← he]; simp
  exact Set.mem_singleton_iff.mp hm

private theorem pullback_list {A B : Type} {f : A → B}
    (hf : Function.Injective f) (l : List B) :
    ∃ k : List A, ∀ x, f x ∈ l → x ∈ k := by
  classical
  induction l with
  | nil => exact ⟨[],by simp⟩
  | cons b l ih =>
    obtain ⟨k,hk⟩ := ih
    by_cases e : ∃ x, f x = b
    · obtain ⟨a,ha⟩ := e
      refine ⟨a::k,?_⟩
      intro x hx
      rcases List.mem_cons.mp hx with he | he
      · exact List.mem_cons.mpr (Or.inl (hf (he.trans ha.symm)))
      · exact List.mem_cons.mpr (Or.inr (hk x he))
    · refine ⟨k,?_⟩
      intro x hx
      rcases List.mem_cons.mp hx with he | he
      · exact (e ⟨x,he⟩).elim
      · exact hk x he

theorem left_fresh (a : Outside h) (l : List (Free h)) :
    ∃ S, S ∉ l ∧ Allowed h a S := by
  obtain ⟨k,hk⟩ := pullback_list (singleton_inj h) (E h.m a.val :: l.map Subtype.val)
  obtain ⟨b,hb⟩ := fresh h k
  refine ⟨freeSingleton h b,?_,?_,?_⟩
  · intro hm
    exact hb (hk b (List.mem_cons.mpr (Or.inr (List.mem_map.mpr ⟨freeSingleton h b,hm,rfl⟩))))
  · intro he
    exact hb (hk b (List.mem_cons.mpr (Or.inl he.symm)))
  · intro hp
    exact (singleton_unprotected h b.val b.property hp).elim

theorem right_fresh (S : Free h) (l : List (Outside h)) :
    ∃ a, a ∉ l ∧ Allowed h a S := by
  classical
  by_cases hp : Protected h.m h.U active S.val
  · obtain ⟨a,ha,hl,hm⟩ := protected_fresh h S.val S.property.1 hp S.property.2 (l.map Subtype.val)
    refine ⟨⟨a,ha⟩,fun he => hl (List.mem_map.mpr ⟨_,he,rfl⟩),?_,fun _ => hm⟩
    intro he
    exact ha (h.protected_reflect S.val hp a he)
  · have hi : Function.Injective (fun a : Outside h => E h.m a.val) :=
      fun a b e => Subtype.ext (E_inj h e)
    obtain ⟨k,hk⟩ := pullback_list hi [S.val]
    obtain ⟨a,ha⟩ := fresh h (l ++ k)
    refine ⟨a,fun e => ha (List.mem_append.mpr (Or.inl e)),?_,fun e => (hp e).elim⟩
    intro e
    exact ha (List.mem_append.mpr (Or.inr (hk a (by simpa using e))))

/-- The range is precisely the definable extensions, not arbitrary subsets. -/
theorem extension_assignment : ∃ F : X → Set X,
    Function.Injective F ∧
    (∀ S, Definable h.m S ↔ ∃ a, F a = S) ∧
    (∀ a, F a = E h.m a ↔ a ∈ h.U) ∧
    (∀ a, Protected h.m h.U active (F a) → a ∉ h.U → a ∈ F a) := by
  classical
  let : Countable X := h.countable
  let : Countable (Outside h) := inferInstance
  let : Countable ↥({S : Set X | Definable h.m S} : Set (Set X)) := definable_countable h.m h.v
  let : Countable (Free h) := Function.Injective.countable
    (f := fun s : Free h => (⟨s.val,s.property.1⟩ : ↥({S : Set X | Definable h.m S} : Set (Set X))))
    (fun a b e => Subtype.ext (congrArg (fun s => (s.val : Set X)) e))
  obtain ⟨b,hb,_⟩ := h.outside_fresh []
  let : Nonempty (Outside h) := ⟨⟨b,hb⟩⟩
  let : Nonempty (Free h) := ⟨freeSingleton h ⟨b,hb⟩⟩
  obtain ⟨e,he⟩ := DEST.countable_matching (Allowed h) (left_fresh h) (right_fresh h)
  let F (a : X) : Set X := if hu : a ∈ h.U then E h.m a else (e ⟨a,hu⟩).val
  have pos (a : X) (hu : a ∈ h.U) : F a = E h.m a := by simp [F,hu]
  have neg (a : X) (hu : a ∉ h.U) : F a = (e ⟨a,hu⟩).val := by simp [F,hu]
  refine ⟨F,?_,?_,?_,?_⟩
  · intro a b eq
    by_cases ha : a ∈ h.U <;> by_cases hb' : b ∈ h.U
    · exact E_inj h ((pos a ha).symm.trans (eq.trans (pos b hb')))
    · exact ((e ⟨b,hb'⟩).property.2 ⟨a,ha,((pos a ha).symm.trans eq).trans (neg b hb')⟩).elim
    · exact ((e ⟨a,ha⟩).property.2 ⟨b,hb',((pos b hb').symm.trans eq.symm).trans (neg a ha)⟩).elim
    · have ee : e ⟨a,ha⟩ = e ⟨b,hb'⟩ :=
        Subtype.ext ((neg a ha).symm.trans (eq.trans (neg b hb')))
      exact congrArg Subtype.val (e.injective ee)
  · intro S
    constructor
    · intro hd
      by_cases hf : Fixed h.m h.U S
      · obtain ⟨a,ha,hs⟩ := hf
        exact ⟨a,(pos a ha).trans hs⟩
      · obtain ⟨a,ha⟩ := e.surjective ⟨S,hd,hf⟩
        exact ⟨a.val,(neg a.val a.property).trans (congrArg Subtype.val ha)⟩
    · rintro ⟨a,rfl⟩
      by_cases hu : a ∈ h.U
      · rw [pos a hu]; exact def_extension h.m a
      · rw [neg a hu]; exact (e ⟨a,hu⟩).property.1
  · intro a
    constructor
    · intro eq
      by_contra hu
      exact (he ⟨a,hu⟩).1 (eq.symm.trans (neg a hu))
    · exact pos a
  · intro a hp hu
    rw [neg a hu] at hp ⊢
    exact (he ⟨a,hu⟩).2 hp

/-- Construct second membership on the SAME first carrier. -/
theorem rank_frame_model : ∃ r : X → X → Prop, Fragment active h.m r := by
  classical
  obtain ⟨F,hinj,hrange,hfixed,hprotected⟩ := extension_assignment h
  let r : X → X → Prop := fun x a => x ∈ F a
  have hu (a : X) : Uniform h.m r a ↔ a ∈ h.U := by
    rw [← hfixed a]
    constructor
    · intro ha
      ext x; exact (ha x).symm
    · intro he x
      change x ∈ E h.m a ↔ x ∈ F a
      rw [he]
  refine ⟨r, ?_⟩
  refine ⟨?_,?_,?_,?_,first_pairing h⟩
  · refine ⟨?_,?_,?_,?_,?_⟩
    · intro a b he
      apply h.ext1; ext x; exact he x
    · intro a b he
      apply hinj; ext x; exact he x
    · intro p hp v
      obtain ⟨a,ha⟩ := (hrange (Extension h.m p v)).mp ⟨p,hp,v,rfl⟩
      refine ⟨a,fun x => ?_⟩
      change x ∈ F a ↔ _
      rw [ha]
      exact eval_first_only h.m h.m r p hp (upd v 0 x)
    · exact full_induction h r
    · intro a hall
      have hs : F a ⊆ h.U := fun x hx => (hu x).mp (hall x hx)
      obtain ⟨b,hb,he⟩ := uniform_collection h (F a) ((hrange _).mpr ⟨a,rfl⟩) hs
      have eq : b = a := hinj (((hfixed b).mpr hb).trans he)
      exact (hu a).mpr (eq ▸ hb)
  · intro p hp hf v a hv ha hn
    apply (hu a).mpr
    by_contra hna
    have eq : Extension h.m p v = F a := by
      ext x
      exact (eval_first_only h.m h.m r p hf (upd v 0 x)).trans (ha x).symm
    have prot : Protected h.m h.U active (F a) :=
      ⟨p,hp,hf,v,fun i hi h0 => (hu _).mp (hv i hi h0),eq⟩
    exact hn (hprotected a prot hna)
  · exact ⟨h.v,(hu _).mpr h.v_in,h.v_all⟩
  · intro a ha
    obtain ⟨p,hp,he⟩ := uniform_power h a ((hu a).mp ha)
    exact ⟨p,(hu p).mpr hp,he⟩

theorem fragment_of_frame (h : RankFrame X R active) : FragmentExists active := by
  obtain ⟨r,hr⟩ := rank_frame_model h
  exact ⟨X,h.m,r,⟨h.v⟩,hr⟩
end DESTUVPairing
