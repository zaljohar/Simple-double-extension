import DEST.UniversalCollection
import DEST.UniversalCollectionRankSpecification

/-! Abstract rank-cut interface.  Its realization by an omega-standard
ultrapower of a reflecting hierarchy is a separate obligation, NOT an
assumed theorem of this module. -/
set_option autoImplicit false
set_option maxHeartbeats 0
universe u v
namespace DESTUC
open DESTReference DESTStrength

namespace RankFrame
variable {X : Type u} {R : Type v} [LinearOrder R] {qs : List Unary}
variable (K : RankFrame X R qs)

private theorem max_below {a b c : R} (ha : a < c) (hb : b < c) : max a b < c := by
  rcases le_total a b with h | h
  · rw [max_eq_right h]
    exact hb
  · rw [max_eq_left h]
    exact ha

def cut : Set X := {x | ∀ i, K.rank x < K.stage i}

theorem universal_in_cut : K.universal ∈ K.cut :=
  fun i => lt_of_le_of_lt K.universal_rank (K.low_lt i)

theorem finite_bound (l : List X) : ∃ d, K.stage 0 < d ∧ d < K.cap ∧
    ∀ x ∈ l, K.rank x < d := by
  induction l with
  | nil =>
    obtain ⟨d,hd,hc⟩ := K.cap_limit _ (K.stage_lt 0)
    exact ⟨d,hd,hc,by simp⟩
  | cons a l ih =>
    obtain ⟨d,hd,hc,hl⟩ := ih
    obtain ⟨e,he,hcap⟩ := K.cap_limit (max d (K.rank a))
      (max_below hc (K.rank_lt a))
    refine ⟨e,lt_trans hd (lt_of_le_of_lt (le_max_left _ _) he),hcap,?_⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact lt_of_le_of_lt (le_max_right _ _) he
    · exact lt_trans (hl x hx) (lt_of_le_of_lt (le_max_left _ _) he)

theorem outside_fresh (l : List X) : ∃ a, a ∉ K.cut ∧ a ∉ l := by
  obtain ⟨d,hd,hcap,hl⟩ := K.finite_bound l
  obtain ⟨a,ha⟩ := K.rank_cofinal d hcap
  refine ⟨a,?_,?_⟩
  · intro hu
    exact (not_lt_of_ge ha) (lt_trans (hu 0) hd)
  · intro hm
    exact (not_lt_of_ge ha) (hl a hm)

theorem cut_collection (B : Set X) (hB : B ∈ K.D) (hsub : B ⊆ K.cut) :
    ∃ a, a ∈ K.cut ∧ Trace K.m a = B := by
  obtain ⟨a,ha,_⟩ := K.bounded_rep B hB (K.stage 1) (K.stage_lt 1)
    (fun x hx => hsub hx 1)
  refine ⟨a,?_,ha⟩
  intro i
  obtain ⟨b,hb,hbr⟩ := K.bounded_rep B hB (K.stage (i+1)) (K.stage_lt (i+1))
    (fun x hx => hsub hx (i+1))
  have eq : a = b := K.ext (ha.trans hb.symm)
  rw [eq]
  exact lt_of_le_of_lt hbr (max_below (K.descending i) (K.low_lt i))

theorem protected_trace {a : X} {B : Set X} (hp : Protected K.m K.cut qs B)
    (he : Trace K.m a = B) : a ∈ K.cut := by
  obtain ⟨q,hq,p,hp,hr⟩ := hp
  intro i
  exact K.reflected_rep i q hq p (fun j => hp j i) a (he.trans hr.symm)

theorem singleton_not_fixed (b : X) (hb : b ∉ K.cut) :
    ¬ ∃ a, a ∈ K.cut ∧ Trace K.m a = {b} := by
  rintro ⟨a,ha,he⟩
  by_cases hv : a = K.universal
  · have hm : K.universal ∈ Trace K.m a := by
      change K.m K.universal a
      rw [hv]
      exact K.universal_trace _
    rw [he] at hm
    have eq : K.universal = b := Set.mem_singleton_iff.mp hm
    exact hb (eq ▸ K.universal_in_cut)
  · apply hb
    have hm : K.m b a := by
      change b ∈ Trace K.m a
      rw [he]
      simp
    intro i
    exact lt_of_le_of_lt (K.small_trace a hv b hm) (max_below (ha i) (K.low_lt i))

theorem singleton_unprotected (b : X) (hb : b ∉ K.cut) :
    ¬ Protected K.m K.cut qs {b} := by
  intro hp
  obtain ⟨d,_,hc,hl⟩ := K.finite_bound [b]
  obtain ⟨a,ha,_⟩ := K.bounded_rep {b} (K.singleton_mem b) d hc (by
    intro x hx
    exact hl x (by simpa using hx))
  exact K.singleton_not_fixed b hb ⟨a,K.protected_trace hp ha,ha⟩

theorem protected_fresh (B : Set X) (hB : B ∈ K.D)
    (hp : Protected K.m K.cut qs B) (hn : ¬ ∃ a, a ∈ K.cut ∧ Trace K.m a = B)
    (l : List X) : ∃ a, a ∉ K.cut ∧ a ∉ l ∧ a ∈ B := by
  classical
  by_contra hno
  obtain ⟨d,hd,hcap,hl⟩ := K.finite_bound l
  have hbnd : ∀ x ∈ B, K.rank x < d := by
    intro x hx
    by_cases hu : x ∈ K.cut
    · exact lt_trans (hu 0) hd
    · have hxl : x ∈ l := by
        by_contra hxl
        exact hno ⟨x,hu,hxl,hx⟩
      exact hl x hxl
  obtain ⟨a,ha,_⟩ := K.bounded_rep B hB d hcap hbnd
  exact hn ⟨a,K.protected_trace hp ha,ha⟩

theorem hull_data : HullData K.m K.cut qs K.D where
  ext := K.ext
  countable := K.countableD
  trace_mem := fun a _ => K.trace_mem a
  singleton_mem := fun b _ => K.singleton_mem b
  requested_mem := K.extension_mem
  outside_fresh := K.outside_fresh
  protected_trace := fun _ _ => K.protected_trace
  singleton_not_fixed := K.singleton_not_fixed
  singleton_unprotected := K.singleton_unprotected
  protected_fresh := K.protected_fresh

theorem collection_data : CollectionData K.m K.cut K.D where
  universal := ⟨K.universal,K.universal_in_cut,K.universal_trace⟩
  power := by
    intro a ha
    by_cases hv : a = K.universal
    · subst a
      exact ⟨K.universal,K.universal_in_cut,fun y =>
        ⟨fun _ x _ => K.universal_trace x,fun _ => K.universal_trace y⟩⟩
    · let B : Set X := {b | DESTOriginal.Sub K.m b a}
      have hsub : B ⊆ K.cut := by
        intro b hb i
        exact lt_of_le_of_lt (K.power_rank a hv b hb) (max_below (ha i) (K.low_lt i))
      obtain ⟨p,hp,he⟩ := K.cut_collection B (K.power_mem a) hsub
      refine ⟨p,hp,fun y => ?_⟩
      change y ∈ Trace K.m p ↔ y ∈ B
      rw [he]
  collection := K.cut_collection

theorem fragment_model [Countable X] : ∃ r : X → X → Prop,
    FragmentSat K.m r qs ∧ (∀ a, DESTOriginal.Uniform K.m r a ↔ a ∈ K.cut) :=
  fragment_model_of_data K.m K.cut qs K.D K.num K.omega K.hull_data K.naturals K.collection_data

end RankFrame

theorem consistent_of_rank_frames (h : RankFramesExist) : DESTUC.Consistent := by
  apply consistent_of_fragments
  intro qs
  obtain ⟨X,R,hX,ord,⟨K⟩⟩ := h qs
  letI : Countable X := hX
  letI : LinearOrder R := ord
  obtain ⟨r,hr,_⟩ := K.fragment_model
  exact ⟨X,K.m,r,⟨K.universal⟩,hr⟩

end DESTUC
