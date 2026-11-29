import DESTUVPairing.RankFrame

set_option autoImplicit false

namespace DESTUVPairing

variable {A : Type*} {B : Type*}

private theorem eval_recode (e : A ≃ B) (m : B → B → Prop) (p : Formula) (v : Nat → A) :
    p.eval (fun x y => m (e x) (e y)) (fun x y => m (e x) (e y)) v ↔
      p.eval m m (e ∘ v) := by
  have hu (w : Nat → A) (i : Nat) (a : A) : e ∘ upd w i a = upd (e ∘ w) i (e a) := by
    funext j
    by_cases h : j = i <;> simp [upd, h]
  induction p generalizing v with
  | eq => exact e.injective.eq_iff.symm
  | mem | mem2 | bot => rfl
  | neg p ih => exact not_congr (ih v)
  | and p q hp hq => exact and_congr (hp v) (hq v)
  | or p q hp hq => exact or_congr (hp v) (hq v)
  | imp p q hp hq => exact imp_congr (hp v) (hq v)
  | iff p q hp hq => exact iff_congr (hp v) (hq v)
  | all j p ih =>
    change (∀ x, p.eval _ _ (upd v j x)) ↔ ∀ x, p.eval m m (upd (e ∘ v) j x)
    simp only [ih, hu]
    exact ⟨fun h x => by obtain ⟨y, rfl⟩ := e.surjective x; exact h y, fun h x => h (e x)⟩
  | ex j p ih =>
    change (∃ x, p.eval _ _ (upd v j x)) ↔ ∃ x, p.eval m m (upd (e ∘ v) j x)
    simp only [ih, hu]
    exact ⟨fun ⟨x, h⟩ => ⟨e x, h⟩, fun ⟨x, h⟩ => by obtain ⟨y, rfl⟩ := e.surjective x; exact ⟨y, h⟩⟩

private theorem image_extension (e : A ≃ B) (m : B → B → Prop) (p : Formula) (v : Nat → A) :
    e '' Extension (fun x y => m (e x) (e y)) p v = Extension m p (e ∘ v) := by
  ext x
  obtain ⟨y, rfl⟩ := e.surjective x
  have h : (e ∘ upd v 0 y) = upd (e ∘ v) 0 (e y) := by
    funext i
    by_cases hi : i = 0 <;> simp [upd, hi]
  rw [Set.mem_image_equiv, e.symm_apply_apply]
  change p.eval _ _ (upd v 0 y) ↔ p.eval m m (upd (e ∘ v) 0 (e y))
  rw [← h]
  exact eval_recode e m p _

variable {R R' : Type*} [LinearOrder R] [LinearOrder R'] {active : Set Formula}

noncomputable def RankFrame.recode (h : RankFrame B R active) (e : A ≃ B) (f : R' ≃o R) :
    RankFrame A R' active where
  m x y := h.m (e x) (e y)
  U := e ⁻¹' h.U
  C := f ⁻¹' h.C
  rank x := f.symm (h.rank (e x))
  v := e.symm h.v
  num n := e.symm (h.num n)
  w := e.symm h.w
  countable := @Function.Injective.countable _ _ h.countable _ e.injective
  ext1 a b hab := by
    apply e.injective
    apply h.ext1
    ext x
    obtain ⟨y, rfl⟩ := e.surjective x
    exact Iff.of_eq (congrArg (fun s : Set A => y ∈ s) hab)
  v_in := by simpa using h.v_in
  v_all x := by simpa using h.v_all (e x)
  rank_cut x := by simpa using h.rank_cut (e x)
  lower hle hm := h.lower (f.monotone hle) hm
  upper_gap t ht := by
    obtain ⟨s, hst, hs⟩ := h.upper_gap (f t) ht
    refine ⟨f.symm s, f.symm.strictMono hst |>.trans_eq (f.symm_apply_apply t), ?_⟩
    simpa using hs
  outside_fresh l := by
    obtain ⟨a, ha, hl⟩ := h.outside_fresh (l.map e)
    refine ⟨e.symm a, by simpa using ha, ?_⟩
    exact fun hm => hl (List.mem_map.mpr ⟨e.symm a, hm, e.apply_symm_apply a⟩)
  low_members a ha hne x hx :=
    h.low_members (e a) ha (fun he => hne (by simpa using congrArg e.symm he)) (e x) hx
  subset_rank a b ha hb hs := by
    apply f.symm.monotone
    apply h.subset_rank (e a) (e b) (fun he => ha (by simpa using congrArg e.symm he))
      (fun he => hb (by simpa using congrArg e.symm he))
    intro x hx
    obtain ⟨y, rfl⟩ := e.surjective x
    exact hs y hx
  rank_rep S hd t ht := by
    have he : Definable h.m (e '' S) := by
      obtain ⟨p, hp, v, rfl⟩ := hd
      exact ⟨p, hp, e ∘ v, (image_extension e h.m p v).symm⟩
    have hBound : ∀ x ∈ e '' S, h.rank x ≤ f t := by
      rintro _ ⟨x, hx, rfl⟩
      simpa only [OrderIso.apply_symm_apply] using f.monotone (ht x hx)
    obtain ⟨a, ha, hlow⟩ := h.rank_rep (e '' S) he (f t) hBound
    refine ⟨e.symm a, ?_, fun hl => by simpa using hlow hl⟩
    ext x
    change h.m (e x) (e (e.symm a)) ↔ x ∈ S
    rw [e.apply_symm_apply]
    have hi := Iff.of_eq (congrArg (fun s : Set B => e x ∈ s) ha)
    exact hi.trans (Set.mem_image_equiv.trans (by rw [e.symm_apply_apply]))
  rank_sup S hd t ht := by
    have he : Definable h.m (e '' S) := by
      obtain ⟨p, hp, v, rfl⟩ := hd
      exact ⟨p, hp, e ∘ v, (image_extension e h.m p v).symm⟩
    have hBound : ∀ x ∈ e '' S, h.rank x ≤ f t := by
      rintro _ ⟨x, hx, rfl⟩
      simpa only [OrderIso.apply_symm_apply] using f.monotone (ht x hx)
    obtain ⟨s, hs, hLeast⟩ := h.rank_sup (e '' S) he (f t) hBound
    refine ⟨f.symm s, fun x hx => f.symm.monotone (hs (e x) ⟨x, hx, rfl⟩), fun r hr => ?_⟩
    have hrt : f r < s := by simpa only [OrderIso.apply_symm_apply] using f.strictMono hr
    obtain ⟨_, ⟨x, hx, rfl⟩, hxr⟩ := hLeast (f r) hrt
    exact ⟨x, hx, by simpa only [OrderIso.symm_apply_apply] using f.symm.strictMono hxr⟩
  protected_reflect S hp a ha := by
    have hProtected : Protected h.m h.U active (e '' S) := by
      obtain ⟨p, hpa, hpf, v, hv, rfl⟩ := hp
      exact ⟨p, hpa, hpf, e ∘ v, hv, (image_extension e h.m p v).symm⟩
    have hRep : E h.m (e a) = e '' S := by
      ext x
      obtain ⟨y, rfl⟩ := e.surjective x
      rw [Set.mem_image_equiv, e.symm_apply_apply]
      exact Iff.of_eq (congrArg (fun s : Set A => y ∈ s) ha)
    exact h.protected_reflect _ hProtected _ hRep
  zero x := by simpa using h.zero (e x)
  succ n x := by
    change h.m (e x) (e (e.symm (h.num (n + 1)))) ↔
      h.m (e x) (e (e.symm (h.num n))) ∨ x = e.symm (h.num n)
    simp only [Equiv.apply_symm_apply]
    exact (h.succ n (e x)).trans (or_congr_right
      ⟨fun he => e.injective (by simpa using he), fun he => by simp [he]⟩)
  omega_exact x := by
    simpa using (h.omega_exact (e x)).trans (exists_congr fun n => e.symm_apply_eq.symm)

end DESTUVPairing
