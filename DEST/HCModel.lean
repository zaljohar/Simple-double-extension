import DEST.HCSpecification

set_option autoImplicit false
set_option maxHeartbeats 0
namespace DESTHC
universe u
open DESTReference

/-- The reservoir, its protected part, and the protected extensions having
no first-extension representative. -/
def ProtectedD : Set Reservoir := {d | Protected d.val}
abbrev PC := ↥ProtectedD
abbrev Unrepresented := {d : PC // ¬ ∃ a : Carrier, firstExt a = d.val.val}

theorem protectedD_countable : ProtectedD.Countable := by
  let P := {E : Set Carrier | Protected E}
  letI : Countable ↥P := protected_countable
  exact Function.Injective.countable (f := fun d : PC =>
    (⟨d.val.val,d.property⟩ : ↥P))
    (by
      intro d e h
      have eqExt : d.val.val = e.val.val := congrArg (fun x : ↥P => x.val) h
      exact Subtype.ext (Subtype.ext eqExt))

/-- Exact, total assignment to the definable reservoir. In particular,
there is no assumption of the existence of a matching, no reflection,
and no elementary-substructure condition. -/
theorem extension_assignment : ∃ F : Carrier ≃ Reservoir,
    (∀ a, (F a).val = firstExt a ↔ a ∈ U) ∧
    (∀ a, Protected (F a).val → a ∉ U → a ∈ (F a).val) := by
  classical
  letI : Countable PC := protectedD_countable
  letI : Countable Unrepresented := inferInstance
  have hu (d : Unrepresented) : ¬ (d.val.val.val).Countable := by
    intro hc
    exact d.property (countable_ext d.val.val.val hc)
  obtain ⟨r,hr,hmem⟩ := countableFresh U U_countable
    (fun d : Unrepresented => d.val.val.val) hu
  let assign (d : PC) : Carrier := if h : ∃ a : Carrier, firstExt a = d.val.val then
    Classical.choose h else r ⟨d,h⟩
  have pos (d : PC) (h : ∃ a : Carrier, firstExt a = d.val.val) :
      firstExt (assign d) = d.val.val := by
    simpa only [assign,dif_pos h] using Classical.choose_spec h
  have posU (d : PC) (h : ∃ a : Carrier, firstExt a = d.val.val) : assign d ∈ U := by
    apply protected_first
    rw [pos d h]; exact d.property
  have neg (d : PC) (h : ¬ ∃ a : Carrier, firstExt a = d.val.val) :
      assign d = r ⟨d,h⟩ := by
    simp only [assign, dite_eq_right h]
  have negU (d : PC) (h : ¬ ∃ a : Carrier, firstExt a = d.val.val) : assign d ∉ U := by
    rw [neg d h]; exact (hmem ⟨d,h⟩).2
  have negMem (d : PC) (h : ¬ ∃ a : Carrier, firstExt a = d.val.val) :
      assign d ∈ d.val.val := by
    rw [neg d h]; exact (hmem ⟨d,h⟩).1
  have ai : Function.Injective assign := by
    intro d e he
    by_cases hd : ∃ a : Carrier, firstExt a = d.val.val <;>
      by_cases hh : ∃ a : Carrier, firstExt a = e.val.val
    · apply Subtype.ext; apply Subtype.ext
      exact (pos d hd).symm.trans ((congrArg firstExt he).trans (pos e hh))
    · exact (negU e hh (he ▸ posU d hd)).elim
    · exact (negU d hd (he.symm ▸ posU e hh)).elim
    · have he' : r ⟨d,hd⟩ = r ⟨e,hh⟩ := (neg d hd).symm.trans (he.trans (neg e hh))
      exact congrArg Subtype.val (hr he')
  let B : Set Carrier := Set.range assign
  have hB : B.Countable := Set.countable_range _
  have Usub : U ⊆ B := by
    intro a ha
    let d : PC := ⟨⟨firstExt a,firstExt_D a⟩,fixed_protected ha⟩
    have h : ∃ b : Carrier, firstExt b = d.val.val := ⟨a,rfl⟩
    exact ⟨d,firstExt_injective (pos d h)⟩
  let X := ↥(Bᶜ)
  let Y := ↥(ProtectedDᶜ)
  have hx : Cardinal.mk X = Cardinal.mk Carrier := card_compl H_uncountable B hB
  have hd : ¬ Countable Reservoir := by
    intro hc
    have h := Cardinal.mk_le_aleph0_iff.mpr hc
    rw [D_card] at h
    exact H_uncountable (Cardinal.mk_le_aleph0_iff.mp h)
  have hy : Cardinal.mk Y = Cardinal.mk Carrier :=
    (card_compl hd ProtectedD protectedD_countable).trans D_card
  have hX : ¬ Countable X := by
    intro hc
    have h := Cardinal.mk_le_aleph0_iff.mpr hc
    rw [hx] at h
    exact H_uncountable (Cardinal.mk_le_aleph0_iff.mp h)
  let f (a : X) : Y := ⟨⟨{a.val},singleton_D a.val⟩,
    singleton_unprotected (fun hu => a.property (Usub hu))⟩
  have fi : Function.Injective f := by
    intro a b he
    apply Subtype.ext
    have h : ({a.val} : Set Carrier) = {b.val} := congrArg (fun y : Y => y.val.val) he
    have hm : a.val ∈ ({b.val} : Set Carrier) := by rw [← h]; simp
    exact Set.mem_singleton_iff.mp hm
  let bad (a : X) (d : Y) : Prop := firstExt a.val = d.val.val
  have good (a : X) : ¬ bad a (f a) := by
    intro he
    have h : a.val ∈ firstExt a.val := by change firstExt a.val = {a.val} at he; rw [he]; simp
    exact first_irrefl a.val h
  have unique (d : Y) (a b : X) (ha : bad a d) (hb : bad b d) : a = b :=
    Subtype.ext (firstExt_injective (ha.trans hb.symm))
  obtain ⟨e,he⟩ := finishMatching hX (hx.trans hy.symm) f fi bad good unique
  /- Construct the inverse assignment first: protected extensions already
     have their assigned representatives, the remaining ones use e.symm. -/
  let G (d : Reservoir) : Carrier := if h : d ∈ ProtectedD then assign ⟨d,h⟩
    else (e.symm ⟨d,h⟩).val
  have gp (d : Reservoir) (h : d ∈ ProtectedD) : G d = assign ⟨d,h⟩ := by simp [G,h]
  have gn (d : Reservoir) (h : d ∉ ProtectedD) : G d = (e.symm ⟨d,h⟩).val := by simp [G,h]
  have gpin (d : Reservoir) (h : d ∈ ProtectedD) : G d ∈ B := by
    rw [gp d h]; exact ⟨⟨d,h⟩,rfl⟩
  have gnout (d : Reservoir) (h : d ∉ ProtectedD) : G d ∉ B := by
    rw [gn d h]; exact (e.symm ⟨d,h⟩).property
  have gb : Function.Bijective G := by
    constructor
    · intro d k hk
      by_cases hd' : d ∈ ProtectedD <;> by_cases hk' : k ∈ ProtectedD
      · exact congrArg Subtype.val (ai ((gp d hd').symm.trans (hk.trans (gp k hk'))))
      · exact (gnout k hk' (hk ▸ gpin d hd')).elim
      · exact (gnout d hd' (hk.symm ▸ gpin k hk')).elim
      · have hh : e.symm ⟨d,hd'⟩ = e.symm ⟨k,hk'⟩ :=
          Subtype.ext ((gn d hd').symm.trans (hk.trans (gn k hk')))
        exact congrArg Subtype.val (e.symm.injective hh)
    · intro a
      by_cases ha : a ∈ B
      · obtain ⟨d,hd'⟩ := ha
        exact ⟨d.val,(gp d.val d.property).trans hd'⟩
      · let d : Y := e ⟨a,ha⟩
        refine ⟨d.val,(gn d.val d.property).trans ?_⟩
        change (e.symm (e ⟨a,ha⟩)).val = a
        simp
  let F : Carrier ≃ Reservoir := (Equiv.ofBijective G gb).symm
  have inv (a : Carrier) : G (F a) = a := (Equiv.ofBijective G gb).apply_symm_apply a
  refine ⟨F,?_,?_⟩
  · intro a
    constructor
    · intro h
      by_cases hp : F a ∈ ProtectedD
      · have hh : ∃ b : Carrier, firstExt b = (F a).val := ⟨a,h.symm⟩
        have hU := posU ⟨F a,hp⟩ hh
        rw [← gp (F a) hp,inv a] at hU
        exact hU
      · let d : Y := ⟨F a,hp⟩
        have hh := he (e.symm d)
        rw [e.apply_symm_apply] at hh
        change firstExt (e.symm d).val ≠ d.val.val at hh
        have h' : (e.symm d).val = a := (gn (F a) hp).symm.trans (inv a)
        rw [h'] at hh
        exact (hh h.symm).elim
    · intro ha
      let d : Reservoir := ⟨firstExt a,firstExt_D a⟩
      have hp : d ∈ ProtectedD := fixed_protected ha
      have hh : ∃ b : Carrier, firstExt b = d.val := ⟨a,rfl⟩
      have hG : G d = a := (gp d hp).trans (firstExt_injective (pos ⟨d,hp⟩ hh))
      have hFd : F a = d := gb.injective ((inv a).trans hG.symm)
      exact congrArg Subtype.val hFd
  · intro a hp ha
    have hp' : F a ∈ ProtectedD := hp
    let d : PC := ⟨F a,hp'⟩
    have hn : ¬ ∃ b : Carrier, firstExt b = d.val.val := by
      intro h
      apply ha
      have hh := posU d h
      change assign ⟨F a,hp'⟩ ∈ U at hh
      rw [← gp (F a) hp',inv a] at hh
      exact hh
    have hh := negMem d hn
    change assign ⟨F a,hp'⟩ ∈ (F a).val at hh
    rw [← gp (F a) hp',inv a] at hh
    exact hh

theorem uniform_iff (F : Carrier ≃ Reservoir)
    (hfix : ∀ a, (F a).val = firstExt a ↔ a ∈ U) (a : Carrier) :
    DESTOriginal.Uniform mem₁ (mem₂ F) a ↔ a ∈ U := by
  rw [← hfix a]
  constructor
  · intro h; ext x; exact (h x).symm
  · intro h x
    change x ∈ firstExt a ↔ x ∈ (F a).val
    rw [h]

/-- The actual original DEST axiom schemes, with no Infinity axiom,
plus unrestricted first-membership set induction. -/
theorem HC_model : ∃ F : Carrier ≃ Reservoir,
    DESTOriginal.Original mem₁ (mem₂ F) ∧ DESTOriginal.TI1 mem₁ (mem₂ F) ∧
    (∀ a, DESTOriginal.Uniform mem₁ (mem₂ F) a ↔ a ∈ U) ∧
    (∀ a, Protected (F a).val → a ∉ U → mem₂ F a a) := by
  classical
  obtain ⟨F,hfix,hself⟩ := extension_assignment
  have hUniform := uniform_iff F hfix
  have ext1 (a b : Carrier) (h : ∀ y, mem₁ y a ↔ mem₁ y b) : a = b :=
    firstExt_injective (Set.ext h)
  refine ⟨F,⟨ext1,?_,?_,?_,?_⟩,?_,hUniform,hself⟩
  · intro a b h
    apply F.injective; apply Subtype.ext; exact Set.ext h
  · intro n p hp v
    let S := extn (DESTSemantic.erase p) (DESTSemantic.params v)
    have hS : S ∈ D := ⟨(DESTSemantic.erase p,DESTSemantic.params v),rfl⟩
    obtain ⟨a,ha⟩ := F.surjective ⟨S,hS⟩
    refine ⟨a,?_⟩
    intro y
    change y ∈ (F a).val ↔ _
    rw [ha]
    exact (DESTSemantic.unary_translation H (mem₂ F) p hp v y).symm
  · intro n p hp v hv a ha hnot
    apply (hUniform a).mpr
    by_contra hn
    have hP : Protected (F a).val := by
      refine ⟨DESTSemantic.erase p,DESTSemantic.params v,?_,?_⟩
      · exact DESTSemantic.params_all (fun x => x ∈ U) v (fun i => (hUniform (v i)).mp (hv i))
      · ext y
        exact ((DESTSemantic.unary_translation H (mem₂ F) p hp v y).symm).trans (ha y).symm
    exact hnot ((ha a).mp (hself a hP hn))
  · intro z hz n p v hb hs a ha
    have ez : z = numeral 0 := ext1 _ _ (fun y => ⟨fun hy => (hz y hy).elim,
      fun hy => (numeral_zero y hy).elim⟩)
    subst z
    have hAll (k : ℕ) : p.eval mem₁ (mem₂ F) (push (numeral k) v) := by
      induction k with
      | zero => exact hb
      | succ k ih =>
        exact hs (numeral k) ((natural_exact _).mpr ⟨k,rfl⟩) (numeral (k+1))
          (fun y => numeral_succ y k) ih
    obtain ⟨k,rfl⟩ := (natural_exact a).mp ha
    exact hAll k
  · intro n p v h a
    exact first_wf.induction a h

@[simp] theorem closed_natural_correct {X : Type u} (m r : X → X → Prop)
    {n : ℕ} (v : Fin n → X) (z a : Fin n) :
    (DESTOriginalClosed.naturalF z a).eval m r v ↔ DESTOriginal.Natural m (v z) (v a) := by
  exact DESTOriginal.naturalF_correct m r v z a

theorem closed_induction_correct {X : Type u} (m r : X → X → Prop)
    {n : ℕ} (p : Formula (n+1)) :
    (DESTOriginalClosed.naturalInduction p).eval m r Fin.elim0 ↔
      ∀ v : Fin n → X, ∀ z, DESTOriginal.Zero m z →
        p.eval m r (push z v) →
        (∀ a, DESTOriginal.Natural m z a → ∀ b, DESTOriginal.Succ m a b →
          p.eval m r (push a v) → p.eval m r (push b v)) →
        ∀ a, DESTOriginal.Natural m z a → p.eval m r (push a v) := by
  simp only [DESTOriginalClosed.naturalInduction, eval_close, Formula.eval, DESTOriginalClosed.natBody,
    DESTSemantic.zero_correct, DESTSemantic.succ_correct, closed_natural_correct,
    eval_atVar, push_zero, push_succ]

theorem closed_satisfies_iff_original {X : Type u} (m r : X → X → Prop) :
    DESTOriginalClosed.Satisfies m r ↔ DESTOriginal.Original m r := by
  constructor
  · intro h
    refine ⟨(DESTSemantic.first_extensionality_correct m r).mp (h _ DESTOriginalClosed.Axiom.ext1),
      (DESTSemantic.second_extensionality_correct m r).mp (h _ DESTOriginalClosed.Axiom.ext2),?_,?_,?_⟩
    · intro n p hp v
      exact (DESTSemantic.comprehension_correct m r p).mp (h _ (DESTOriginalClosed.Axiom.comp p hp)) v
    · intro n p hp v
      exact (DESTSemantic.uniformity_correct m r p).mp (h _ (DESTOriginalClosed.Axiom.unif p hp)) v
    · intro z hz n p v
      exact (closed_induction_correct m r p).mp (h _ (DESTOriginalClosed.Axiom.natInd p)) v z hz
  · intro h s hs
    cases hs with
    | ext1 => exact (DESTSemantic.first_extensionality_correct m r).mpr h.ext1
    | ext2 => exact (DESTSemantic.second_extensionality_correct m r).mpr h.ext2
    | comp p hp => exact (DESTSemantic.comprehension_correct m r p).mpr (h.comp p hp)
    | unif p hp => exact (DESTSemantic.uniformity_correct m r p).mpr (h.unif p hp)
    | natInd p =>
      apply (closed_induction_correct m r p).mpr
      intro v z hz
      exact h.natInd z hz p v

/-- Closed-sentence semantic endpoint: uses the independently defined
original theory, not the older construction's semantic shortcut. -/
theorem HC_satisfies : ∃ F : Carrier ≃ Reservoir,
    DESTOriginalClosed.Satisfies mem₁ (mem₂ F) ∧ DESTOriginal.TI1 mem₁ (mem₂ F) := by
  obtain ⟨F,h,hTI,_,_⟩ := HC_model
  exact ⟨F,(closed_satisfies_iff_original _ _).mpr h,hTI⟩

/-- Syntactic consistency of original DEST in the declared proof calculus. -/
theorem HC_consistent : DESTOriginalClosed.Consistent := by
  obtain ⟨F,h,_,_,_⟩ := HC_model
  intro hd
  exact DESTReference.soundness mem₁ (mem₂ F) DESTOriginalClosed.Axiom
    ((closed_satisfies_iff_original _ _).mpr h) hd Fin.elim0

#print axioms HC_model
#print axioms HC_consistent
end DESTHC

namespace DESTHC
open DESTReference
theorem HC_satisfiesTI : ∃ F : Carrier ≃ Reservoir, SatisfiesTI mem₁ (mem₂ F) := by
  obtain ⟨F,h,hTI⟩ := HC_satisfies
  refine ⟨F,?_⟩
  intro s hs
  cases hs with
  | base hb => exact h _ hb
  | ti p => exact (DESTSemantic.setInduction_correct mem₁ (mem₂ F) p).mpr (hTI p)

theorem HC_consistentTI : ConsistentTI := by
  obtain ⟨F,h⟩ := HC_satisfiesTI
  intro hd
  exact DESTReference.soundness mem₁ (mem₂ F) AxiomTI h hd Fin.elim0

#print axioms Hset
#print axioms Dset
#print axioms HC_consistentTI
end DESTHC
