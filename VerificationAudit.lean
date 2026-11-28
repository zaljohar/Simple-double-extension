import DEST.HCModel

set_option autoImplicit false

namespace DESTHC
open DESTReference

/-- The same HC model witnesses the semantic schemes and the closed axioms. -/
theorem audit_same_model : ∃ F : Carrier ≃ Reservoir,
    Nonempty Carrier ∧ WellFounded mem₁ ∧
    DESTOriginal.Original mem₁ (mem₂ F) ∧ DESTOriginal.TI1 mem₁ (mem₂ F) ∧
    SatisfiesTI mem₁ (mem₂ F) ∧
    (∀ a, DESTOriginal.Uniform mem₁ (mem₂ F) a ↔ a ∈ U) ∧
    (∀ a, Protected (F a).val → a ∉ U → mem₂ F a a) := by
  obtain ⟨F, h, ht, hu, hs⟩ := HC_model
  refine ⟨F, inferInstance, first_wf, h, ht, ?_, hu, hs⟩
  intro s hax
  cases hax with
  | base hb => exact (closed_satisfies_iff_original _ _).mpr h _ hb
  | ti p => exact (DESTSemantic.setInduction_correct mem₁ (mem₂ F) p).mpr (ht p)

theorem audit_set_codes :
    (∀ x : A, x ∈ Hset ↔ ∃ T : Set A, T.Countable ∧ x ∈ T ∧
      ∀ a ∈ T, ∀ b : A, b ∈ a → b ∈ T) ∧ Hset ∉ H ∧ Uset ∈ H ∧
    (∀ x : Carrier, x.val ∈ Uset ↔ x ∈ U) ∧
    (∀ e : A, e ∈ Dset ↔ ∃ S : Set Carrier, S ∈ D ∧ extensionSet S = e) :=
  ⟨mem_Hset, Hset_not_H, Uset_H, mem_extensionSet U, mem_Dset⟩

end DESTHC

#print axioms DESTReference.eval_rename
#print axioms DESTReference.eval_atVar
#print axioms DESTReference.eval_close
#print axioms DESTSemantic.first_language_translation
#print axioms DESTSemantic.unary_translation
#print axioms DESTSemantic.first_extensionality_correct
#print axioms DESTSemantic.second_extensionality_correct
#print axioms DESTSemantic.comprehension_correct
#print axioms DESTSemantic.uniformity_correct
#print axioms DESTSemantic.self_test_correct
#print axioms DESTSemantic.zero_correct
#print axioms DESTSemantic.succ_correct
#print axioms DESTSemantic.setInduction_correct
#print axioms DESTOriginal.exists_uniform_omega
#print axioms DESTHC.ren_eval
#print axioms DESTHC.repCode_correct
#print axioms DESTHC.U_unique
#print axioms DESTHC.countable_ext
#print axioms DESTHC.H_uncountable
#print axioms DESTHC.U_countable
#print axioms DESTHC.D_card
#print axioms DESTHC.code_injective
#print axioms DESTHC.extension_assignment
#print axioms DESTHC.HC_model
#print axioms DESTHC.audit_same_model
#print axioms DESTHC.audit_set_codes
#print axioms DESTHC.first_wf
#print axioms DESTHC.omega_inductive
#print axioms DESTHC.natural_exact
#print axioms DESTHC.closed_induction_correct
#print axioms DESTHC.closed_satisfies_iff_original
#print axioms DESTReference.soundness
#print axioms DESTHC.HC_satisfies
#print axioms DESTHC.HC_satisfiesTI
#print axioms DESTHC.HC_consistent
#print axioms DESTHC.HC_consistentTI
