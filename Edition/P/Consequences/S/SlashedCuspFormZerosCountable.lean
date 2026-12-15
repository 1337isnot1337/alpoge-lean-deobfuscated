/- Reading edition
Proves that every SL2(ℤ) slash of a weight two cusp form with integral coefficients and a1
≠ 0 has only countably many zeros in the upper half-plane.
-/

module
public import P.Consequences.C.CuspFormMassAndPeriodBounds

@[expose] public section

namespace ArithmeticResults

open StatementData Real MeasureTheory UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm ENNReal
theorem slash_cusp_form_zeros_countable {M : ℕ} (f : CuspForm (Gamma0 M) 2) {a : ℕ → ℤ}
    (ha : a 1 ≠ 0) (hf : hasIntegralQCoefficients f a) (σ : SL(2, ℤ)) :
    {z : ℂ | 0 < z.im ∧ ((f : ℍ → ℂ) ∣[(2 : ℤ)] σ) (ofComplex z) = 0}.Countable := by
  set g : ℍ → ℂ := (f : ℍ → ℂ) ∣[(2 : ℤ)] σ with hgDef
  have hg := (ModularFormClass.holo f).slash 2 (σ : GL (Fin 2) ℝ)
  rw [← ModularForm.SL_slash, ← hgDef] at hg
  have hg0 : g ≠ 0 := by
    intro h
    have hInvSmul : g ∣[(2 : ℤ)] σ⁻¹ = (f : ℍ → ℂ) := by
      rw [hgDef, ← SlashAction.slash_mul, mul_inv_cancel, SlashAction.slash_one]
    have hfNeZero2 : (f : ℍ → ℂ) = 0 := by
      rw [← hInvSmul, h, SlashAction.zero_slash]
    have h1 := hf 1
    rw [hfNeZero2, qExpansion_zero, map_zero] at h1
    exact ha (by exact_mod_cast h1.symm)
  have hS : {τ : ℍ | g τ = 0}.Countable := by
    have : DiscreteTopology {τ : ℍ | g τ = 0} := by
      rw [discreteTopology_subtype_iff]
      intro τ _
      refine Filter.inf_principal_eq_bot.mpr ?_
      by_contra hNonzero
      refine hg0 (eq_zero_of_frequently hg (τ := τ) ?_)
      exact hNonzero
    exact Set.countable_coe_iff.mp countable_of_Lindelof_of_discrete
  refine (hS.image ((↑) : ℍ → ℂ)).mono ?_
  rintro z ⟨hz, hZero⟩
  exact ⟨ofComplex z, hZero, by rw [ofComplex_apply_of_im_pos hz]⟩

end ArithmeticResults
