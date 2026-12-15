/- Reading edition
Proves that a weight two cusp form on Γ0(M) with integral q-expansion coefficients and
nonzero leading coefficient a1 has only countably many zeros in the upper half-plane.
-/

module
public import P.Consequences.C.CuspFormMassAndPeriodBounds

@[expose] public section

namespace ArithmeticResults

open StatementData Real UpperHalfPlane CongruenceSubgroup Filter Topology
open scoped MatrixGroups ModularForm

theorem cusp_form_zeros_countable {M : ℕ} (f : CuspForm (Gamma0 M) 2) (a : ℕ → ℤ)
    (hf : hasIntegralQCoefficients f a) (ha : a 1 ≠ 0) : {τ : ℍ | f τ = 0}.Countable := by
  set F : ℂ → ℂ := (f : ℍ → ℂ) ∘ ofComplex
  have hFApply : ∀ τ : ℍ, F τ = f τ := fun τ ↦ by simp [F, ofComplex_apply]
  have hF : AnalyticOnNhd ℂ F {z : ℂ | 0 < z.im} :=
    (UpperHalfPlane.mdifferentiable_iff.mp (ModularFormClass.holo f)).analyticOnNhd
      isOpen_upperHalfPlaneSet
  rcases hF.eqOn_zero_or_eventually_ne_zero_of_preconnected
      (convex_halfSpace_im_gt 0).isPreconnected with h0 | hNonzero
  ·
    have hfNeZero2 : (f : ℍ → ℂ) = 0 := by
      funext τ
      rw [← hFApply]
      exact h0 τ.im_pos
    have h1 := hf 1
    rw [hfNeZero2, qExpansion_zero] at h1
    exact absurd (by simpa using h1.symm : (a 1 : ℂ) = 0) (by exact_mod_cast ha)
  ·
    have hdisc : IsDiscrete ({z : ℂ | F z = 0} ∩ {z : ℂ | 0 < z.im}) :=
      isDiscrete_of_codiscreteWithin hNonzero
    have hCount := (HereditarilyLindelofSpace.isLindelof _).countable_of_isDiscrete hdisc
    refine (hCount.preimage UpperHalfPlane.coe_injective).mono fun τ hτ ↦ ?_
    exact ⟨by simpa [hFApply] using hτ, τ.im_pos⟩

end ArithmeticResults
