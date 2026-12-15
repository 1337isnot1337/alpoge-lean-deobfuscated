/- Reading edition
Combines a degree bound for characteristic zero polynomials, conjugator denominator
clearing and bounded conjugate coefficients, under the included directions, to prove the
separable specialization statement.
-/

import P.Varieties.D.DirectionsIncludedBundle
import P.Varieties.M.ModelHeightBoundAssembly

set_option autoImplicit false
noncomputable section
namespace ProjectiveVarieties2
open MvPolynomial NumberField Module
open SmoothHypersurfaces2 (IntegralSize Size2)
open SmoothHypersurfaces2.IntegralCoefficientDescent (HasNonnegativePolynomialGrowth)

theorem separable_specialization_of_bounds : DirectionsIncluded → BoundedConjugatorDenominator → ConjugatorDenominatorClearing → BoundedConjugateCoefficients → ScaledIntegralConjugatorExists := by
  intro o hPremise hExistsConst ms s N n d a b r ha hb
  have hoProp := o.linearSubst4
  obtain ⟨c₁, h1⟩ := hExistsConst N r
  refine ⟨c₁, fun c₀ => ?_⟩
  obtain ⟨c₂, h2⟩ := ms s N n d a b c₀ ha
  obtain ⟨c₃, h3⟩ := hPremise s N n d a b r hb
  obtain ⟨c₄, h4⟩ := o.reductionLemma2.2 s N d
  have hBoxBoundPoly : HasNonnegativePolynomialGrowth fun X => X + (c₂ : ℝ) * X ^ c₂ := HasNonnegativePolynomialGrowth.identity2.add ((HasNonnegativePolynomialGrowth.const c₂).mul (HasNonnegativePolynomialGrowth.identity2.pow c₂))
  have hBoxBoundPow := (HasNonnegativePolynomialGrowth.const c₃).mul (hBoxBoundPoly.pow c₃)
  obtain ⟨c, hc⟩ := ((HasNonnegativePolynomialGrowth.const c₄).mul ((hBoxBoundPoly.add ((HasNonnegativePolynomialGrowth.const c₁).mul ((hBoxBoundPow.mul HasNonnegativePolynomialGrowth.identity2).pow c₁))).pow c₄)).add (hBoxBoundPow.pow ((s + 1) * d))
  refine ⟨c, ?_⟩
  intro K _ _ hr M F H hM H1 hF hG ge
  have a1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have a2 : (1 : ℝ) ≤ |(discr K : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero K)
  have hX := one_le_mul_of_one_le_of_one_le a1 a2
  have hH := one_le_mul_of_one_le_of_one_le hX H1
  have hDiscrLe : |(discr K : ℝ)| ≤ (M : ℝ) * |(discr K : ℝ)| * H :=
    (le_mul_of_one_le_left (abs_nonneg _) a1).trans (le_mul_of_one_le_right (zero_le_one.trans hX) H1)
  obtain ⟨g, hg⟩ := h2 K M F H hM H1 hF hG ge
  have k := (hc _ hH).2
  generalize (M : ℝ) * |(discr K : ℝ)| * H = X at hDiscrLe hH hg k ⊢
  have hXNonneg := zero_le_one.trans hH
  have hOneLePoly : 1 ≤ X + (c₂ : ℝ) * X ^ c₂ := hH.trans (le_add_of_nonneg_right (by positivity))
  have hg' := fun α => BoundedIntegral.mono (hg α) (le_add_of_nonneg_left hXNonneg)
  beta_reduce at k
  generalize X + (c₂ : ℝ) * X ^ c₂ = Y at hOneLePoly hg' k
  have hPolyNonneg := zero_le_one.trans hOneLePoly
  obtain ⟨D, hDProp, hDCond, io⟩ := h3 K M F g Y hr.le hOneLePoly hF hG hg'
  obtain ⟨γ, t, t0, t1, htSpec, hγ⟩ := h1 K hr M D g hDProp io
  refine ⟨g * γ, t, t0, t1, htSpec, fun α => ?_⟩
  have mu := ((hoProp s N K F).2.2.2.1 d hF.isMultihomogeneous_action).1 g.val
  have q := (h4 K _ (Y + c₁ * (c₃ * Y ^ c₃ * X) ^ c₁) mu (hOneLePoly.trans (le_add_of_nonneg_right (by positivity)))).1 ((D : K) • γ.val)
    (fun α => BoundedIntegral.mono (hg' α) (le_add_of_nonneg_right (by positivity))) (fun i j => BoundedIntegral.mono (hγ i j) (le_add_of_nonneg_of_le hPolyNonneg
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (mul_le_mul hDCond hDiscrLe (abs_nonneg _) (by positivity)) _) c₁.cast_nonneg))) α
  rw [((hoProp s N K _).2.2.2.1 d mu).2.1, (hoProp s N K F).2.1, coeff_C_mul, ← Nat.cast_pow, ← Units.val_mul] at q
  refine ⟨⟨_, pow_pos hDProp _, le_trans ?_ k, q.1⟩, fun ι => le_trans ?_ (((q.2 ι).trans (le_add_of_nonneg_right (by positivity))).trans k)⟩
  · rw [Nat.cast_pow]
    exact le_add_of_nonneg_of_le (by positivity) (pow_le_pow_left₀ D.cast_nonneg hDCond _)
  · rw [map_mul, norm_mul, map_natCast, Complex.norm_natCast]
    exact le_mul_of_one_le_left (norm_nonneg _) (Nat.one_le_cast.2 (pow_pos hDProp _))

end ProjectiveVarieties2
