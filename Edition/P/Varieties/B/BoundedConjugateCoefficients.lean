/- Reading edition
Proves that forms admit conjugates with bounded coefficients, combining the action laws, a
size versus height comparison, and local input estimates to control constants.
-/

import P.Varieties.D.DirectionsIncludedBundle
import P.Varieties.M.ModelHeightBoundAssembly

set_option autoImplicit false
noncomputable section
namespace ProjectiveVarieties2
open MvPolynomial NumberField Module
open SmoothHypersurfaces2 (IntegralSize Size2)
open SmoothHypersurfaces2.IntegralCoefficientDescent (HasNonnegativePolynomialGrowth)

theorem bounded_conjugate_coefficients : DirectionsIncluded → BoundedConjugateCoefficients := by
  intro o s N n d a b c₀ ha
  have hFormula := o.linearSubst4
  have sh := o.sizeHeightComparison
  obtain ⟨c₁, h1⟩ := o.localInput c₀
  obtain ⟨c₆, hC6⟩ := o.reductionLemma2.2 s N d
  obtain ⟨c₂, c₃, c₄, hConst, h3⟩ := BoundedIntegral.exists_gl_descent_integral_size_bound hFormula sh o.sectionFamily_exists o.combineInputs o.pointCriterion o.separationCriterion o.rootSizeReduction o.eq_one_of_inertia_finite_order o.reductionLemma2 ha b s N n d c₁
  have hBoxBound : HasNonnegativePolynomialGrowth fun X => (c₆ : ℝ) * X ^ c₆ := (HasNonnegativePolynomialGrowth.const c₆).mul (HasNonnegativePolynomialGrowth.identity2.pow c₆)
  have hConstPow := (HasNonnegativePolynomialGrowth.const c₃).mul (hBoxBound.pow c₃)
  obtain ⟨c, hc⟩ := (HasNonnegativePolynomialGrowth.const c₂).mul ((hBoxBound.add (((((HasNonnegativePolynomialGrowth.const hConst).mul (((HasNonnegativePolynomialGrowth.const 1).add hConstPow).pow (c₁ * (N * N)))).mul
    ((HasNonnegativePolynomialGrowth.const c₄).mul (hBoxBound.pow c₄))).mul HasNonnegativePolynomialGrowth.identity2).mul hConstPow)).pow c₂)
  refine ⟨c, ?_⟩
  intro K _ _ M F H hM H1 hF hG ⟨L, _, _, _, g, hL, hG2⟩
  obtain ⟨L', _, _, _, hExt, hL'⟩ := h1 L hL
  letI : Algebra K L' := ((algebraMap L L').comp (algebraMap K L)).toAlgebra
  have eK : algebraMap K L' = (algebraMap L L').comp (algebraMap K L) := rfl
  have a1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have a2 : (1 : ℝ) ≤ |(discr K : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero K)
  have hX := one_le_mul_of_one_le_of_one_le a1 a2
  have hH := one_le_mul_of_one_le_of_one_le hX H1
  have l1 : H ≤ (M : ℝ) * |(discr K : ℝ)| * H := le_mul_of_one_le_left (zero_le_one.trans H1) hX
  have hLeMulH : (M : ℝ) * |(discr K : ℝ)| ≤ (M : ℝ) * |(discr K : ℝ)| * H := le_mul_of_one_le_right (zero_le_one.trans hX) H1
  have hS : ∀ α, Size2 ((M : ℝ) * |(discr K : ℝ)| * H) ((linearSubst4 g.val (map (algebraMap K L) F)).coeff α) := fun α =>
    ⟨(hG2 α).1.imp fun _ k => ⟨k.1, k.2.1.trans l1, k.2.2⟩, fun ι => ((hG2 α).2 ι).trans l1⟩
  have hF' : IsMultihomogeneous d (map (algebraMap K L') F) := ((hFormula s N K F).2.2.2.2.2.1 L' _).2.2.2.2 d hF.isMultihomogeneous_action
  let g' : GL (Fin N) L' := Matrix.GeneralLinearGroup.map (algebraMap L L') g
  have e1 : linearSubst4 g'.val (map (algebraMap K L') F) = map (algebraMap L L') (linearSubst4 g.val (map (algebraMap K L) F)) := by
    rw [((hFormula s N L _).2.2.2.2.2.1 L' _).1, map_map, eK]
    rfl
  obtain ⟨t, ht, hTSpec, hT⟩ := (hC6 L' (linearSubst4 g'.val (map (algebraMap K L') F)) _ (((hFormula s N L' _).2.2.2.1 d hF').1 _) hH).2 hF.pos (by
    intro α
    rw [e1, coeff_map]
    exact ((sh L _).2.2 L' _).1.2 (hS α))
  have hb' : (t : L') ≠ 0 := Nat.cast_ne_zero.2 ht.ne'
  let h : GL (Fin N) L' := ⟨(t : L') • g'.val, (t : L')⁻¹ • (g'⁻¹).val, by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hb', one_smul, Units.mul_inv], by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hb', one_smul, Units.inv_mul]⟩
  rw [← ((hFormula s N L' _).2.2.2.1 d hF').2.1] at hT
  obtain ⟨γ, hγ⟩ := h3 K L' M _ F h hL' hM (le_trans (by exact_mod_cast ht) hTSpec) hF hG hT
  refine ⟨γ, fun α => BoundedIntegral.mono (hγ α) (le_trans ?_ (hc _ hH).2)⟩
  have hHNonneg := zero_le_one.trans hH
  have hXNonneg := zero_le_one.trans hX
  generalize (M : ℝ) * |(discr K : ℝ)| * H = X at hLeMulH hHNonneg ⊢
  generalize (M : ℝ) * |(discr K : ℝ)| = Y at hLeMulH hXNonneg ⊢
  refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hLeMulH (by positivity)) (by positivity))) _) c₂.cast_nonneg

end ProjectiveVarieties2
