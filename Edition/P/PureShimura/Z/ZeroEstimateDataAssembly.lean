/- Reading edition
Combines uniform genus, projection, height, stabilizer and theta coordinate inputs to show
that for large exponents every point with exponentially small depth admits zero-estimate
data with polynomially bounded parameters.
-/

import P.PureShimura.A.AnalyticLocalCoordinateCharts
import P.PureShimura.P.ParametrizedThetaCharts
import P.PureShimura.B.BoundedSpanningIntegralBases
import P.PureShimura.C.ChartTranslationJacobianIdentity

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace PureShimura2.GeometricPointStabilizers.bigN
open Matrix Filter Metric PureShimura2.L PureShimura2.H
open PureShimura2.FunctionalTranscendence (ThetaCoordinateChange)
variable {D : Datum2} {κ : Type} [Fintype κ] {θ : Vec2 D.n ℝ → κ → ℂ} {𝒯 : Finset (Finset κ)}

open Polynomial in
theorem eventually_exists_zero_estimate_data (uniform_genus_bound_of_auxiliaries : UniformGenusBound) (smul_of_isIntegral : QuadraticProjectionBound) (hFinMod : FunctionalTranscendence.DefiningMatrixHeightBound) (cn : EntrywiseAnalyticAt.ProjectiveThetaImageInvariance) (lo : Z.DuplicationModelHeightLowerBound) (hLocal41 : ThetaRatioExponentialBounds) (uniform_point_stabilizer_bound : uniformPointStabilizerBound) (c : ThetaCoordinateChange D)
    (b : D.Base 3 θ 𝒯) : ∃ k : ℕ, ∀ P (c₀ : ℝ), 0 < c₀ → ∀ᶠ k₁ : ℕ in atTop, ∀ y V (B : ℕ) (X : ℝ), D.IntegralChangeOfBasis P c₀ y → D.TorsionMatrixCompatibility V y → D.PrimePowerOrbitLocalSpec V B →
      2 ≤ X → B ≤ X → Real.exp (-X) ≤ thetaMonomialSum D θ 𝒯 y → ∃ Y : ℕ, Y ≤ X ^ k₁ ∧ bigN θ V y (D.hFinMod V y) (Real.exp (X ^ k₁) ^ k) Y := by
  obtain ⟨k, st⟩ := exists_big_bound c
  obtain ⟨c₁, c₂, hConstantsSpec⟩ := exists_basis_certificates (D := D) uniform_point_stabilizer_bound
  obtain ⟨w, -, hw⟩ := b.full
  have hThetaCoord : ∀ i, D.IsAutomorphicForm 3 (w * 1) fun y => θ y i := fun i =>
    (hw 1 _).2 ⟨MvPolynomial.X i, MvPolynomial.isHomogeneous_X ℂ i, fun y _ => (MvPolynomial.eval_X i).symm⟩
  obtain ⟨-, -, -, -, holomorphic⟩ := hFinMod D c
  obtain ⟨m1, hPreimageMem, -⟩ := c.bij.2 _ (EntrywiseAnalyticAt.P.base_point_mem_domain (D := D))
  refine ⟨k, fun P c₀ c0 => ?_⟩
  obtain ⟨𝒞, fin, hCover⟩ := uniform_genus_bound_of_auxiliaries D P c₀ c0
  obtain ⟨A, hA⟩ := smul_of_isIntegral D P c₀ c0
  obtain ⟨K, hK⟩ := exists_nat_ge A
  refine ((eventually_all_finite fin (p := fun a (k₁ : ℕ) => ∀ y V (B : ℕ) (X : ℝ), y ∈ a.set → D.IntegralChangeOfBasis P c₀ y → D.TorsionMatrixCompatibility V y → D.PrimePowerOrbitLocalSpec V B →
    2 ≤ X → B ≤ X → Real.exp (-X) ≤ thetaMonomialSum D θ 𝒯 y → ∃ Y : ℕ, Y ≤ X ^ k₁ ∧ bigN θ V y (D.hFinMod V y) (Real.exp (X ^ k₁) ^ k) Y)).2
      fun a _ => ?_).mono fun k₁ h y V B X r => let ⟨a, ha, m⟩ := hCover y r; h a ha y V B X m r
  obtain ⟨E₀, co⟩ := exists_analytic_chart_with_jacobian_lower_bound (fun i => (holomorphic _).1 (b.holomorphic i).1) lo Z.Lattice5.chart_translation_jacobian (FunctionalTranscendence.WronskianJacobian.bounded_wronskian_power_expansion cayley_param_bijection lie_domain_chart_structure hFinMod) cn b hThetaCoord m1 a
  obtain ⟨C₂, C0, hCUpper⟩ := hLocal41 D κ θ 𝒯 b a
  obtain ⟨e, he⟩ := exists_pow_bound_polynomial (((C (K : ℝ) * X ^ 2 + 3) ^ c₁ + 2) ^ c₂ + (C (K : ℝ) * X ^ 2 + 3) ^ c₁ + (1 + C |E₀|) * (1 + (X + C C₂) * C C₂))
  simp only [eval_add, eval_mul, eval_pow, eval_C, eval_X, eval_ofNat, eval_one] at he
  filter_upwards [eventually_ge_atTop e] with k₁ hk y V B X m r o d hTwoLeX2 hPairBound15 dp
  replace he := (he X hTwoLeX2).trans (pow_le_pow_right₀ (by linarith) hk)
  generalize X ^ k₁ = Z at he ⊢
  obtain ⟨v, v1, v2⟩ := hA V y B r o d
  obtain ⟨n, t, t1, t2, hFamilyBound, hFamilySpec⟩ := hConstantsSpec V y (K * B ^ 2) o (rowSpans_of_integral o d.1 (fun i j => by
    exact_mod_cast (v1 i j).trans (mul_le_mul_of_nonneg_right hK (by positivity))) v2)
  have s1 : (((K * B ^ 2 + 3) ^ c₁ : ℕ) : ℝ) ≤ (K * X ^ 2 + 3) ^ c₁ := by push_cast; gcongr
  have s2 : ((((K * B ^ 2 + 3) ^ c₁ + 2) ^ c₂ : ℕ) : ℝ) ≤ ((K * X ^ 2 + 3) ^ c₁ + 2) ^ c₂ := by push_cast; gcongr
  generalize (K * B ^ 2 + 3) ^ c₁ = B₂ at s1 s2 t2
  generalize (B₂ + 2) ^ c₂ = Y at s2 t2
  have hNormYLe : ‖y‖ ≤ (X + C₂) * C₂ := by
    have a1 := (dp.trans (hCUpper y m).2).trans (mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp C₂] : C₂ ≤ Real.exp C₂)
      (Real.exp_pos _).le)
    rw [← Real.exp_add, Real.exp_le_exp] at a1
    rw [← div_le_iff₀ C0]
    linarith
  have hErrorMulLe := mul_le_mul (le_abs_self E₀) (add_le_add le_rfl hNormYLe : 1 + ‖y‖ ≤ _) (by positivity) (abs_nonneg E₀)
  have hErrorBoundNonneg : 0 ≤ |E₀| * (1 + (X + C₂) * C₂) := by positivity
  have hNormYNonneg := norm_nonneg y
  have hBTwoNonneg : (0 : ℝ) ≤ B₂ := B₂.cast_nonneg
  have hYNonneg : (0 : ℝ) ≤ Y := Y.cast_nonneg
  have hAddOneLeExp := Real.add_one_le_exp Z
  rw [add_mul 1, one_mul] at he
  refine ⟨Y, by linarith, st κ θ V y _ Y n t (by linarith) o (by linarith) (by linarith) t1 (fun l => ⟨(t2 l).1, fun i =>
    le_trans (by exact_mod_cast (t2 l).2.1 i) (by linarith : (B₂ : ℝ) ≤ _), (t2 l).2.2⟩) hFamilyBound hFamilySpec fun g hgMem hg => ?_⟩
  rw [← hPreimageMem] at hg
  obtain ⟨i₀, I, -, q⟩ := co g (Real.exp Z)⁻¹ (fun i v => Siegel2.F.embed2 θ i (g *ᵥ c.pt v)) hgMem (by rwa [hg]) (by
    rw [hg, ← Real.exp_neg]; exact Real.exp_le_exp.2 (by linarith)) fun _ _ _ => rfl
  exact ⟨i₀, I, q⟩

end PureShimura2.GeometricPointStabilizers.bigN
