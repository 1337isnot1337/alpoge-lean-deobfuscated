/- Reading edition
P.M61043 · Why does a sum of integer levels approximate the quartic kernel?

Let m = 4(B₁ + 1) with B₁ ≥ 2, and μ > 0. The quartic kernel is Q(μ) = (1 − max(1 − μ, 0)⁴)/μ. The
levels are c_a = aΩ/A for a = 1, …, A (source line 15), where Ω = 6 log m is `profileHeightBound
B₁`.

Sum of depths (17–87). For A > 0,
  |(Ω/A) Σ_a depth(c_a)/μ − (m/96) Q(μ)| ≤ (1 + mΩ/A) min(1, 1/μ).
· By P.M22506 the integral of the depth over all c > 0 is (m/96) μ Q(μ).
· The depth is nonincreasing in c. So the sum over the right ends of the grid steps is at most the
  integral from 0 to Ω, and falls short of it by at most one step times the depth at 0. That is at
  most (Ω/A) · m min(μ, 1)/8.
· The part of the integral beyond Ω is at most min(μ, 1), because Ω ≥ log m.
· The total error is at most (1 + mΩ/A) min(μ, 1). Dividing by μ gives the claim.

Sum of integers (89–130). Let A ≥ m and let L_a be the integer `importedProjectiveLevelBound` at
c_a. By P.M37907, depth(c_a)/μ ≤ L_a ≤ depth(c_a)/μ + 6. Replacing the A quotients by the L_a
changes the weighted sum by at most 6Ω, and mΩ/A ≤ Ω. Therefore
  |(Ω/A) Σ_a L_a − (m/96) Q(μ)| ≤ 7Ω + 1.
The main term is at most m/24, since Q(μ) ≤ 4 (P.M32979). The error bound grows only like log m.
-/

module
public import P.ZeroEstimates.P.ProjectiveLevelCountAndDepth
public import P.ZeroEstimates.D.DepthIntegralAndEnvelopeDecomposition
public import P.ZeroEstimates.Q.QuarticKernelProductMonotonicity
public import P.ZeroEstimates.A.AntitoneIntegralSumBounds

@[expose] public section

noncomputable section
namespace ZeroEstimates.RectangleRepresentation

open ZeroEstimates.ThresholdIteration MeasureTheory Set ZeroEstimates.AntitoneIntegralBounds
open scoped ENNReal

def heightGridLevel (B₁ A a : ℕ) : ℝ := a * profileHeightBound B₁ / A

theorem depth_grid_sum_error_le {B₁ A : ℕ} (hB₁ : 2 ≤ B₁) (hA : 0 < A) {μ : ℝ} (hμ : 0 < μ) :
    |profileHeightBound B₁ / A * ∑ a ∈ Finset.Icc 1 A, depth (rectangleScale B₁) (heightGridLevel B₁ A a) μ / μ -
        rectangleScale B₁ / 96 * quarticKernel μ| ≤
      (1 + rectangleScale B₁ * profileHeightBound B₁ / A) * min 1 (1 / μ) := by
  have hA' : (0 : ℝ) < A := by exact_mod_cast hA
  have hNumericAux : (12 : ℝ) ≤ (rectangleScale B₁ : ℝ) := by
    have : (2 : ℝ) ≤ B₁ := by exact_mod_cast hB₁
    simp only [rectangleScale]; push_cast; linarith
  have hm : (0 : ℝ) < rectangleScale B₁ := by linarith
  have hLogScalePos : 0 < Real.log (rectangleScale B₁ : ℝ) := Real.log_pos (by linarith)
  have hPos22 : 0 < profileHeightBound B₁ := by unfold profileHeightBound; positivity
  have hLogLeCutoff : Real.log (rectangleScale B₁ : ℝ) ≤ profileHeightBound B₁ := by unfold profileHeightBound; linarith
  have hf : Antitone fun c => depth (rectangleScale B₁) c μ := depth_antitone_level hm μ
  have hDepthNonneg : ∀ c, 0 ≤ depth (rectangleScale B₁) c μ := fun c => ENNReal.toReal_nonneg
  set h := profileHeightBound B₁ / A with hHEq3
  have hh : 0 ≤ h := by positivity
  have hAMulHEqEndpoint : (A : ℝ) * h = profileHeightBound B₁ := by rw [hHEq3]; field_simp
  obtain ⟨hR1, hRiemannUpper⟩ := antitone_integral_grid_bounds hf hh A
  rw [hAMulHEqEndpoint] at hR1 hRiemannUpper
  set F : ℕ → ℝ := fun k => depth (rectangleScale B₁) ((k : ℝ) * h) μ with hF
  set T := ∑ k ∈ Finset.range A, F (k + 1) with hT
  have hMulTLeIntegral : h * T ≤ ∫ c in (0 : ℝ)..profileHeightBound B₁, depth (rectangleScale B₁) c μ := hR1
  have hSumFEq : ∑ k ∈ Finset.range A, F k = T + F 0 - F A := by
    have := Finset.sum_range_sub' F A
    rw [Finset.sum_sub_distrib] at this
    linarith
  have hIntegralLeEndpointSum : ∫ c in (0 : ℝ)..profileHeightBound B₁, depth (rectangleScale B₁) c μ ≤ h * (T + F 0 - F A) := by
    rw [← hSumFEq]; exact hRiemannUpper
  have hF0 : F 0 ≤ (rectangleScale B₁ : ℝ) * min μ 1 / 8 := by
    simp only [hF]; exact depth_le_mul_min_div hm hμ
  have hFANonneg : 0 ≤ F A := hDepthNonneg _
  have hint := integrableOn_depth hm hμ
  have hsplit : ∫ c in Ioi 0, depth (rectangleScale B₁) c μ =
      (∫ c in (0 : ℝ)..profileHeightBound B₁, depth (rectangleScale B₁) c μ) +
        ∫ c in Ioi (profileHeightBound B₁), depth (rectangleScale B₁) c μ := by
    rw [intervalIntegral.integral_of_le hPos22.le, ← setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
      (hint.mono_set Ioc_subset_Ioi_self) (hint.mono_set (Ioi_subset_Ioi hPos22.le)),
      Ioc_union_Ioi_eq_Ioi hPos22.le]
  have hTailIntegralNonneg : 0 ≤ ∫ c in Ioi (profileHeightBound B₁), depth (rectangleScale B₁) c μ :=
    setIntegral_nonneg measurableSet_Ioi (fun c _ => hDepthNonneg c)
  have hDepthEstimate := integral_depth_tail_le (by linarith : (1 : ℝ) ≤ rectangleScale B₁) hμ hLogLeCutoff
  have hMuIdentity := integral_depth_eq_quartic hm hμ
  rw [← mul_quarticKernel_eq μ] at hMuIdentity
  have hsum : ∑ a ∈ Finset.Icc 1 A, depth (rectangleScale B₁) (heightGridLevel B₁ A a) μ / μ = T / μ := by
    rw [← Finset.sum_div, sum_Icc_one_eq_sum_range_succ2]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [hF, heightGridLevel, hHEq3]
    congr 1; push_cast; ring
  rw [hsum]
  have hMinInvEqDiv : min 1 (1 / μ) = min μ 1 / μ := by rw [← min_div_div_right hμ.le, div_self hμ.ne']
  have hScaleDivAEqMulH : (rectangleScale B₁ : ℝ) * profileHeightBound B₁ / A = rectangleScale B₁ * h := by rw [hHEq3]; ring
  rw [hMinInvEqDiv, hScaleDivAEqMulH]
  have hAbsMulTErrorLe : |h * T - μ * ((rectangleScale B₁ : ℝ) / 96 * quarticKernel μ)| ≤
      (1 + rectangleScale B₁ * h) * min μ 1 := by
    have e : μ * ((rectangleScale B₁ : ℝ) / 96 * quarticKernel μ) = ∫ c in Ioi 0, depth (rectangleScale B₁) c μ := by
      rw [hMuIdentity]; ring
    rw [e, hsplit, abs_le]
    have hp : 0 ≤ (rectangleScale B₁ : ℝ) * h * min μ 1 := by positivity
    have hMulFZeroLe : h * F 0 ≤ h * ((rectangleScale B₁ : ℝ) * min μ 1 / 8) := mul_le_mul_of_nonneg_left hF0 hh
    have hMulFNonneg : 0 ≤ h * F A := mul_nonneg hh hFANonneg
    have e2 : h * (T + F 0 - F A) = h * T + h * F 0 - h * F A := by ring
    have hMinProductExpand : (1 + (rectangleScale B₁ : ℝ) * h) * min μ 1 = min μ 1 + (rectangleScale B₁ : ℝ) * h * min μ 1 := by ring
    have hScaleMinRearrange : h * ((rectangleScale B₁ : ℝ) * min μ 1 / 8) = (rectangleScale B₁ : ℝ) * h * min μ 1 / 8 := by ring
    rw [hMinProductExpand]
    constructor <;> linarith
  have hNormalizedDiffEq : h * (T / μ) - (rectangleScale B₁ : ℝ) / 96 * quarticKernel μ =
      (h * T - μ * ((rectangleScale B₁ : ℝ) / 96 * quarticKernel μ)) / μ := by
    field_simp
  rw [hNormalizedDiffEq, abs_div, abs_of_pos hμ, mul_div_assoc']
  exact div_le_div_of_nonneg_right hAbsMulTErrorLe hμ.le

theorem integer_level_grid_sum_error_le {B₁ A : ℕ} (hB₁ : 2 ≤ B₁) (hA : rectangleScale B₁ ≤ A) {μ : ℝ}
    (hμ : 0 < μ) :
    |profileHeightBound B₁ / A * ∑ a ∈ Finset.Icc 1 A, (importedProjectiveLevelBound B₁ (heightGridLevel B₁ A a) μ : ℝ) -
        rectangleScale B₁ / 96 * quarticKernel μ| ≤ 7 * profileHeightBound B₁ + 1 := by
  have hNumericAux := twelve_le_scale hB₁
  have hScaleLeA : (rectangleScale B₁ : ℝ) ≤ A := by exact_mod_cast hA
  have hA' : (0 : ℝ) < A := by linarith
  have hAPos : 0 < A := by exact_mod_cast hA'
  have hPos22 := log_scale_factor_pos hB₁
  have key := depth_grid_sum_error_le hB₁ hAPos hμ
  have hDepthRatioComparison : ∀ a ∈ Finset.Icc 1 A,
      depth (rectangleScale B₁) (heightGridLevel B₁ A a) μ / μ ≤ importedProjectiveLevelBound B₁ (heightGridLevel B₁ A a) μ ∧
        (importedProjectiveLevelBound B₁ (heightGridLevel B₁ A a) μ : ℝ) ≤ depth (rectangleScale B₁) (heightGridLevel B₁ A a) μ / μ + 6 := by
    intro a _
    have hc : 0 ≤ heightGridLevel B₁ A a := by unfold heightGridLevel; positivity
    have h1 := depth_le_mul_level_bound hB₁ hc hμ
    have h2 := mul_level_bound_le_depth_add_six_mul hB₁ hc hμ
    constructor
    · rw [div_le_iff₀ hμ]; linarith
    · rw [div_add' _ _ _ hμ.ne', le_div_iff₀ hμ]; linarith
  set depthRatioSum := ∑ a ∈ Finset.Icc 1 A, depth (rectangleScale B₁) (heightGridLevel B₁ A a) μ / μ with hDCondition
  set L := ∑ a ∈ Finset.Icc 1 A, (importedProjectiveLevelBound B₁ (heightGridLevel B₁ A a) μ : ℝ) with hL
  have hs1 : depthRatioSum ≤ L := Finset.sum_le_sum fun a ha => (hDepthRatioComparison a ha).1
  have hLLeSumAddSixA : L ≤ depthRatioSum + A * 6 := by
    have := Finset.sum_le_sum fun a ha => (hDepthRatioComparison a ha).2
    rw [Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul] at this
    exact this
  set Ω := profileHeightBound B₁ with hOmegaDef
  have hc1 : Ω / A * depthRatioSum ≤ Ω / A * L := mul_le_mul_of_nonneg_left hs1 (by positivity)
  have hScaledLLeSumAddSixOmega : Ω / A * L ≤ Ω / A * depthRatioSum + 6 * Ω := by
    have := mul_le_mul_of_nonneg_left hLLeSumAddSixA (by positivity : 0 ≤ Ω / A)
    have e : Ω / A * (depthRatioSum + A * 6) = Ω / A * depthRatioSum + 6 * Ω := by field_simp
    linarith
  have hMinInvLeOne : min 1 (1 / μ) ≤ 1 := min_le_left _ _
  have hMinInvNonneg : 0 ≤ min 1 (1 / μ) := le_min zero_le_one (by positivity)
  have hScaleOmegaDivALe : (rectangleScale B₁ : ℝ) * Ω / A ≤ Ω := by
    rw [div_le_iff₀ hA']; nlinarith
  have hE : (1 + (rectangleScale B₁ : ℝ) * Ω / A) * min 1 (1 / μ) ≤ 1 + Ω := by
    have h0 : 0 ≤ (rectangleScale B₁ : ℝ) * Ω / A := by positivity
    nlinarith
  rw [abs_le] at key ⊢
  constructor <;> linarith [key.1, key.2]

end ZeroEstimates.RectangleRepresentation
