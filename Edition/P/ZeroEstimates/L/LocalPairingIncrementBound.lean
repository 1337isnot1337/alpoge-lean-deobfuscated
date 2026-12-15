/- Reading edition
Combines two scaled local pairing bounds with a Gram estimate and generic fiber
approximation to bound the pairing increment from adding ε times a filtration.
-/

module
public import P.PrimeCoordinates.F.FrobeniusProjectiveFiltrationLimitPart2

@[expose] public section

noncomputable section
open scoped NNReal BigOperators
namespace ZeroEstimates.Field.LowerBound
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone LocalModels

variable {K : Type} [Field K] [Infinite K] {M : FiniteRankModel.{0} K} (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]

theorem auxiliary_structure_of_components (s : OnePoint K) (θ ε : ℝ≥0) (hThetaPos9 : 0 < θ) (hThetaLeOne : θ < 1) (hε : 0 < ε) {m o hThirdOpposite : ℝ}
    {z₀ y : M.F} {ζ : FrobeniusProjectiveFiltration p M}
    (h1 : m / θ - o ≤ ProjectiveFiltration.localPairing s (θ⁻¹ • z₀) ζ)
    (h2 : (ε / (1 - θ) : ℝ≥0) * norm2 y ^ 2 - o ≤ ProjectiveFiltration.localPairing s ((ε / (1 - θ)) • y) ζ)
    (h3 : pairing2 z₀ y ≤ m) (h4 : dist (ζ.eval2 s) y ≤ hThirdOpposite) :
    ε * norm2 y ^ 2 - o - norm2 z₀ * hThirdOpposite ≤ ProjectiveFiltration.localPairing s (z₀ ⊞₂ ε • y) ζ - ProjectiveFiltration.localPairing s z₀ ζ := by
  have hThetaCoeLtOne : (θ : ℝ) < 1 := by exact_mod_cast hThetaLeOne
  have hThetaRealPos2 : (0 : ℝ) < θ := by exact_mod_cast hThetaPos9
  have hsub : ((1 - θ : ℝ≥0) : ℝ) = 1 - θ := NNReal.coe_sub hThetaLeOne.le
  have hOneSubThetaNeZero : (1 - θ : ℝ≥0) ≠ 0 := by
    intro h
    have := congrArg (fun a : ℝ≥0 => (a : ℝ)) h
    simp only [hsub, NNReal.coe_zero] at this
    linarith
  have ht : (1 - (θ : ℝ)) ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hA : (1 - (1 - (θ : ℝ))).toNNReal = θ := by
    rw [sub_sub_cancel]; exact Real.toNNReal_coe
  have hB : (1 - (θ : ℝ)).toNNReal = 1 - θ := by
    rw [← hsub]; exact Real.toNNReal_coe
  have hInterpolationEq : CompleteCATZeroSpace.interp (θ⁻¹ • z₀) ((ε / (1 - θ)) • y) (1 - (θ : ℝ)) = z₀ ⊞₂ ε • y := by
    rw [MetricCone.geodesic_eq_smul_box _ _ ht, hA, hB, smul_smul, smul_smul, mul_inv_cancel₀ hThetaPos9.ne',
      mul_div_cancel₀ _ hOneSubThetaNeZero, one_smul]
  have hcon := ProjectiveFiltration.local_pairing_concave (ξ := ζ) (s := s) (θ⁻¹ • z₀) ((ε / (1 - θ)) • y) (1 - (θ : ℝ)) ht
  simp only [sub_sub_cancel] at hcon
  rw [hInterpolationEq] at hcon
  have hFiberEstimate := ProjectiveFiltration.local_pairing_le_fiber_gram (ξ := ζ) (s := s) (z := z₀)
  have hlip := MetricCone.inner_sub_le_norm_mul_dist z₀ (ζ.eval2 s) y
  have hNormMulDistLe : norm2 z₀ * dist (ζ.eval2 s) y ≤ norm2 z₀ * hThirdOpposite :=
    mul_le_mul_of_nonneg_left h4 (MetricCone.normOf_nonneg z₀)
  have hc : ((ε / (1 - θ) : ℝ≥0) : ℝ) = (ε : ℝ) / (1 - θ) := by
    rw [NNReal.coe_div, hsub]
  rw [hc] at h2
  have e1 : (θ : ℝ) * (m / θ - o) = m - θ * o := by
    field_simp
  have e2 : (1 - (θ : ℝ)) * ((ε : ℝ) / (1 - θ) * norm2 y ^ 2 - o) = ε * norm2 y ^ 2 - (1 - θ) * o := by
    have : (1 - (θ : ℝ)) ≠ 0 := by linarith
    field_simp
  have hThetaMulLe := mul_le_mul_of_nonneg_left h1 hThetaRealPos2.le
  have hOneSubThetaMulLe := mul_le_mul_of_nonneg_left h2 (by linarith : (0 : ℝ) ≤ 1 - θ)
  rw [e1] at hThetaMulLe
  rw [e2] at hOneSubThetaMulLe
  linarith

end ZeroEstimates.Field.LowerBound
