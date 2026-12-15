/- Reading edition
Shows that the sphere cap band profile vanishes at nonzero depths and bounds its total
weight by the band parameter and the prime-power setup bound.
-/

module
public import P.AuxiliaryBounds.S.SphereCapPrimePowerModulusConditions
public import P.AuxiliaryBounds.P.PrimePowerSetupBounds

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal BigOperators NumberField

namespace ZeroEstimates.Field.Quantitative2.LowerBound

open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone LocalModels ZeroEstimates ZeroEstimates.Field ZeroEstimates.Field.Quantitative2

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace BandWeightBounds

theorem band_profile_eq_zero_of_depth_ne_zero (g : ExtendedGridPoint) (iA : ℕ) (Q : ℝ) {m : ℕ} (hm : m ≠ 0) (μ : ℝ) :
    interiorBandProfile g iA Q m μ = 0 := by
  simp [interiorBandProfile, ExtendedGridPoint.bandIndicatorProfile, hm]

theorem band_total_weight_le_parameter (g : ExtendedGridPoint) (iA n : ℕ) {Q : ℝ} (hQ : 1 ≤ Q) :
    totalWeight5 n (interiorBandProfile g iA Q) ≤ Q := by
  obtain ⟨-, -, hle, hsupp⟩ := interior_band_profile_bounds g iA hQ
  set lo := gridValue g (iA + 1) with hlo
  set hi := gridValue g iA * Q * Real.exp (-g.η) with hhi
  have hb := g.beta_pos
  have hLoPos : 0 < lo := mul_pos hb (Real.exp_pos _)
  have hQNonneg : (0 : ℝ) ≤ Q := by linarith
  have hHiLeLoMulQ : hi ≤ lo * Q := by
    have h1 : Real.exp ((iA : ℝ) * g.η) * Real.exp (-g.η) ≤ Real.exp (((iA + 1 : ℕ) : ℝ) * g.η) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      push_cast
      nlinarith [g.eta_pos]
    have hBetaQNonneg : 0 ≤ g.β * Q := mul_nonneg hb.le hQNonneg
    simp only [hhi, hlo, gridValue]
    calc g.β * Real.exp ((iA : ℝ) * g.η) * Q * Real.exp (-g.η)
        = g.β * Q * (Real.exp ((iA : ℝ) * g.η) * Real.exp (-g.η)) := by ring
      _ ≤ g.β * Q * Real.exp (((iA + 1 : ℕ) : ℝ) * g.η) := mul_le_mul_of_nonneg_left h1 hBetaQNonneg
      _ = g.β * Real.exp (((iA + 1 : ℕ) : ℝ) * g.η) * Q := by ring
  set G : ℝ → ℝ := (Set.Ioc lo hi).indicator (fun _ => lo⁻¹) with hGEq2
  have hGNonneg : ∀ μ, 0 ≤ G μ := fun μ => Set.indicator_nonneg (fun _ _ => inv_nonneg.mpr hLoPos.le) μ
  have hnn : ∀ μ, 0 ≤ (interiorBandProfile g iA Q 0 μ : ℝ) / μ := by
    intro μ
    by_cases h0 : interiorBandProfile g iA Q 0 μ = 0
    · simp [h0]
    · have hμ : 0 < μ := hLoPos.trans (hsupp 0 μ h0).1
      exact div_nonneg (NNReal.coe_nonneg _) hμ.le
  have hRatioLeG : ∀ μ, (interiorBandProfile g iA Q 0 μ : ℝ) / μ ≤ G μ := by
    intro μ
    by_cases h0 : interiorBandProfile g iA Q 0 μ = 0
    · simpa [h0] using hGNonneg μ
    · obtain ⟨h1, h2⟩ := hsupp 0 μ h0
      have hμ : 0 < μ := hLoPos.trans h1
      have hmem : μ ∈ Set.Ioc lo hi := ⟨h1, h2⟩
      rw [hGEq2, Set.indicator_of_mem hmem]
      have ha : (interiorBandProfile g iA Q 0 μ : ℝ) ≤ 1 := by exact_mod_cast hle 0 μ
      calc (interiorBandProfile g iA Q 0 μ : ℝ) / μ ≤ 1 / μ := div_le_div_of_nonneg_right ha hμ.le
        _ ≤ 1 / lo := one_div_le_one_div_of_le hLoPos h1.le
        _ = lo⁻¹ := one_div lo
  have hGIntegrable : Integrable G := by
    rw [hGEq2]
    exact (integrableOn_const (by simp [Real.volume_Ioc])).integrable_indicator measurableSet_Ioc
  have hIntegralEq : ∫ μ, G μ = volume.real (Set.Ioc lo hi) * lo⁻¹ := by
    rw [hGEq2, integral_indicator_const _ measurableSet_Ioc, smul_eq_mul]
  have hvol : volume.real (Set.Ioc lo hi) ≤ lo * Q := by
    rw [Real.volume_real_Ioc]
    exact max_le (by linarith) (mul_nonneg hLoPos.le hQNonneg)
  have hIntegralLe : ∫ μ in Set.Ioi (0 : ℝ), (interiorBandProfile g iA Q 0 μ : ℝ) / μ ≤ Q := by
    calc ∫ μ in Set.Ioi (0 : ℝ), (interiorBandProfile g iA Q 0 μ : ℝ) / μ
        ≤ ∫ μ in Set.Ioi (0 : ℝ), G μ :=
          integral_mono_of_nonneg (Filter.Eventually.of_forall hnn) hGIntegrable.integrableOn
            (Filter.Eventually.of_forall hRatioLeG)
      _ ≤ ∫ μ, G μ := setIntegral_le_integral hGIntegrable (Filter.Eventually.of_forall hGNonneg)
      _ = volume.real (Set.Ioc lo hi) * lo⁻¹ := hIntegralEq
      _ ≤ lo * Q * lo⁻¹ := mul_le_mul_of_nonneg_right hvol (inv_nonneg.mpr hLoPos.le)
      _ = Q := by field_simp
  unfold totalWeight5
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simpa using hQNonneg
  · rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr hn)]
    · exact hIntegralLe
    · intro m _ hm
      simp [band_profile_eq_zero_of_depth_ne_zero g iA Q hm]

end BandWeightBounds

namespace SwapMoments

theorem band_total_weight_le_setup_bound {w : Setup2 L} {c cF : ℕ} {sc : InfiniteDepthScaling} {g : ExtendedGridPoint} {cardBound : ℝ} {σ : L ≃ₐ[ℚ] L} {p : Place2 L}
    {κ : Type} [Fintype κ] [DecidableEq κ] (K : PrimePowerSetup w c cF sc g cardBound σ p κ) (α : κ) :
    totalWeight5 sc.n (interiorBandProfile g (K.iA α) (residuePrimePower p)) ≤ cardBound := by
  obtain ⟨-, hQLower, hLogQ, -⟩ := PrimePowerSetupBounds.gamma_lower_bound_and_prime_bounds K
  exact (BandWeightBounds.band_total_weight_le_parameter g (K.iA α) sc.n hQLower).trans hLogQ

end SwapMoments

end ZeroEstimates.Field.Quantitative2.LowerBound
