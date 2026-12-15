/- Reading edition
Bounds the norm of a gathered element by Z² for nondegenerate input satisfying the profile
and modulus size conditions.
-/

module
public import P.Zeta.G.GatherConcentrationEstimates
public import P.Zeta.G.GatheredProfileGeometry
public import P.Zeta.T.TopModulusProfileSizeBounds

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZetaTheory.ZeroDensityData2.ExistenceBounds.GatherNormEstimates
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone CompleteCATZeroSpace ZeroEstimates ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem norm_gather_at_le_scale : ∃ c : ℕ, ∀ E : ZeroDensityData2 L, E.withinBounds c →
    ∀ (m q : ℕ) [NeZero q] (a : GaloisWeightFamily L) (X : SampleDomain → ResidueVector E.w.D q), E.SizeParams m a q → Uniform2 X →
      norm2 (E.ℛ.evalOrZero a q X) ≤ E.Z ^ 2 := by
  obtain ⟨cG, hG⟩ := profile_self_pairing_le_cube (L := L)
  refine ⟨cG + 2, ?_⟩
  intro E hE m q _ a X hF hX
  have hTwoLeParam : 2 ≤ E.depth6 := le_trans (by omega) hE.1
  have hShiftChainA : ShiftChainCondition E.w E.sc E.depth6 E.B m a := ⟨hF.1, hF.2.1, E.g, E.width_params_exist, E.hAdmit, hF.2.2.2.1⟩
  have h1 := ZetaTheory.RealizationSystem.abs_gram_gather_sub_profile_gram_le E.ℛ (by omega) hTwoLeParam hShiftChainA hShiftChainA hF.2.2.2.2 hX
  rw [MetricCone.inner_self] at h1
  have hAbsUpper := (abs_le.mp h1).2
  have hOneLeT : (1 : ℝ) ≤ E.sc.T := le_trans (by norm_num) E.sc.hundred_le_T
  have hEMulTSqLeOne : E.sc.e * E.sc.T ^ 2 ≤ 1 := by
    have he : E.sc.e ≤ (E.sc.T ^ E.depth6)⁻¹ := E.width_params_exist.1.1.1
    have hp : E.sc.T ^ 2 ≤ E.sc.T ^ E.depth6 := pow_le_pow_right₀ hOneLeT hTwoLeParam
    have hpos : 0 < E.sc.T ^ E.depth6 := by positivity
    calc E.sc.e * E.sc.T ^ 2 ≤ (E.sc.T ^ E.depth6)⁻¹ * E.sc.T ^ E.depth6 :=
          mul_le_mul he hp (by positivity) (inv_nonneg.mpr hpos.le)
      _ = 1 := inv_mul_cancel₀ hpos.ne'
  have hg := hG E (ZeroDensityData2.withinBounds.mono (by omega) hE) m a hF.2.2.2.1 hF.2.2.1
  have hHundredLeZ : (100 : ℝ) ≤ E.Z := E.hundred_le
  have hOneLeZCube : (1 : ℝ) ≤ E.Z ^ 3 := one_le_pow₀ (by linarith)
  have hZCubeMulHundredLe : E.Z ^ 3 * 100 ≤ E.Z ^ 3 * E.Z :=
    mul_le_mul_of_nonneg_left hHundredLeZ (pow_nonneg (by linarith) 3)
  have hsq : norm2 (E.ℛ.evalOrZero a q X) ^ 2 ≤ (E.Z ^ 2) ^ 2 := by
    have h4 : (E.Z ^ 2) ^ 2 = E.Z ^ 3 * E.Z := by ring
    rw [h4]
    nlinarith
  exact (pow_le_pow_iff_left₀ (MetricCone.normOf_nonneg _) (by positivity) two_ne_zero).1 hsq

end ZetaTheory.ZeroDensityData2.ExistenceBounds.GatherNormEstimates

end
