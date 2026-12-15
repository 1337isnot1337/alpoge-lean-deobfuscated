/- Reading edition
Shows that projected lifted approximants built at the original scale and at the rescaled
configuration differ by at most 3/(4T), given compatible data and independence
assumptions.
-/

module

public import P.Zeta.P.ProductCompatibilityRescaling
public import P.Zeta.S.ShiftedCellGramSmallness
public import P.Zeta.I.IndependentShiftDistanceBound
public import P.Zeta.C.CommonScaleSupportExistence
public import P.Zeta.B.BinaryEntropyErrorBounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.ProductCompatibleRescaling

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone

theorem projections_close_across_scales (hS : BandApproximantExists) :
    ∃ c : ℕ, ∀ k : ℕ, c ≤ k →
      ∀ (w : ZeroEstimates.Setup2) (sc : InfiniteDepthScaling) (g : ExtendedGridPoint) (q₀ l L m : ℕ) (a : ℕ → ℝ → ℝ≥0) (q : ℕ) [NeZero q],
      ProductCompatibility c sc g q₀ l L m a q →
      ∀ (hG : 8 * sc.T ≤ sc.G) (he : 4 * sc.e ≤ ((4 * sc.T) ^ (k + 1))⁻¹),
      ProductCompatibility k (rescaleWithAdjustedGrowth sc k hG he) g q₀ l L m a q →
      ∀ (Q : ℕ) [NeZero Q], (q : ℝ) * sc.T ^ 10 ≤ Q → Real.log Q ≤ sc.T / 2 →
      ∀ (Q₀ : ℕ) [NeZero Q₀], (q : ℝ) * (rescaleWithAdjustedGrowth sc k hG he).T ^ 10 ≤ Q₀ →
        Real.log Q₀ ≤ (rescaleWithAdjustedGrowth sc k hG he).T / 2 →
      ∀ (J : w.VanishingWeights sc Q a) (J₀ : w.VanishingWeights (rescaleWithAdjustedGrowth sc k hG he) Q₀ a) (B : SampleDomain → ZMod Q) (B₀ : SampleDomain → ZMod Q₀)
        (X : SampleDomain → ZMod q), Uniform2 (pair2 B X) → Uniform2 (pair2 B₀ X) →
        dist (stabilizerProj X (J.Y (shift2 B (lift2 X)) ⊞₂ partitionValue w.A.toEquivariantModel B))
          (stabilizerProj X (J₀.Y (shift2 B₀ (lift2 X)) ⊞₂ partitionValue w.A.toEquivariantModel B₀)) ≤ 3 / (4 * sc.T) := by
  obtain ⟨cF, hF⟩ := ZetaTheory.SelectedCoordinatePairs.gram_shifted_cell_partition_small hS 6
  obtain ⟨auxiliaryOffset, hC⟩ := CommonSupportConstruction.exists_common_support hS
  refine ⟨cF + auxiliaryOffset, fun k hk w sc g q₀ l L m a q _ hLevelSet hG he hScaleAux Q _ hQ hLogQ Q₀ _ hQ2 hLogQZero J J₀ B B₀ X
    hBX hQTwoPrime => ?_⟩
  have hT : (100 : ℝ) ≤ sc.T := sc.hundred_le_T
  have hTPos : (0 : ℝ) < sc.T := by linarith
  have hTScaled : (rescaleWithAdjustedGrowth sc k hG he).T = 4 * sc.T := rfl
  have hQNonneg : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  have hQPos : (0 : ℝ) < Q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne Q)
  have hQZeroPos : (0 : ℝ) < Q₀ := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne Q₀)
  have hip : pairing2 (J.Y (shift2 B (lift2 X))) (partitionValue w.A.toEquivariantModel B) ≤ (sc.T ^ 6)⁻¹ := by
    obtain ⟨hR, hRLower6, hq₀, hQ0LeT, hLBound11, hL, hm, hst, hle, hon, hAdmissible22, hq, -⟩ :=
      hLevelSet.mono (show cF ≤ cF + auxiliaryOffset by omega)
    exact hF w sc g hR hRLower6 q₀ hq₀ hQ0LeT l L hLBound11 hL a m hm hst hle hon hAdmissible22 q hq Q hQ hLogQ J B X hBX
  have hShiftGramLe : pairing2 (J₀.Y (shift2 B₀ (lift2 X))) (partitionValue w.A.toEquivariantModel B₀) ≤ (sc.T ^ 6)⁻¹ := by
    obtain ⟨hR, hRLower6, hq₀, hQ0LeT, hLBound11, hL, hm, hst, hle, hon, hAdmissible22, hq, -⟩ :=
      hScaleAux.mono (show cF ≤ k by omega)
    refine (hF w _ g hR hRLower6 q₀ hq₀ hQ0LeT l L hLBound11 hL a m hm hst hle hon hAdmissible22 q hq Q₀ hQ2 hLogQZero J₀ B₀ X
      hQTwoPrime).trans ?_
    rw [hTScaled]
    exact inv_anti₀ (by positivity) (pow_le_pow_left₀ hTPos.le (by linarith) 6)
  obtain ⟨S, Q₂, hSSpec2, hST, hSUpper, hQTwoSpec, hQTwoBound, hQTwoAux, hFinalAux, ⟨J₂⟩, ⟨J', hJ'⟩, ⟨J₀', hJZeroSpec⟩⟩ :=
    hC k (by omega) w sc g q₀ l L m a q (hLevelSet.mono (by omega)) hG he hScaleAux Q hLogQ Q₀ hLogQZero J J₀
  haveI := hSSpec2
  obtain ⟨D, hD, hDIndep⟩ := AuxiliaryTheory.PrimeCoordinates.exists_nondegenerate_indep (ZMod Q₂) hBX.1
  obtain ⟨D₀, hDZeroNondegenerate, hComparisonAux⟩ := AuxiliaryTheory.PrimeCoordinates.exists_nondegenerate_indep (ZMod Q₂) hQTwoPrime.1
  have hTLeTenthPow : sc.T ≤ sc.T ^ 10 := le_self_pow₀ (by linarith) (by norm_num)
  have hQ' : (q : ℝ) * sc.T ^ 10 ≤ Q₀ :=
    le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hTPos.le (by rw [hTScaled]; linarith) 10) hQNonneg) hQ2
  have hFourQLeQ : 4 * (q : ℝ) ≤ Q := by nlinarith
  have hFourQLeQZero : 4 * (q : ℝ) ≤ Q₀ := by nlinarith
  have hr : (q : ℝ) / Q ≤ (sc.T ^ 10)⁻¹ := by
    rw [div_le_iff₀ hQPos, inv_mul_eq_div, le_div_iff₀ (by positivity)]
    exact hQ
  have hr₀ : (q : ℝ) / Q₀ ≤ (sc.T ^ 10)⁻¹ := by
    rw [div_le_iff₀ hQZeroPos, inv_mul_eq_div, le_div_iff₀ (by positivity)]
    exact hQ'
  obtain ⟨hU, hUCompanion⟩ := IndependentShiftEstimate.independent_shift_dist_le J' J₂ hBX hD hDIndep hQTwoBound hFinalAux hFourQLeQ (o := (sc.T ^ 6)⁻¹)
    (by rw [hJ']; exact hip)
  obtain ⟨hU₀, hUTwo⟩ := IndependentShiftEstimate.independent_shift_dist_le J₀' J₂ hQTwoPrime hDZeroNondegenerate hComparisonAux hQTwoAux hFinalAux hFourQLeQZero (o := (sc.T ^ 6)⁻¹)
    (by rw [hJZeroSpec]; exact hShiftGramLe)
  rw [hJ', hST] at hUCompanion
  rw [hJZeroSpec, hST] at hUTwo
  have hn := EntropyErrorArithmetic.entropy_error_le_three_eighths hT S.tPowInvPos.le hSUpper S.tauPos.le hQTwoSpec (div_nonneg hQNonneg hQPos.le) hr le_rfl
    (Real.log_natCast_nonneg Q) (by linarith)
  have hn₀ := EntropyErrorArithmetic.entropy_error_le_three_eighths hT S.tPowInvPos.le hSUpper S.tauPos.le hQTwoSpec (div_nonneg hQNonneg hQZeroPos.le) hr₀ le_rfl
    (Real.log_natCast_nonneg Q₀) (by rw [hTScaled] at hLogQZero; linarith)
  have e1 := StructuralData.projY_eq (shiftedProductFamily J₂ q) _ X hU
  have e2 := StructuralData.projY_eq (shiftedProductFamily J₂ q) _ X hU₀
  rw [offCoordinateLift_apply] at e1 e2
  have h1 := hUCompanion.trans hn
  have h2 := hUTwo.trans hn₀
  rw [← e1] at h1
  rw [← e2] at h2
  have h3 := (dist_triangle_right _ _ _).trans (add_le_add h1 h2)
  have h4 : 3 / (8 * sc.T) + 3 / (8 * sc.T) = 3 / (4 * sc.T) := by
    rw [← add_div, div_eq_div_iff (by positivity) (by positivity)]
    ring
  linarith

end ZetaTheory.ProductCompatibleRescaling
