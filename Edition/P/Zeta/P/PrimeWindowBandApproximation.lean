/- Reading edition
Uses band approximant existence to construct approximations for decreasing profiles
supported on consecutive bands, with controlled norm, Gram pairing, and path errors.
Warning: `hLevelSet` is the tuple of product compatibility hypotheses, not a level set.
-/

module

public import P.Zeta.C.CellStableGradedFamily
public import P.ZeroEstimates.W.WeightPairingNormEstimates
public import P.ZeroEstimates.C.ComponentStatementsForMainAssembly
public import P.Zeta.P.PrimePowerApproximationConditions
public import P.Zeta.C.CalibrationAndRescalingExistence
public import P.Zeta.P.ProjectionDistanceBounds
public import P.Zeta.C.CrossScaleProjectionComparison
public import P.Zeta.P.ProjectedLiftNormEstimates

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.SelectedCoordinatePairs

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone

theorem exists_band_approx_with_estimates (hS : BandApproximantExists) :
    ∃ c : ℕ, ∀ (w : ZeroEstimates.Setup2) (sc : InfiniteDepthScaling) (g : ExtendedGridPoint), ScaleConditions2 c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ q₀ : ℕ, q₀.Prime → (q₀ : ℝ) ≤ sc.T →
    ∀ l L : ℕ, l + L ≤ g.K → Real.exp (L * g.η) ≤ q₀ * (1 - 1 / sc.T) →
    ∀ (a : ℕ → ℝ → ℝ≥0) (m : ℕ), m ≤ sc.n → IsDecreasingProfile m a → (∀ j μ, a j μ ≤ 1) → g.IsBandConstant a →
      (∀ j μ, a j μ ≠ 0 → ∃ i ∈ Finset.Ico l (l + L), μ ∈ g.schemeTensor i) →
    ∀ (q : ℕ) [NeZero q], (q₀ : ℝ) ^ m * sc.T ^ c ≤ q → Real.log q ≤ sc.T / 4 →
      ∃ ζ : ZetaTheory.CellStableFamily w sc q a, ∀ X : SampleDomain → ZMod q, Uniform2 X →
        |norm2 (ζ.Y X) ^ 2 - crossEnergy sc.n a a| ≤ 1 / sc.T ∧
          |pairing2 (ζ.Y X) (partitionValue w.A.toEquivariantModel X) - totalWeight5 sc.n a| ≤ 1 / sc.T ∧
          w.PathApproximation (ζ.Y X) sc.G sc.G (1 / sc.T) := by
  obtain ⟨cS, hSt⟩ := ProductCompatibleRescaling.proj_dist_le_inv_four_T hS
  obtain ⟨relationDegreeBound, hRelationSpec⟩ := ProductCompatibleRescaling.projections_close_across_scales hS
  obtain ⟨cN, hNormSpec⟩ := ProductCompatibleRescaling.projected_lift_estimates hS
  obtain ⟨indexBound, hIn⟩ := ProductCompatibleRescaling.exists_rescaling_vanishing_weights hS (relationDegreeBound + cN)
  refine ⟨cS + relationDegreeBound + indexBound, ?_⟩
  intro w sc g hR hG q₀ hq₀ hQ0LeT l L hBandRangeLe hL a m hm hst hle hon hBandSupport q _ hq hLogQBound
  have hLevelSet : ProductCompatibleRescaling.ProductCompatibility (cS + relationDegreeBound + indexBound) sc g q₀ l L m a q :=
    ⟨hR, hG, hq₀, hQ0LeT, hBandRangeLe, hL, hm, hst, hle, hon, hBandSupport, hq, hLogQBound⟩
  obtain ⟨hGEight, hEpsilonFour, hScaleAux, hLeGTenth, Q₀, _, hQ2, hQZeroSpec, hLogQZero, ⟨J₀⟩⟩ := hIn w sc g q₀ l L m a q (hLevelSet.mono (by omega))
  have hT : 100 ≤ sc.T := sc.hundred_le_T
  have hLiftPair : ∀ X : SampleDomain → ZMod q, Uniform2 X → ∃ B₀ : SampleDomain → ZMod Q₀, Uniform2 (pair2 B₀ X) := by
    intro X hX
    obtain ⟨E, hE, hi⟩ := exists_nondegenerate_indep (ZMod Q₀) hX.1
    exact ⟨E, nondegenerate_pair_iff.2 ⟨hE, hX, hi⟩⟩
  refine ⟨{ toStructuralData := StructuralData.proj (ProductCompatibleRescaling.shiftedProductFamily J₀ q), cell := ?_ }, ?_⟩
  · intro Q _ hQ hBXNondeg J B X hBX
    have hBXNondeg2 : Uniform2 (pair2 B X) := hBX
    obtain ⟨B₀, hB₀⟩ := hLiftPair X (nondegenerate_pair_iff.1 hBXNondeg2).2.1
    show dist _ ((StructuralData.proj (ProductCompatibleRescaling.shiftedProductFamily J₀ q)).Y X ⊞₂ _) ≤ _
    rw [StructuralData.proj_Y_eq _ B₀ X hB₀, ProductCompatibleRescaling.offCoordinateLift_apply]
    have h1 := hSt w sc g q₀ l L m a q (hLevelSet.mono (by omega)) Q hQ hBXNondeg J B X hBXNondeg2
    have h2 := hRelationSpec (relationDegreeBound + cN) (by omega) w sc g q₀ l L m a q (hLevelSet.mono (by omega)) hGEight hEpsilonFour hScaleAux Q hQ hBXNondeg
      Q₀ hQ2 hLogQZero J J₀ B B₀ X hBXNondeg2 hB₀
    have h3 : dist (stabilizerProj X (J.Y (shift2 B (lift2 X)) ⊞₂ partitionValue w.A.toEquivariantModel B) ⊞₂ partitionValue w.A.toEquivariantModel B)
        (stabilizerProj X (J₀.Y (shift2 B₀ (lift2 X)) ⊞₂ partitionValue w.A.toEquivariantModel B₀) ⊞₂ partitionValue w.A.toEquivariantModel B) ≤ 3 / (4 * sc.T) := by
      refine (dist_box_eq_of_compatible _ _ _ _).trans ?_
      rw [dist_self, add_zero]
      exact h2
    have h4 : (4 * sc.T)⁻¹ + 3 / (4 * sc.T) ≤ 1 / sc.T := by
      have hTPos : 0 < sc.T := by linarith
      have : (4 * sc.T)⁻¹ + 3 / (4 * sc.T) = 1 / sc.T := by field_simp; ring
      exact this.le
    exact (dist_triangle _ _ _).trans ((add_le_add h1 h3).trans h4)
  · intro X hX
    obtain ⟨B₀, hB₀⟩ := hLiftPair X hX
    show |norm2 ((StructuralData.proj (ProductCompatibleRescaling.shiftedProductFamily J₀ q)).Y X) ^ 2 - _| ≤ _ ∧
      |pairing2 ((StructuralData.proj (ProductCompatibleRescaling.shiftedProductFamily J₀ q)).Y X) _ - _| ≤ _ ∧
      w.PathApproximation ((StructuralData.proj (ProductCompatibleRescaling.shiftedProductFamily J₀ q)).Y X) _ _ _
    rw [StructuralData.proj_Y_eq _ B₀ X hB₀, ProductCompatibleRescaling.offCoordinateLift_apply]
    have hA1 : 1 ≤ (ProductCompatibleRescaling.rescaleWithAdjustedGrowth sc (relationDegreeBound + cN) hGEight hEpsilonFour).T := by show (1 : ℝ) ≤ 4 * sc.T; linarith
    have hQScaledLe : (q : ℝ) * (ProductCompatibleRescaling.rescaleWithAdjustedGrowth sc (relationDegreeBound + cN) hGEight hEpsilonFour).T ^ cN ≤ Q₀ :=
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hA1 (by omega)) (by positivity)).trans hQZeroSpec
    obtain ⟨hn, hip, y, hy, hd⟩ := hNormSpec w _ g q₀ l L m a q (hScaleAux.mono (by omega)) Q₀ hQScaledLe hLogQZero J₀ B₀ X hB₀
    have hInvTLe : 1 / (ProductCompatibleRescaling.rescaleWithAdjustedGrowth sc (relationDegreeBound + cN) hGEight hEpsilonFour).T ≤ 1 / sc.T := by
      show 1 / (4 * sc.T) ≤ 1 / sc.T
      exact one_div_le_one_div_of_le (by linarith) (by linarith)
    have hGPowLe : (ProductCompatibleRescaling.rescaleWithAdjustedGrowth sc (relationDegreeBound + cN) hGEight hEpsilonFour).G ^ 10 ≤ sc.G := by
      show (max (4 * sc.T) (sc.G ^ ((1 : ℝ) / 10))) ^ 10 ≤ sc.G
      rcases le_total (4 * sc.T) (sc.G ^ ((1 : ℝ) / 10)) with h | h
      · rw [max_eq_right h, ProductCompatibleRescaling.rpow_tenth_pow_ten (by linarith [sc.threshold_le_half])]
      · rw [max_eq_left h]; exact hLeGTenth
    replace hy := hy.mono hGPowLe hGPowLe
    exact ⟨hn.trans hInvTLe, hip.trans hInvTLe, y, hy, hd.trans hInvTLe⟩

theorem exists_good_prime_window_approx (hS : BandApproximantExists) :
    ∃ c : ℕ, ∀ (w : ZeroEstimates.Setup2) (sc : InfiniteDepthScaling) (g : ExtendedGridPoint), ScaleConditions2 c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ q₀ : ℕ, q₀.Prime → (q₀ : ℝ) ≤ sc.T →
    ∀ l L : ℕ, l + L ≤ g.K → Real.exp (L * g.η) ≤ q₀ * (1 - 1 / sc.T) →
    ∀ (a : ℕ → ℝ → ℝ≥0) (m : ℕ), m ≤ sc.n → IsDecreasingProfile m a → (∀ j μ, a j μ ≤ 1) → g.IsBandConstant a →
      (∀ j μ, a j μ ≠ 0 → ∃ i ∈ Finset.Ico l (l + L), μ ∈ g.schemeTensor i) →
    ∀ (q : ℕ) [NeZero q], (q₀ : ℝ) ^ m * sc.T ^ c ≤ q → Real.log q ≤ sc.T / 4 →
      ∃ ζ : ZetaTheory.CellStableFamily w sc q a, ZetaTheory.PrimePowerApproximation.CellApproximationBounds ζ := by
  obtain ⟨c, hc⟩ := exists_band_approx_with_estimates hS
  refine ⟨c, ?_⟩
  intro w sc g hR hG q₀ hq₀ hQ0LeT l L hBandRangeLe hLBound a m hm ha hProfileLeOne hon hBandSupport q _ hq hlq
  obtain ⟨ζ, hζ⟩ := hc w sc g hR hG q₀ hq₀ hQ0LeT l L hBandRangeLe hLBound a m hm ha hProfileLeOne hon hBandSupport q hq hlq
  exact ⟨ζ, ⟨fun X hX => (hζ X hX).1, fun X hX => (hζ X hX).2.1, fun X hX => (hζ X hX).2.2⟩⟩

end ZetaTheory.SelectedCoordinatePairs
