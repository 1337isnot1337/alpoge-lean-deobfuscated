/- Reading edition
Shows that some exponent c exists under modulus and lift hypotheses. For it, cutting the
lifted family for a at height θ approximates the residual family for (a−θ)⁺ within the
level-four scale.
-/

module

public import P.Zeta.P.PrimePowerApproximationConditions
public import P.Zeta.C.CutoutApproximationForExcessProfiles
public import P.Zeta.R.RegularApproximantExists
public import P.Zeta.G.GradedFamilyChartAveraging

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.PrimePowerApproximation

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate

variable {w : ZeroEstimates.Setup2} {sc : InfiniteDepthScaling}

theorem exists_exponent_cut_approx_residual : ∃ c : ℕ, ∀ {w : ZeroEstimates.Setup2} {sc : InfiniteDepthScaling} {q q' Q : ℕ} [NeZero q] [NeZero q'] [NeZero Q]
    {a : ℕ → ℝ → ℝ≥0} {θ : ℝ≥0}, isAdmissible2 sc → θ ≤ 1 → q' ∣ q → (q' : ℝ) * sc.T ^ c ≤ q →
    (q : ℝ) * sc.T ^ 10 ≤ Q → Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ) →
    Nonempty (w.VanishingWeights sc Q a) → Nonempty (w.VanishingWeights sc Q fun m μ => min (a m μ) θ) →
    Nonempty (w.VanishingWeights sc Q fun m μ => a m μ - θ) →
    (∃ ζ' : CellStableFamily w sc q' (fun m μ => min (a m μ) θ), CellApproximationBounds ζ') →
    ∀ {Q₂ : ℕ} [NeZero Q₂], (Q : ℝ) * sc.T ^ 10 ≤ Q₂ → Real.log Q₂ ≤ sc.T ^ (1 / 1000 : ℝ) →
    Nonempty (w.VanishingWeights sc Q₂ a) → Nonempty (w.VanishingWeights sc Q₂ fun m μ => min (a m μ) θ) →
    Nonempty (w.VanishingWeights sc Q ((1 / 2 : ℝ≥0) • (a + fun m μ => min (a m μ) θ))) →
    (∃ averagedWeights : CellStableFamily w sc q ((1 / 2 : ℝ≥0) • (a + fun m μ => min (a m μ) θ)), CellApproximationBounds averagedWeights) →
    Nonempty (w.VanishingWeights sc q fun m μ => min (a m μ) θ) →
    ∀ (J : w.VanishingWeights sc q a) (J' : w.VanishingWeights sc q fun m μ => a m μ - θ),
    ControlledApprox (cutOutInWeight θ J.toRationalApproximantFamily.toStructuralData) J'.toRationalApproximantFamily.toStructuralData (lowDigitSum sc 4) := by
  obtain ⟨c, hc⟩ := controlled_approx_cutout_excess
  refine ⟨c, ?_⟩
  intro w sc q q' Q _ _ _ a θ hT hθ hdvd hq hQ hLogQ hApprox hJ hJPrime hcell Q₂ _ hQ₂ hLogQTwoLe hQTwoAux5 hTileExists hTileProp hTileAux hZeta10 J J'
  have hLogqLe : Real.log q ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have hQPos : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
    have hOneLeTTen : (1 : ℝ) ≤ sc.T ^ 10 := one_le_pow₀ (by linarith [sc.hundred_le_T])
    have hqLeQ : (q : ℝ) ≤ Q := le_trans (le_mul_of_one_le_right hQPos.le hOneLeTTen) hQ
    exact le_trans (Real.log_le_log hQPos hqLeQ) hLogQ
  obtain ⟨ζ, hZetaTile, hζ⟩ := exists_regular_of_approximant hT hLogqLe J
  obtain ⟨upperFamily, hTileEq, hRangeAux⟩ := exists_regular_of_approximant hT hLogqLe J'
  obtain ⟨zetaWitness⟩ := hZeta10
  obtain ⟨auxFamily, -, hAuxRange⟩ := exists_regular_of_approximant hT hLogqLe zetaWitness
  have h := hc hT hθ hdvd hq hQ hLogQ hApprox hJ hJPrime hcell hQ₂ hLogQTwoLe hQTwoAux5 hTileExists hTileProp hTileAux hζ hAuxRange hRangeAux
  rw [hZetaTile, hTileEq] at h
  exact h

end ZetaTheory.PrimePowerApproximation
