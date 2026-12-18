/- Reading edition
Proves normDefectOfTestAndHalf from test-family and half-scale hypotheses, using
pairing_le_norm_mul_norm and splitting the sum at v < 2 to derive normDefectBound.
-/

import P.Arithmetic.L.LevelInductionApproximationFramework

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.E.PrimeLifting
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone
open AuxiliaryTheory.PrimeCoordinates.LevelStepLifting (negatedNodeIndex)

namespace normDefectOfTestAndHalf

variable {X : Type*} [MetricSpace X] [MetricCone X]

theorem norm_le_norm_add_dist (x y : X) : norm2 x ≤ norm2 y + dist x y := by
  unfold norm2
  linarith [dist_triangle x y 0]

theorem pairing_le_norm_mul_norm (x y : X) : pairing2 x y ≤ norm2 x * norm2 y := by
  have h₁ := norm_le_norm_add_dist x y
  have h₂ := norm_le_norm_add_dist y x
  rw [dist_comm] at h₂
  have h₃ : 0 ≤ (dist x y - (norm2 x - norm2 y)) * (dist x y + (norm2 x - norm2 y)) :=
    mul_nonneg (by linarith) (by linarith)
  unfold pairing2
  nlinarith

end normDefectOfTestAndHalf

open normDefectOfTestAndHalf in
theorem control_sum_defect : normDefectOfTestAndHalf := by
  intro hT hH p _ _ V n t η l ν r e r₀ q y a σ hR hν hq he hNodeSpec
  obtain ⟨γ, μ, hγ⟩ := hT hR (by linarith) hq
  have hTPos : (0 : ℝ) < t := by linarith [hR.million_le_t]
  have hThreeDivLe : 3 / t ≤ 1 := by rw [div_le_one hTPos]; linarith [hR.million_le_t]
  have hThreeDivNonneg : 0 ≤ 3 / t := by positivity
  have hμ : ν - 3 / t ≤ μ := by
    have h := norm_le_norm_add_dist (q σ) (γ σ)
    rw [(hq σ).1, (hγ σ).1, dist_comm] at h
    linarith [(hγ σ).2.1]
  have hMuPos : 0 < μ := by linarith
  have hS : ∑ v, (μ - dist (a v) (γ (negatedNodeIndex _ v))) - scaleGapProduct η l / (ν - 1) ≤
      norm2 (fiberInterpInt p (negatedNodeIndex _) a σ) := by
    have h := ((hγ σ).2.2 a fun v => (hNodeSpec v).2.2.1).trans (pairing_le_norm_mul_norm _ _)
    rw [(hγ σ).1, mul_comm (norm2 _)] at h
    exact le_of_mul_le_mul_left h hMuPos
  have hNormDistLe : ∀ v, norm2 (a v) - μ + dist (a v) (γ (negatedNodeIndex _ v)) ≤
      if (v : ℕ) < 2 then 2 * e + 2 * r₀ else e ^ 2 / ν + 2 * r₀ := by
    intro v
    obtain ⟨hy, hYSpec, -, ha⟩ := hNodeSpec v
    obtain ⟨hGammaEq, hGammaDist, -⟩ := hγ (negatedNodeIndex _ v)
    have hNormQ := (hq (negatedNodeIndex _ v)).1
    have hYDistGamma : dist (y v) (γ (negatedNodeIndex _ v)) ≤ e - 1 + 3 / t := by
      linarith [dist_triangle (y v) (q (negatedNodeIndex _ v)) (γ (negatedNodeIndex _ v)), dist_comm (q (negatedNodeIndex _ v)) (γ (negatedNodeIndex _ v))]
    have hay := norm_le_norm_add_dist (a v) (nodeWeight v • y v)
    have hDistTriangle := dist_triangle (a v) (nodeWeight v • y v) (γ (negatedNodeIndex _ v))
    unfold nodeWeight at hay hDistTriangle ha
    split_ifs at hay hDistTriangle ha ⊢ with hvLtTwo
    · rw [one_smul] at hay hDistTriangle ha
      have hr := norm_le_norm_add_dist (y v) (q (negatedNodeIndex _ v))
      rw [hy, hNormQ] at hr
      rw [hy] at hay
      linarith
    · have hGammaYEstimate := hH (γ (negatedNodeIndex _ v)) (y v) e ν (by linarith) (by linarith) (by rw [hGammaEq]; linarith)
      rw [MetricCone.normOf_smul, hy] at hay
      rw [hy] at hGammaYEstimate
      push_cast at hay hGammaYEstimate
      linarith
  have hsum : ∑ v : Fin (ceilSeventhPower t + 2), (norm2 (a v) - μ + dist (a v) (γ (negatedNodeIndex _ v))) ≤
      2 * (2 * e + 2 * r₀) + ceilSeventhPower t * (e ^ 2 / ν + 2 * r₀) := by
    refine (Finset.sum_le_sum fun v _ => hNormDistLe v).trans (le_of_eq ?_)
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
    simp only [Fin.val_zero, Fin.val_succ]
    simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    ring
  have hsplit : ∑ v, norm2 (a v) - ∑ v, (μ - dist (a v) (γ (negatedNodeIndex _ v))) =
      ∑ v, (norm2 (a v) - μ + dist (a v) (γ (negatedNodeIndex _ v))) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun v _ => by ring
  have hBoundExpansion : normDefectBound t η l ν e (2 * r₀) =
      scaleGapProduct η l / (ν - 1) + (2 * (2 * e + 2 * r₀) + ceilSeventhPower t * (e ^ 2 / ν + 2 * r₀)) := by
    unfold normDefectBound
    ring
  rw [hBoundExpansion]
  linarith

end ArithmeticCore.E.PrimeLifting
