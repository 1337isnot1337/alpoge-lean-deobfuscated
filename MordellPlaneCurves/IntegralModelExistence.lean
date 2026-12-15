import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import MordellPlaneCurves.Basic
import MordellPlaneCurves.IntegralModelHelpers1
import MordellPlaneCurves.IntegralModelHelpers2

/-!
# Existence of Bounded Integral Models for Genus `≥ 2` Plane Curves

Reading edition of project 11, `P.M27072` (lines 8–61).
Combines integral scaling (`exists_integral_scaling_of_totalDegree_le`) with the shifted
reciprocal model assembly (`exists_integralModel_of_scaled_bivariate`) and widens the
height bound from `5 * (δ + 2) ^ 9 * (2 * d * (δ + 1) ^ 2 * (H + 1) + 1)` to
`(δ * d + 2) ^ 14 * (H + 1)`, proving `integral_model_existence : IntegralModelExistenceProp`.
-/

noncomputable section

namespace MordellPlaneCurvesReading

open NumberField Polynomial IntermediateField Module

-- Project 11 · P.M27072 · lines 8–61
private def IntegralModel.widenHeightBound {K : Type} [Field K] [NumberField K] {δ : ℕ}
    {Λ Λ' : ℝ} (M : IntegralModel K δ Λ) (h : Λ ≤ Λ') : IntegralModel K δ Λ' where
  __ := M
  sized := ⟨M.sized.1.mono h, M.sized.2.1.mono h, M.sized.2.2.1.mono h, M.sized.2.2.2.mono h⟩

private theorem ninth_power_bound_le_fourteenth_power (δ d : ℕ) (hδ : 1 ≤ δ) (hd : 1 ≤ d)
    (H : ℝ) (hH : 0 ≤ H) :
    5 * ((δ : ℝ) + 2) ^ 9 * (2 * d * ((δ : ℝ) + 1) ^ 2 * (H + 1) + 1) ≤
      ((δ : ℝ) * d + 2) ^ 14 * (H + 1) := by
  have hδr : (1 : ℝ) ≤ δ := by exact_mod_cast hδ
  have hdr : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hu : 1 ≤ H + 1 := by linarith
  have ha : ((δ : ℝ) + 1) ^ 2 ≤ ((δ : ℝ) + 2) ^ 2 := by gcongr; linarith
  have hL : 2 * d * ((δ : ℝ) + 1) ^ 2 * (H + 1) + 1 ≤
      3 * d * ((δ : ℝ) + 2) ^ 2 * (H + 1) := by
    have h1 : 1 ≤ (d : ℝ) * ((δ : ℝ) + 2) ^ 2 * (H + 1) := by
      have : (1 : ℝ) ≤ ((δ : ℝ) + 2) ^ 2 := by nlinarith
      have : (1 : ℝ) ≤ d * ((δ : ℝ) + 2) ^ 2 := by nlinarith
      nlinarith
    have h2 : (d : ℝ) * ((δ : ℝ) + 1) ^ 2 * (H + 1) ≤ d * ((δ : ℝ) + 2) ^ 2 * (H + 1) := by
      gcongr
    nlinarith
  have hb : (δ : ℝ) + 2 ≤ (δ : ℝ) * d + 2 := by nlinarith
  have hFifteenDLeCube : 15 * (d : ℝ) ≤ ((δ : ℝ) * d + 2) ^ 3 := by
    have h1 : (d : ℝ) + 2 ≤ (δ : ℝ) * d + 2 := by nlinarith
    have h2 : ((d : ℝ) + 2) ^ 3 ≤ ((δ : ℝ) * d + 2) ^ 3 := by gcongr
    nlinarith [sq_nonneg (d : ℝ)]
  have hEleventhPowLe : ((δ : ℝ) + 2) ^ 11 ≤ ((δ : ℝ) * d + 2) ^ 11 := by gcongr
  calc 5 * ((δ : ℝ) + 2) ^ 9 * (2 * d * ((δ : ℝ) + 1) ^ 2 * (H + 1) + 1)
      ≤ 5 * ((δ : ℝ) + 2) ^ 9 * (3 * d * ((δ : ℝ) + 2) ^ 2 * (H + 1)) := by gcongr
    _ = (15 * d) * ((δ : ℝ) + 2) ^ 11 * (H + 1) := by ring
    _ ≤ ((δ : ℝ) * d + 2) ^ 3 * ((δ : ℝ) * d + 2) ^ 11 * (H + 1) := by gcongr
    _ = ((δ : ℝ) * d + 2) ^ 14 * (H + 1) := by ring

/-- Every irreducible plane curve of genus `≥ 2` over a number field `K` admits a bounded
`IntegralModel`, an unramified-at-infinity function field `(Ω, C, y)`, and a height-transfer
dichotomy for its `K`-rational points. -/
theorem integral_model_existence : IntegralModelExistenceProp := by
  intro δ K _ _ i G H hδ hG hH
  obtain ⟨m, G₀, hm, hG₀, -, hCoeffLogHouse⟩ :=
    exists_integral_scaling_of_totalDegree_le G δ H hδ hH
  have hH0 : 0 ≤ H := by
    have hz : G.coeff (Finsupp.single 0 (δ + 1)) = 0 := by
      apply MvPolynomial.coeff_eq_zero_of_totalDegree_lt
      rw [Finsupp.support_single _ (by omega), Finset.sum_singleton, Finsupp.single_eq_same]
      omega
    have h := hH (Finsupp.single 0 (δ + 1))
    rwa [hz, show absoluteLogHeight (0 : K) = 0 by simp [absoluteLogHeight, Height.logHeight₁_zero]]
      at h
  have hδ1 : 1 ≤ δ := (natDegree_bivariateToNestedPoly_pos hG).trans_le
    ((natDegree_bivariateToNestedPoly_le G).trans hδ)
  have hd : 1 ≤ finrank ℚ K := Module.finrank_pos
  have hL : 0 ≤ 2 * (finrank ℚ K : ℝ) * ((δ : ℝ) + 1) ^ 2 * (H + 1) :=
    mul_nonneg (by positivity) (by linarith)
  obtain ⟨M, Ω, _, _, C, y, g, hgen, hUnramInf, hg2, hGenus, hPts⟩ :=
    exists_integralModel_of_scaled_bivariate δ K i G H hδ hG hH G₀ (m : K)
      (by exact_mod_cast hm.ne') hG₀ _ hL hCoeffLogHouse
  exact ⟨M.widenHeightBound (ninth_power_bound_le_fourteenth_power δ (finrank ℚ K) hδ1 hd H hH0),
    Ω, inferInstance, inferInstance, C, y, g, hgen, hUnramInf, hg2, hGenus, hPts⟩

end MordellPlaneCurvesReading
