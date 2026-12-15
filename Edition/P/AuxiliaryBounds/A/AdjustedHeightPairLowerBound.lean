/- Reading edition
Shows that a weighted combination of adjusted height bounds, path approximation constants,
support sums and a logarithmic error term is nonnegative for two nearby rational points
whose combined shift approximates a target.
-/

module
public import P.AuxiliaryBounds.R.RationalApproximationOfBoxSums
import P.AuxiliaryBounds.C.ConeHeightCenteringLemmas

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open scoped NNReal BigOperators
namespace ZeroEstimates
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.MetricCone

variable (w : Setup2)

theorem adjusted_height_pair_sum_nonneg {pointA pointB approxA3 pB Φ yh : w.A.M.F} {R₁ denomA denomB3 B₁ δ E E' boundA2 boundB : ℝ}
    (ν : ArithmeticModel.LocalPointData w.A) (hA : IsRat w.d pointA R₁ denomA) (hB : IsRat w.d pointB R₁ denomB3) (hR : 1 ≤ R₁)
    (hDA3 : w.d.adjustedD ν pointA ≤ boundA2) (hDB : w.d.adjustedD ν pointB ≤ boundB) (hDistA : dist pointA approxA3 ≤ E) (hDistB : dist pointB pB ≤ E)
    (hPhiMean : Φ.mean2 = 0) (hΦ : w.PathApproximation Φ R₁ B₁ δ) (hd : dist ((approxA3 ⊞₂ Φ) ⊞₂ (pB ⊞₂ Φ)) yh ≤ E')
    (hy0 : yh.mean2 = 0) (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    0 ≤ boundA2 + boundB + 2 * B₁ - 2 * weightedSum8 ν Φ + weightedSum8 ν yh + 10 ^ 6 * R₁ * Real.log (100 * R₁ / δ) +
      (2 * E + E' + 60 * δ) * supportWeight ν := by
  have ht := supportWeight_nonneg ν
  obtain ⟨v₁, hv₁, hFirstPathBound, hFirstPathError⟩ := exists_rat_approx_box_add w hA hPhiMean hΦ hδ hδ1 hR hR rfl rfl
  obtain ⟨v₂, hv₂, hSecondPathBound, hSecondPathError⟩ := exists_rat_approx_box_add w hB hPhiMean hΦ hδ hδ1 hR hR rfl rfl
  have hSecondPathApprox : w.PathApproximation v₂ (2 * (R₁ + R₁ + 4)) (w.d.D v₂) 0 :=
    ⟨v₂, ⟨hv₂.fin, hv₂.mean, hv₂.range, le_rfl⟩, (dist_self v₂).le⟩
  have hS₁ : (1 : ℝ) ≤ 2 * (R₁ + R₁ + 4) := by linarith
  obtain ⟨v₃, hThirdPath, hPathBound, hPathError⟩ := exists_rat_approx_box_add w hv₁ hv₂.mean hSecondPathApprox hδ hδ1 hS₁ hS₁ rfl rfl
  have h₁ := hFirstPathError ν
  have h₂ := hSecondPathError ν
  have h₃ := hPathError ν
  rw [adjustedD_eq_height_sub_support_sum w.d ν v₃] at h₃
  rw [adjustedD_eq_height_sub_support_sum w.d ν v₂] at h₂
  have hDThirdNonneg : 0 ≤ w.d.D v₃ := w.d.D_nonneg hThirdPath.fin
  have hd₁ : dist v₁ (approxA3 ⊞₂ Φ) ≤ δ + 8 * δ + E := by
    have := MetricCone.dist_box_eq_of_compatible pointA Φ approxA3 Φ
    rw [dist_self, add_zero] at this
    linarith [dist_triangle v₁ (pointA ⊞₂ Φ) (approxA3 ⊞₂ Φ)]
  have hd₂ : dist v₂ (pB ⊞₂ Φ) ≤ δ + 8 * δ + E := by
    have := MetricCone.dist_box_eq_of_compatible pointB Φ pB Φ
    rw [dist_self, add_zero] at this
    linarith [dist_triangle v₂ (pointB ⊞₂ Φ) (pB ⊞₂ Φ)]
  have hd₃ : dist v₃ yh ≤ 2 * E + E' + 26 * δ := by
    have h12 := MetricCone.dist_box_eq_of_compatible v₁ v₂ (approxA3 ⊞₂ Φ) (pB ⊞₂ Φ)
    linarith [dist_triangle v₃ (v₁ ⊞₂ v₂) ((approxA3 ⊞₂ Φ) ⊞₂ (pB ⊞₂ Φ)),
      dist_triangle v₃ ((approxA3 ⊞₂ Φ) ⊞₂ (pB ⊞₂ Φ)) yh]
  have hb : weightedSum8 ν v₃ ≤ weightedSum8 ν yh + dist v₃ yh * supportWeight ν := by
    have := weightedSupportSum_lipschitz ν v₃ yh
    linarith [le_abs_self (weightedSum8 ν v₃ - weightedSum8 ν yh)]
  have hb' : dist v₃ yh * supportWeight ν ≤ (2 * E + E' + 26 * δ) * supportWeight ν :=
    mul_le_mul_of_nonneg_right hd₃ ht
  set logScale := Real.log (100 * R₁ / δ) with hLocalBound
  have hR₀ : 0 ≤ R₁ := by linarith
  have hScaleEstimate : ∀ S : ℝ, 1 ≤ S → S ≤ 28 * R₁ → 2 * S / δ ≤ 100 * R₁ / δ →
      2000 * S * Real.log (2 * S / δ) ≤ 2000 * (28 * R₁) * logScale := by
    intro S hS1 hS hRatioLe
    have hpos : 0 < 2 * S / δ := by positivity
    have hLogRatioNonneg : 0 ≤ Real.log (2 * S / δ) := Real.log_nonneg (by
      rw [le_div_iff₀ hδ]; linarith)
    have hLogRatioLeScale : Real.log (2 * S / δ) ≤ logScale := Real.log_le_log hpos hRatioLe
    have := mul_le_mul hS hLogRatioLeScale hLogRatioNonneg (by linarith)
    nlinarith
  have hK₁ := hScaleEstimate (R₁ + R₁ + 4) (by linarith) (by linarith)
    (div_le_div_of_nonneg_right (by linarith) hδ.le)
  have hCombinedScaleLe : (2 * (R₁ + R₁ + 4) + 2 * (R₁ + R₁ + 4) + 4 : ℝ) ≤ 28 * R₁ := by linarith
  have hK₃ := hScaleEstimate (2 * (R₁ + R₁ + 4) + 2 * (R₁ + R₁ + 4) + 4) (by linarith) hCombinedScaleLe
    (div_le_div_of_nonneg_right (by linarith) hδ.le)
  have hLogScaleNonneg : 0 ≤ logScale := Real.log_nonneg (by rw [le_div_iff₀ hδ]; nlinarith)
  have hRLogScaleNonneg : 0 ≤ R₁ * logScale := mul_nonneg hR₀ hLogScaleNonneg
  have hDeltaMulNonneg : 0 ≤ δ * supportWeight ν := mul_nonneg hδ.le ht
  nlinarith [h₁, h₂, h₃, hDThirdNonneg, hb, hb', hK₁, hK₃, hRLogScaleNonneg, hDeltaMulNonneg]

end ZeroEstimates
