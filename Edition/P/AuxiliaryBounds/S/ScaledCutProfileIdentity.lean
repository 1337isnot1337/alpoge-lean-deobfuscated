/- Reading edition
For admissible profiles at a prime P ≥ 7, shows that rescaling a cut profile by l and
multiplying back by l recovers the original cone construction.
-/

module
public import P.AuxiliaryBounds.S.SingleLayerResidueApproximation
public import P.AuxiliaryBounds.W.WeightedSupportCutoutInvariance

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open MeasureTheory
open scoped NNReal
noncomputable section
namespace ZeroEstimates
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone

theorem Setup2.rescale_cut_eq (w : Setup2) {P : Nat.Primes} (hP : 7 ≤ (P : ℕ))
    (hWindowEq4 : AuxiliaryTheory.CoordinateModels.admissibleInterval (P : ℕ) = Set.Ioo 1 ((P : ℕ) : ℝ)) {l : ℝ} (hl : 0 < l) {γ : ℝ → ℝ≥0}
    (hγ : isAdmissibleWeight (P : ℕ) γ) (hCutAdmissible2 : isAdmissibleWeight (P : ℕ) (cut2 (P : ℕ) γ)) {e : SampleDomain → ZMod (P : ℕ)} (he : Uniform2 e) :
    l.toNNReal • w.digitCone P (fun μ => cut2 (P : ℕ) γ μ / l.toNNReal) e = w.residueDigitFiltration P γ e := by
  haveI : Fact (P : ℕ).Prime := ⟨P.2⟩
  have hl' : l.toNNReal ≠ 0 := by simpa using hl
  have hcc : cut2 (P : ℕ) (fun μ => cut2 (P : ℕ) γ μ / l.toNNReal) = (l.toNNReal)⁻¹ • cut2 (P : ℕ) γ := by
    funext μ
    unfold cut2
    by_cases h : μ ∈ AuxiliaryTheory.CoordinateModels.admissibleInterval (P : ℕ)
    · simp only [Set.indicator_of_mem h, Pi.smul_apply, smul_eq_mul]
      rw [div_eq_inv_mul]
    · simp only [Set.indicator_of_notMem h, Pi.smul_apply, smul_eq_mul, mul_zero]
  unfold Setup2.digitCone Setup2.residueDigitFiltration
  rw [hcc, (w.digits P).smul hCutAdmissible2 he, (w.core P).shift_increment_smul, smul_smul, mul_inv_cancel₀ hl', one_smul,
    WeightedSupportData.weighted_support_cut_out_eq (w.digits P) (by omega) hWindowEq4 hγ hCutAdmissible2 he]

end ZeroEstimates
