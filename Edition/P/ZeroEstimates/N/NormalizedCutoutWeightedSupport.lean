/- Reading edition
Shows that rescaling weighted support formed from a normalized cutout weight recovers the
specified filtration when both weights are admissible.
-/

module
public import P.ZeroEstimates.R.ResidueApproximationDefinitions
public import P.ZeroEstimates.W.WeightedSupportCutOutInvariance

@[expose] public section

open MeasureTheory
open scoped NNReal
noncomputable section
namespace ZeroEstimates
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone

theorem Setup2.rescale_cut_eq (w : Setup2) {P : Nat.Primes} (hP : 7 ≤ (P : ℕ))
    (hWindowEq4 : AuxiliaryTheory.CoordinateModels.admissibleWindow (P : ℕ) = Set.Ioo 1 ((P : ℕ) : ℝ)) {l : ℝ} (hl : 0 < l) {γ : ℝ → ℝ≥0}
    (hγ : isAdmissibleWeight (P : ℕ) γ) (hCutAdmissible2 : isAdmissibleWeight (P : ℕ) (cut2 (P : ℕ) γ)) {e : SampleDomain → ZMod (P : ℕ)} (he : Uniform2 e) :
    l.toNNReal • w.digitPartition P (fun μ => cut2 (P : ℕ) γ μ / l.toNNReal) e = w.residueDigitFiltration P γ e := by
  haveI : Fact (P : ℕ).Prime := ⟨P.2⟩
  have hl' : l.toNNReal ≠ 0 := by simpa using hl
  have hcc : cut2 (P : ℕ) (fun μ => cut2 (P : ℕ) γ μ / l.toNNReal) = (l.toNNReal)⁻¹ • cut2 (P : ℕ) γ := by
    funext μ
    unfold cut2
    by_cases h : μ ∈ AuxiliaryTheory.CoordinateModels.admissibleWindow (P : ℕ)
    · simp only [Set.indicator_of_mem h, Pi.smul_apply, smul_eq_mul]
      rw [div_eq_inv_mul]
    · simp only [Set.indicator_of_notMem h, Pi.smul_apply, smul_eq_mul, mul_zero]
  unfold Setup2.digitPartition Setup2.residueDigitFiltration
  rw [hcc, (w.digits P).smul hCutAdmissible2 he, (w.core P).pushforward_smul, smul_smul, mul_inv_cancel₀ hl', one_smul,
    WeightedSupportSystem.weighted_support_cut_out_eq (w.digits P) (by omega) hWindowEq4 hγ hCutAdmissible2 he]

end ZeroEstimates
