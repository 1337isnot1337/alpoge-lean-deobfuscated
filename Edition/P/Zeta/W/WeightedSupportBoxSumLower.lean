/- Reading edition
Gives a lower bound for the weighted support sum of a box sum of path-approximated
mean-zero elements, subtracting budgets, logarithmic counting terms and error
contributions.
-/

module

public import P.Zeta.P.ProfileFramesAndLiftedInputs
public import P.ZeroEstimates.R.RationalApproximationOfFiniteBoxSums

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.FamilySumApprox

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone

theorem weightedSupportSum_finsetBoxSum_lower (w : Setup2) {ι : Type} (s : Finset ι) {N : ℕ} (hs : s.card ≤ N) (p : ι → w.A.M.F)
    (hp0 : ∀ i ∈ s, (p i).mean2 = 0) {R δ : ℝ} (B e : ι → ℝ) (hp : ∀ i ∈ s, w.PathApproximation (p i) R (B i) (e i))
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hR : 1 ≤ R) (ν : ArithmeticModel.LocalPointData w.A) :
    ∑ i ∈ s, weightedSum7 ν (p i) - ∑ i ∈ s, B i - N * 2000 * (N * (R + 2)) * Real.log (2 * (N * (R + 2)) / δ) -
        2 * (∑ i ∈ s, e i + 4 * N * δ) * supportWeight ν ≤ weightedSum7 ν (coneSum s p) := by
  classical
  obtain ⟨v, hv, hdist, hvAux⟩ := exists_rat_approx_finset_box_sum w s hs p hp0 B e hp hδ hδ1 hR rfl rfl
  have hD : 0 ≤ w.d.D v := w.d.D_nonneg hv.fin
  have h1 := hvAux ν
  rw [adjustedD_eq_height_sub_support_sum, Finset.sum_sub_distrib] at h1
  have hNuAux := supportWeight_nonneg ν
  have h2 := (abs_le.mp (weightedSupportSum_lipschitz ν v (coneSum s p))).2
  have h3 := mul_le_mul_of_nonneg_right hdist hNuAux
  have hDistBoundNonneg : 0 ≤ ∑ i ∈ s, e i + 4 * N * δ := le_trans dist_nonneg hdist
  have h4 := mul_nonneg hDistBoundNonneg hNuAux
  nlinarith

end ZetaTheory.FamilySumApprox

end
