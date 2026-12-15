/- Reading edition
Computes squared norms of ramp table points and model points as explicit index sums times
the log inner product of the window indicator with itself.
-/

module
public import P.Zeta.S.StandardDigitCoordinatesAndPoints
public import P.Zeta.R.RampTableBasicProperties
public import P.Zeta.S.StepCancellationOfRampPoints
public import P.Zeta.G.GramOfRampPointWithBlock
public import P.Zeta.S.ShellPointTriangularInvariance
public import P.CoordinateModels.L.LowBlockFiltrationEstimates
public import P.CoordinateModels.T.TameSubmoduleFiltrationLaws
public import P.Auxiliary.O.OrthogonalOppositePairsInConeMetrics
public import P.Auxiliary.F.FiltrationPairingAndOpposites

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZetaTheory.ProjectiveLineShells.StandardDigitPoints
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.CoordinateModels MetricCone CompleteCATZeroSpace LocalModels

variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} [W.IsDense] {D : WeightedSupportSystem W} (S : Scheme2 D) {r : ℕ}
  {U : Set ℝ} {lam : ℝ≥0} {ι : ℕ ↪ ℕ}

omit [W.IsDense] in
theorem log_inner_smul_self (t : ℝ≥0) :
    logInner p (t • indicatorWeight U) (t • indicatorWeight U) = (t : ℝ) ^ 2 * logInner p (indicatorWeight U) (indicatorWeight U) := by
  unfold logInner
  rw [← integral_const_mul]
  congr 1
  funext μ
  simp only [Pi.smul_apply, smul_eq_mul, NNReal.coe_mul]
  ring

theorem norm_sq_ramp_point (hW : ZeroEstimates.StandardWindowConventions) (hUo : IsOpen U) (hUI : U ⊆ admissibleWindow p) (v : IntegralProjectivePoint) :
    norm2 (nodeShellPoint S 1 (descendingProfileFamily r 1 (indicatorWeight U)) (digitIndex ι r) v) ^ 2 =
      (∑ i : Fin (r + 1), ((r : ℝ) - i) ^ 2) * logInner p (indicatorWeight U) (indicatorWeight U) := by
  have hb := decreasing_profiles_descending_family (p := p) (r := r) hW hUo hUI
  rw [← inner_self, gram_nodeShellPoint_same S hb hb (digit_coords_nondegenerate (ι := ι)) v, tableGram, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  have e : descendingProfileFamily r 1 (indicatorWeight U) i = ((r - (i : ℕ) : ℕ) : ℝ≥0) • ZeroEstimates.Cone.prefixProfile 1 (indicatorWeight U) := by
    funext k μ
    simp only [descendingProfileFamily, Pi.smul_apply, smul_eq_mul, nsmul_eq_mul]
  have e0 : (((r - (i : ℕ) : ℕ) : ℝ≥0) • ZeroEstimates.Cone.prefixProfile 1 (indicatorWeight U)) 0 = ((r - (i : ℕ) : ℕ) : ℝ≥0) • indicatorWeight U := by
    funext μ
    simp [ZeroEstimates.Cone.prefixProfile]
  rw [e, ZeroEstimates.Cone.blockMinGram, Finset.sum_range_one, e0, ZeroEstimates.Cone.InterlacingWeights.cut_smul_conj_eq hUI, log_inner_smul_self]
  have hi : (i : ℕ) ≤ r := Nat.lt_succ_iff.mp i.isLt
  rw [NNReal.coe_natCast, Nat.cast_sub hi]

theorem norm_sq_point_model (hW : ZeroEstimates.StandardWindowConventions) (hUo : IsOpen U) (hUI : U ⊆ admissibleWindow p) (hWithin4 : withinBounds p (indicatorWeight U) lam) (v : IntegralProjectivePoint) :
    norm2 (point2 S U lam ι r v) ^ 2 = (∑ i, rho2 r i ^ 2) * logInner p (indicatorWeight U) (indicatorWeight U) := by
  have hOpposite := (S.tail_props (ι := ι) hWithin4 0 (r + 1)).1
  have hEstimateAtV := ramp_point_cancels_on_steps S (r := r) (ι := ι) hW hUo hUI hWithin4 v
  have hOppositeCancels := (hOpposite.symm.compatible_iff_inner_add_eq_zero _).1 hEstimateAtV
  have hT := norm_sq_ramp_point S (ι := ι) (r := r) hW hUo hUI v
  have hValidEstimate := RampBlockGram.gram_ramp_point_block S (r := r) (ι := ι) hW hUo hUI hWithin4 v
  have hLowPart := (norm_inner_dist_of_box_eq_zero (show S.finiteBlockFiltration (indicatorWeight U) ι (low p 0 (r + 1)) ⊞₂ S.tailPart (indicatorWeight U) lam ι 0 (r + 1) = 0 from hOpposite)).1
  have hTailSpec := (S.extendedRep_valid (ι := ι) (m := 0) hWithin4).normSq_zeta (low_fg (r + 1))
  rw [S.extendedRep_of_fg (lam := lam) (low_fg (r + 1)), LowBlockEstimates.low_eq_diagonal, logIndex_diagonal (fun _ => le_rfl),
    ← LowBlockEstimates.low_eq_diagonal] at hTailSpec
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hTailSpec
  unfold point2
  rw [normOf_box_sq, ← inner_self (((r : ℝ≥0) / 2) • _), inner_smul_smul, inner_self, inner_smul_right2, hT, hLowPart, hTailSpec]
  have hGramTailEq : pairing2 (nodeShellPoint S 1 (descendingProfileFamily r 1 (indicatorWeight U)) (digitIndex ι r) v) (S.tailPart (indicatorWeight U) lam ι 0 (r + 1)) =
      -((∑ i : Fin (r + 1), ((r : ℝ) - i)) * logInner p (indicatorWeight U) (indicatorWeight U)) := by
    linarith
  rw [hGramTailEq]
  have hρ : ∑ i, rho2 r i ^ 2 =
      ∑ i : Fin (r + 1), ((r : ℝ) - i) ^ 2 - r * ∑ i : Fin (r + 1), ((r : ℝ) - i) + (r + 1) * ((r : ℝ) / 2) ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    have hc : (r + 1 : ℝ) * ((r : ℝ) / 2) ^ 2 = ∑ _i : Fin (r + 1), ((r : ℝ) / 2) ^ 2 := by
      simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    rw [hc, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [rho2]
    ring
  rw [hρ]
  push_cast
  ring

end ZetaTheory.ProjectiveLineShells.StandardDigitPoints
