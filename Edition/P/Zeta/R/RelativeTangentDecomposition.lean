/- Reading edition
Identifies the tangent table point at label zero with r times the block filtration, and
decomposes the model point as ramp point plus tangent point plus a tail multiple.
-/

module
public import P.Zeta.S.StandardDigitCoordinatesAndPoints
public import P.Zeta.R.RampTableBasicProperties
public import P.Zeta.S.StepCancellationOfRampPoints
public import P.Zeta.S.ShellPointTriangularInvariance
public import P.ZeroEstimates.S.SingleCoordinateLayeredDigitSumProperties
public import P.ZeroEstimates.M.MultiCoordinateLayeredConeProperties
public import P.ZeroEstimates.S.StepProfileSubtractionAndDistanceIdentities
public import P.ZeroEstimates.W.WindowIndicatorProfilesAndGramLinearity
public import P.ZeroEstimates.P.ProjectiveAveragesWithPartitionTerms
public import P.CoordinateModels.L.LowBlockFiltrationEstimates
public import P.CoordinateModels.F.FiniteBlockFiltrationDiagonals
public import P.PrimeCoordinates.B.BoxSumAndControlledApproxCalculus
public import P.PrimeCoordinates.D.DigitReductionAndAdaptedBases
public import P.Auxiliary.O.OrthogonalOppositePairsInConeMetrics

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZetaTheory.ProjectiveLineShells.StandardDigitPoints
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.CoordinateModels MetricCone CompleteCATZeroSpace LocalModels

variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} [W.IsDense] {D : WeightedSupportSystem W} (S : Scheme2 D) {r : ℕ}
  {U : Set ℝ} {lam : ℝ≥0} {ι : ℕ ↪ ℕ}

theorem tangent_point_eq_scaled_block (hW : ZeroEstimates.StandardWindowConventions) (hUo : IsOpen U) (hUI : U ⊆ admissibleWindow p) (hWithin4 : withinBounds p (indicatorWeight U) lam) :
    finiteShellPoint S 1 (constantProfileFamily r 1 (indicatorWeight U)) (digitIndex ι r) 0 = (r : ℝ≥0) • S.finiteBlockFiltration (indicatorWeight U) ι (low p 0 (r + 1)) := by
  have hst : ZeroEstimates.IsDecreasingProfile 1 (ZeroEstimates.Cone.prefixProfile 1 (indicatorWeight U)) :=
    ZeroEstimates.Cone.InterlacingWeights.decreasing_truncated_conj (n := 1) hW hUo.measurableSet hUI (j := 1) le_rfl
  have hTorusConjugateEqSmul : constantProfileFamily r 1 (indicatorWeight U) = (r : ℝ≥0) • fun _ : Fin (r + 1) => ZeroEstimates.Cone.prefixProfile 1 (indicatorWeight U) := by
    funext i k μ
    simp only [constantProfileFamily, Pi.smul_apply, smul_eq_mul, nsmul_eq_mul]
  have hT : IsDecreasingTable 1 (constantProfileFamily r 1 (indicatorWeight U)) := by
    rw [hTorusConjugateEqSmul]
    intro i
    exact ZeroEstimates.TorusWeights.isDecreasingProfile_smul4 _ hst
  have hcg : ZeroEstimates.cut2 p (indicatorWeight U) = indicatorWeight U := by
    simpa using ZeroEstimates.Cone.InterlacingWeights.cut_smul_conj_eq (p := p) hUI (1 : ℝ≥0)
  have e1 : finiteShellPoint S 1 (constantProfileFamily r 1 (indicatorWeight U)) (digitIndex ι r) 0 = ZeroEstimates.Cone.coneSum2 S 1 (constantProfileFamily r 1 (indicatorWeight U)) (digitIndex ι r) :=
    nodeShellPoint_of_constant_rows S hT (fun _ => rfl) digit_coords_nondegenerate (some 0)
  rw [e1, hTorusConjugateEqSmul, ZeroEstimates.Cone.cone_sum_smul S (fun _ => hst) _ digit_coords_nondegenerate]
  congr 1
  rw [LowBlockEstimates.low_eq_diagonal, S.finiteBlockFiltration_diagonal hWithin4.pf (j := fun _ : Fin (r + 1) => 0 + 1) (fun _ => le_rfl)]
  unfold ZeroEstimates.Cone.coneSum2 AuxiliaryTheory.CoordinateModels.Scheme2.diagonalGeneratorSum
  refine congrArg (coneSum Finset.univ) (funext fun l => ?_)
  rw [NatPrimes.unit_generator_basis_vector]
  exact (ZeroEstimates.Cone.layered_digit_sum_step_profile S (ZeroEstimates.Integrability.measurable_supportedRamp hUo.measurableSet)
    ⟨p, ZeroEstimates.Cone.InterlacingWeights.grading_degree_le_of_relation hW hUI⟩ le_rfl
    (LowBlockEstimates.nondegenerate_basis (p := p) (m := 0) (ι := ι) (l : ℕ))).trans
    (congrArg (fun γ => S.G γ 1 1 (coordForm ι (basisVector (l : ℕ) : LevelVector p 0))) hcg)

theorem shifted_point_eq (hW : ZeroEstimates.StandardWindowConventions) (hUo : IsOpen U) (hUI : U ⊆ admissibleWindow p) (hWithin4 : withinBounds p (indicatorWeight U) lam) (v : IntegralProjectivePoint) :
    (nodeShellPoint S 1 (descendingProfileFamily r 1 (indicatorWeight U)) (digitIndex ι r) v ⊞₂ finiteShellPoint S 1 (constantProfileFamily r 1 (indicatorWeight U)) (digitIndex ι r) 0) ⊞₂
        (3 * ((r : ℝ≥0) / 2)) • S.tailPart (indicatorWeight U) lam ι 0 (r + 1) = point2 S U lam ι r v := by
  have hOpposite : Filtration2.IsOpposite (S.finiteBlockFiltration (indicatorWeight U) ι (low p 0 (r + 1))) (S.tailPart (indicatorWeight U) lam ι 0 (r + 1)) :=
    (S.tail_props hWithin4 0 (r + 1)).1
  have hOppositeConsequence := DigitPartitions.orthogonal_of_opposite_cancels_on_steps hOpposite.symm (ramp_point_cancels_on_steps S hW hUo hUI hWithin4 (r := r) (ι := ι) v)
  rw [tangent_point_eq_scaled_block S hW hUo hUI hWithin4]
  unfold point2
  set Z := S.finiteBlockFiltration (indicatorWeight U) ι (low p 0 (r + 1)) with hDataZ
  set N := S.tailPart (indicatorWeight U) lam ι 0 (r + 1) with hN
  set A := nodeShellPoint S 1 (descendingProfileFamily r 1 (indicatorWeight U)) (digitIndex ι r) v with hA
  set c : ℝ≥0 := 3 * ((r : ℝ≥0) / 2) with hcEq
  have hBoxZNEqZero : Z ⊞₂ N = 0 := hOpposite
  have hBoxNZEqZero : N ⊞₂ Z = 0 := hOpposite.symm
  have hOrthogonalNZZ : Orthogonal2 N Z Z := (compatible_self_of_box_eq_zero hBoxZNEqZero).symm
  have e1 : A ⊞₂ (r : ℝ≥0) • Z ⊞₂ c • N = A ⊞₂ ((r : ℝ≥0) • Z ⊞₂ c • N) :=
    Orthogonal2.box_assoc2 (smul_box_eq_zero hBoxNZEqZero c) (hOppositeConsequence.smul_left2 c) ((hOrthogonalNZZ.smul _).smul_left2 c)
  have hc : (r : ℝ≥0) / 2 + r = c := by
    rw [hcEq]
    exact NNReal.eq (by push_cast; ring)
  have e2 : (r : ℝ≥0) • Z ⊞₂ c • N = ((r : ℝ≥0) / 2) • N := by
    have h := (Orthogonal2.box_smul_add_and_cancel hBoxNZEqZero (compatible_zero N Z) ((r : ℝ≥0) / 2) (r : ℝ≥0)).2
    simp only [zero_box] at h
    rw [hc] at h
    rw [box_comm]
    exact h
  rw [e1, e2]

end ZetaTheory.ProjectiveLineShells.StandardDigitPoints
