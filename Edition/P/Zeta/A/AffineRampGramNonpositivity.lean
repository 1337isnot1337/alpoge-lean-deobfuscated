/- Reading edition
Proves that an affine ramp point has nonpositive gram pairing with any fixed element whose
pairing with the tail part is nonnegative, under the standard window conventions.
-/

module
public import P.Zeta.A.AffineRampTablesAndIntegralBound
public import P.Zeta.L.LevelOneLineFamily
public import P.Zeta.R.RampTableBasicProperties
public import P.Zeta.S.ShellPointTriangularInvariance
public import P.ZeroEstimates.M.MultiCoordinateLayeredConeProperties
public import P.ZeroEstimates.S.StepProfileSubtractionAndDistanceIdentities
public import P.ZeroEstimates.P.ProjectiveAveragesWithPartitionTerms
public import P.ZeroEstimates.C.ConeOrthogonalityAndFibreExtraction
public import P.CoordinateModels.L.LowBlockFiltrationEstimates
public import P.CoordinateModels.F.FiniteBlockFiltrationDiagonals
public import P.PrimeCoordinates.B.BoxSumAndControlledApproxCalculus
public import P.PrimeCoordinates.D.DigitReductionAndAdaptedBases
public import P.PrimeCoordinates.T.TransportedProjectiveLinePairs
public import P.Auxiliary.O.OrthogonalOppositePairsInConeMetrics
public import P.Auxiliary.B.BoxMidpointGramIdentities

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZetaTheory.ProjectiveLineShells.LevelOneEnergyBound
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.CoordinateModels MetricCone CompleteCATZeroSpace LocalModels ZetaTheory.ProjectiveLineShells

variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} [W.IsDense] {D : WeightedSupportSystem W} (S : Scheme2 D) {r : ℕ}

variable {U : Set ℝ} {lam : ℝ≥0} {ι : ℕ ↪ ℕ} {ℓ : OnePoint (ZMod p) → IntegralProjectivePoint}

private theorem prefix_profile_smul (t : ℝ≥0) (γ : ℝ → ℝ≥0) :
    ZeroEstimates.Cone.prefixProfile 1 (t • γ) = t • ZeroEstimates.Cone.prefixProfile 1 γ := by
  funext j μ
  simp only [ZeroEstimates.Cone.prefixProfile, Pi.smul_apply]
  split_ifs <;> simp

private theorem cone_sum_constant_eq_block_filtration (hW : ZeroEstimates.StandardWindowConventions) (hUo : IsOpen U) (hUI : U ⊆ admissibleWindow p) (hWithin4 : withinBounds p (indicatorWeight U) lam) :
    ZeroEstimates.Cone.coneSum2 S 1 (fun _ : Fin (r + 1) => ZeroEstimates.Cone.prefixProfile 1 (indicatorWeight U)) (levelOneValues ι r) =
      S.finiteBlockFiltration (indicatorWeight U) ι (low p 0 (r + 1)) := by
  have hcg : ZeroEstimates.cut2 p (indicatorWeight U) = indicatorWeight U := by
    simpa using ZeroEstimates.Cone.InterlacingWeights.cut_smul_conj_eq (p := p) hUI (1 : ℝ≥0)
  rw [LowBlockEstimates.low_eq_diagonal, S.finiteBlockFiltration_diagonal hWithin4.pf (j := fun _ : Fin (r + 1) => 0 + 1) (fun _ => le_rfl)]
  unfold ZeroEstimates.Cone.coneSum2 AuxiliaryTheory.CoordinateModels.Scheme2.diagonalGeneratorSum
  refine congrArg (coneSum Finset.univ) (funext fun l => ?_)
  rw [NatPrimes.unit_generator_basis_vector]
  exact (ZeroEstimates.Cone.layered_digit_sum_step_profile S (ZeroEstimates.Integrability.measurable_supportedRamp hUo.measurableSet)
    ⟨p, ZeroEstimates.Cone.InterlacingWeights.grading_degree_le_of_relation hW hUI⟩ le_rfl
    (LowBlockEstimates.nondegenerate_basis (p := p) (m := 0) (ι := ι) (l : ℕ))).trans
    (congrArg (fun γ => S.G γ 1 1 (coordForm ι (basisVector (l : ℕ) : LevelVector p 0))) hcg)

theorem affine_ramp_gram_nonpos (hW : ZeroEstimates.StandardWindowConventions) (hUo : IsOpen U) (hUI : U ⊆ admissibleWindow p) (hWithin4 : withinBounds p (indicatorWeight U) lam)
    (δ σ : ℝ≥0) (w : IntegralProjectivePoint) {point5 : W.M.F} (hWp : FixedByFiniteCoordStabilizer point5)
    (hneg : 0 ≤ pairing2 (S.tailPart (indicatorWeight U) lam ι 0 (r + 1)) point5) :
    pairing2 (nodeShellPoint S 1 (affineRampTable r U δ σ) (levelOneValues ι r) w) point5 ≤ 0 := by
  set t : Fin (r + 1) → ℝ≥0 := fun i => δ * ((r - (i : ℕ) : ℕ) : ℝ≥0) + (σ - δ * (r : ℝ≥0) / 2) with htDef2
  set K : ℝ≥0 := ∑ i, t i with hKEq
  have hTLeK : ∀ i, t i ≤ K := fun i => Finset.single_le_sum (fun j _ => (zero_le : (0 : ℝ≥0) ≤ t j)) (Finset.mem_univ i)
  have hst : ZeroEstimates.IsDecreasingProfile 1 (ZeroEstimates.Cone.prefixProfile 1 (indicatorWeight U)) :=
    ZeroEstimates.Cone.InterlacingWeights.decreasing_truncated_conj (n := 1) hW hUo.measurableSet hUI (j := 1) le_rfl
  have hMapNondeg : Uniform2 (levelOneValues (p := p) ι r) := StandardDigitPoints.digit_coords_nondegenerate
  have hT : affineRampTable r U δ σ = fun i => t i • ZeroEstimates.Cone.prefixProfile 1 (indicatorWeight U) := by
    funext i
    show ZeroEstimates.Cone.prefixProfile 1 ((δ * ((r - (i : ℕ) : ℕ) : ℝ≥0) + (σ - δ * (r : ℝ≥0) / 2)) • indicatorWeight U) = _
    rw [prefix_profile_smul]
  have hC : IsDecreasingTable 1 (fun _ : Fin (r + 1) => ZeroEstimates.Cone.prefixProfile 1 (indicatorWeight U)) := fun _ => hst
  have hA : IsDecreasingTable 1 (affineRampTable r U δ σ) := by
    rw [hT]
    exact fun i => ZeroEstimates.TorusWeights.isDecreasingProfile_smul4 (t i) hst
  have hB : IsDecreasingTable 1 (fun i : Fin (r + 1) => (K - t i) • ZeroEstimates.Cone.prefixProfile 1 (indicatorWeight U)) :=
    fun i => ZeroEstimates.TorusWeights.isDecreasingProfile_smul4 (K - t i) hst
  have hsum : affineRampTable r U δ σ + (fun i : Fin (r + 1) => (K - t i) • ZeroEstimates.Cone.prefixProfile 1 (indicatorWeight U)) =
      K • fun _ : Fin (r + 1) => ZeroEstimates.Cone.prefixProfile 1 (indicatorWeight U) := by
    rw [hT]
    funext i
    simp only [Pi.add_apply, Pi.smul_apply]
    rw [← add_smul, add_tsub_cancel_of_le (hTLeK i)]
  have hSumEq : nodeShellPoint S 1 (affineRampTable r U δ σ) (levelOneValues ι r) w ⊞₂
      nodeShellPoint S 1 (fun i : Fin (r + 1) => (K - t i) • ZeroEstimates.Cone.prefixProfile 1 (indicatorWeight U)) (levelOneValues ι r) w =
      K • S.finiteBlockFiltration (indicatorWeight U) ι (low p 0 (r + 1)) := by
    rw [← nodeShellPoint_add S hA hB hMapNondeg, hsum, windowTerm_smul S hC K hMapNondeg, nodeShellPoint_of_constant_rows S hC (fun _ => rfl) hMapNondeg,
      cone_sum_constant_eq_block_filtration S hW hUo hUI hWithin4]
  have hSumZero : S.finiteBlockFiltration (indicatorWeight U) ι (low p 0 (r + 1)) ⊞₂ S.tailPart (indicatorWeight U) lam ι 0 (r + 1) = 0 :=
    (S.tail_props hWithin4 0 (r + 1)).1
  have h1 := inner_box_left_of_compatible point5 (nodeShellPoint S 1 (affineRampTable r U δ σ) (levelOneValues ι r) w)
    (nodeShellPoint S 1 (fun i : Fin (r + 1) => (K - t i) • ZeroEstimates.Cone.prefixProfile 1 (indicatorWeight U)) (levelOneValues ι r) w)
  rw [hSumEq, inner_smul_right2] at h1
  have h2 := inner_box_left_of_compatible point5 (S.finiteBlockFiltration (indicatorWeight U) ι (low p 0 (r + 1))) (S.tailPart (indicatorWeight U) lam ι 0 (r + 1))
  rw [hSumZero, inner_zero_right2] at h2
  have h3 := gram_nodeShellPoint_nonneg S hB hMapNondeg w hWp
  rw [inner_comm] at h3 hneg
  rw [inner_comm]
  have hK0 : (0 : ℝ) ≤ (K : ℝ) := K.coe_nonneg
  have h4 : (K : ℝ) * pairing2 point5 (S.finiteBlockFiltration (indicatorWeight U) ι (low p 0 (r + 1))) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hK0 (by linarith)
  linarith

end ZetaTheory.ProjectiveLineShells.LevelOneEnergyBound
