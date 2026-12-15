/- Reading edition
Computes the fibre interpolation of ramp table points plus step-cancelling corrections,
expressing it as an affine ramp point with averaged slope and shifted label plus the
interpolation of corrections.
-/

module
public import P.Zeta.A.AffineRampTablesAndIntegralBound
public import P.Zeta.L.LevelOneLineFamily
public import P.Zeta.S.StepCancellationOfRampPoints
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

private theorem point_of_affine_table_decomp (hW : ZeroEstimates.StandardWindowConventions) (hUo : IsOpen U) (hUI : U ⊆ admissibleWindow p) (hWithin4 : withinBounds p (indicatorWeight U) lam)
    {T : ProfileFamily r} (a b : ℝ≥0)
    (hT : T = a • descendingProfileFamily r 1 (indicatorWeight U) + fun _ => ZeroEstimates.Cone.prefixProfile 1 (b • indicatorWeight U)) (u : IntegralProjectivePoint) :
    nodeShellPoint S 1 T (levelOneValues ι r) u =
      a • nodeShellPoint S 1 (descendingProfileFamily r 1 (indicatorWeight U)) (levelOneValues ι r) u ⊞₂ b • S.finiteBlockFiltration (indicatorWeight U) ι (low p 0 (r + 1)) := by
  have hst : ZeroEstimates.IsDecreasingProfile 1 (ZeroEstimates.Cone.prefixProfile 1 (indicatorWeight U)) :=
    ZeroEstimates.Cone.InterlacingWeights.decreasing_truncated_conj (n := 1) hW hUo.measurableSet hUI (j := 1) le_rfl
  have hMapNondeg : Uniform2 (levelOneValues (p := p) ι r) := StandardDigitPoints.digit_coords_nondegenerate
  have hUT : IsDecreasingTable 1 (descendingProfileFamily r 1 (indicatorWeight U)) := StandardDigitPoints.decreasing_profiles_descending_family hW hUo hUI
  have hC : IsDecreasingTable 1 (fun _ : Fin (r + 1) => ZeroEstimates.Cone.prefixProfile 1 (indicatorWeight U)) := fun _ => hst
  have hScaledFamilyCone : IsDecreasingTable 1 (a • descendingProfileFamily r 1 (indicatorWeight U)) := fun i => ZeroEstimates.TorusWeights.isDecreasingProfile_smul4 a (hUT i)
  have hb : (fun _ : Fin (r + 1) => ZeroEstimates.Cone.prefixProfile 1 (b • indicatorWeight U)) =
      b • fun _ : Fin (r + 1) => ZeroEstimates.Cone.prefixProfile 1 (indicatorWeight U) := by
    funext i
    rw [prefix_profile_smul]
    rfl
  have hScaledConstCone : IsDecreasingTable 1 (b • fun _ : Fin (r + 1) => ZeroEstimates.Cone.prefixProfile 1 (indicatorWeight U)) :=
    fun i => ZeroEstimates.TorusWeights.isDecreasingProfile_smul4 b (hC i)
  rw [hT, hb, nodeShellPoint_add S hScaledFamilyCone hScaledConstCone hMapNondeg, windowTerm_smul S hUT a hMapNondeg, windowTerm_smul S hC b hMapNondeg,
    nodeShellPoint_of_constant_rows S hC (fun _ => rfl) hMapNondeg, cone_sum_constant_eq_block_filtration S hW hUo hUI hWithin4]

theorem fibre_interp_ramp_points_eq (hW : ZeroEstimates.StandardWindowConventions) (hUo : IsOpen U) (hUI : U ⊆ admissibleWindow p) (hWithin4 : withinBounds p (indicatorWeight U) lam)
    (hℓ : ∀ v, (ℓ v).weightLevelSet p = v) (N : Finset (OnePoint (ZMod p))) (a b : OnePoint (ZMod p) → ℝ≥0)
    {x : OnePoint (ZMod p) → W.M.F} (hx : ∀ v ∈ N, cancelsOnTriple (linePointFamily S U lam ι r ℓ) (x v))
    (hxl : ∀ v ∈ N, Filtration2.CancelsOnSteps (S.tailPart (indicatorWeight U) lam ι 0 (r + 1)) (S.finiteBlockFiltration (indicatorWeight U) ι (low p 0 (r + 1))) (x v))
    (s : OnePoint (ZMod p)) :
    fibreInterp p N (fun v => nodeShellPoint S 1 (hLimitLeft r (ZeroEstimates.Cone.prefixProfile 1 (a v • indicatorWeight U)) (ZeroEstimates.Cone.prefixProfile 1 (b v • indicatorWeight U)))
        (levelOneValues ι r) (ℓ v) ⊞₂ x v) s =
      nodeShellPoint S 1 (affineRampTable r U (limitDensity N a) (∑ v ∈ N, (b v + (r : ℝ≥0) * a v / 2))) (levelOneValues ι r) (ℓ (limitSlopeMap N a s)) ⊞₂
        fibreInterp p N x s := by
  have hOpposite : Filtration2.IsOpposite (S.finiteBlockFiltration (indicatorWeight U) ι (low p 0 (r + 1))) (S.tailPart (indicatorWeight U) lam ι 0 (r + 1)) :=
    (S.tail_props hWithin4 0 (r + 1)).1
  have hBlockAddTailZero : S.finiteBlockFiltration (indicatorWeight U) ι (low p 0 (r + 1)) ⊞₂ S.tailPart (indicatorWeight U) lam ι 0 (r + 1) = 0 := hOpposite
  have hTailAddBlockZero : S.tailPart (indicatorWeight U) lam ι 0 (r + 1) ⊞₂ S.finiteBlockFiltration (indicatorWeight U) ι (low p 0 (r + 1)) = 0 := by
    rw [MetricCone2.box_comm]; exact hBlockAddTailZero
  have hP : ∀ u : IntegralProjectivePoint, MetricCone.Orthogonal2 (S.finiteBlockFiltration (indicatorWeight U) ι (low p 0 (r + 1))) (S.tailPart (indicatorWeight U) lam ι 0 (r + 1))
      (nodeShellPoint S 1 (descendingProfileFamily r 1 (indicatorWeight U)) (levelOneValues ι r) u) := fun u =>
    (DigitPartitions.orthogonal_of_opposite_cancels_on_steps hOpposite.symm (StandardDigitPoints.ramp_point_cancels_on_steps S hW hUo hUI hWithin4 (r := r) (ι := ι) u)).symm
  have hBlockTailRelation : ∀ u : IntegralProjectivePoint, MetricCone.Orthogonal2 (S.finiteBlockFiltration (indicatorWeight U) ι (low p 0 (r + 1))) (S.tailPart (indicatorWeight U) lam ι 0 (r + 1))
      (nodeShellPoint S 1 (descendingProfileFamily r 1 (indicatorWeight U)) (levelOneValues ι r) u ⊞₂ ((r : ℝ≥0) / 2) • S.tailPart (indicatorWeight U) lam ι 0 (r + 1)) :=
    fun u => Orthogonal2.box hBlockAddTailZero (hP u) ((compatible_self_of_box_eq_zero hTailAddBlockZero).symm.smul _)
  have hUT : ∀ u : IntegralProjectivePoint, nodeShellPoint S 1 (descendingProfileFamily r 1 (indicatorWeight U)) (levelOneValues ι r) u =
      (nodeShellPoint S 1 (descendingProfileFamily r 1 (indicatorWeight U)) (levelOneValues ι r) u ⊞₂ ((r : ℝ≥0) / 2) • S.tailPart (indicatorWeight U) lam ι 0 (r + 1)) ⊞₂
        ((r : ℝ≥0) / 2) • S.finiteBlockFiltration (indicatorWeight U) ι (low p 0 (r + 1)) :=
    fun u => (Orthogonal2.field_point_ext_of_base_change (smul_box_eq_zero hTailAddBlockZero _) ((hP u).symm.smul_left2 _)).symm
  have hxp : ∀ v ∈ N, MetricCone.Orthogonal2 (S.finiteBlockFiltration (indicatorWeight U) ι (low p 0 (r + 1))) (S.tailPart (indicatorWeight U) lam ι 0 (r + 1)) (x v) :=
    fun v hWitness => (DigitPartitions.orthogonal_of_opposite_cancels_on_steps hOpposite.symm (hxl v hWitness)).symm
  have hmul : ∀ (t c : ℝ≥0) (u : IntegralProjectivePoint),
      t • nodeShellPoint S 1 (descendingProfileFamily r 1 (indicatorWeight U)) (levelOneValues ι r) u ⊞₂ c • S.finiteBlockFiltration (indicatorWeight U) ι (low p 0 (r + 1)) =
        t • (nodeShellPoint S 1 (descendingProfileFamily r 1 (indicatorWeight U)) (levelOneValues ι r) u ⊞₂ ((r : ℝ≥0) / 2) • S.tailPart (indicatorWeight U) lam ι 0 (r + 1)) ⊞₂
          (t * ((r : ℝ≥0) / 2) + c) • S.finiteBlockFiltration (indicatorWeight U) ι (low p 0 (r + 1)) := by
    intro t c u
    conv_lhs => rw [hUT u]
    rw [MetricCone2.smul_box, smul_smul, MetricCone2.box_smul_box_smul_add]
  have hA : ∀ v ∈ N,
      nodeShellPoint S 1 (hLimitLeft r (ZeroEstimates.Cone.prefixProfile 1 (a v • indicatorWeight U)) (ZeroEstimates.Cone.prefixProfile 1 (b v • indicatorWeight U))) (levelOneValues ι r) (ℓ v) ⊞₂
          x v =
        (a v • (nodeShellPoint S 1 (descendingProfileFamily r 1 (indicatorWeight U)) (levelOneValues ι r) (ℓ v) ⊞₂ ((r : ℝ≥0) / 2) • S.tailPart (indicatorWeight U) lam ι 0 (r + 1)) ⊞₂
          x v) ⊞₂ (a v * ((r : ℝ≥0) / 2) + b v) • S.finiteBlockFiltration (indicatorWeight U) ι (low p 0 (r + 1)) := by
    intro v hWitness
    rw [point_of_affine_table_decomp S hW hUo hUI hWithin4 (T := hLimitLeft r (ZeroEstimates.Cone.prefixProfile 1 (a v • indicatorWeight U)) (ZeroEstimates.Cone.prefixProfile 1 (b v • indicatorWeight U)))
      (a v) (b v) ?_ (ℓ v), hmul]
    · exact ImportedGap.box_smul_swap_of_orthogonal hOpposite ((hBlockTailRelation _).smul _) (hxp v hWitness) _
    · funext i j μ
      by_cases hj : j < 1 <;>
        simp [hLimitLeft, descendingProfileFamily, ZeroEstimates.Cone.prefixProfile, hj, Pi.add_apply, Pi.smul_apply, nsmul_eq_mul]
  have hScaledSumProperty : fibreInterp p N (fun v => a v • (nodeShellPoint S 1 (descendingProfileFamily r 1 (indicatorWeight U)) (levelOneValues ι r) (ℓ v) ⊞₂
        ((r : ℝ≥0) / 2) • S.tailPart (indicatorWeight U) lam ι 0 (r + 1)) ⊞₂ x v) s =
      limitDensity N a • (nodeShellPoint S 1 (descendingProfileFamily r 1 (indicatorWeight U)) (levelOneValues ι r) (ℓ (limitSlopeMap N a s)) ⊞₂
        ((r : ℝ≥0) / 2) • S.tailPart (indicatorWeight U) lam ι 0 (r + 1)) ⊞₂ fibreInterp p N x s := by
    have h := support_fiber_limit_weighted_add p W.mass (linePointFamily_isTripleExtension S hW hUo hUI hWithin4 hℓ) N
      (fun u => x (Function.invFun (embed2 (K := PrimeFieldClosure p) p) u)) (fun v hWitness => by simpa using hx v hWitness) a
      (fun u => a (Function.invFun (embed2 (K := PrimeFieldClosure p) p) u)) (fun v _ => by simp) s
    unfold fibreInterp
    simp only [linePointFamily, ImportedGap.invFun_projective_embedding] at h
    exact h
  have hle : limitDensity N a * (r : ℝ≥0) / 2 ≤ ∑ v ∈ N, (b v + (r : ℝ≥0) * a v / 2) := by
    calc limitDensity N a * (r : ℝ≥0) / 2 ≤ (∑ v ∈ N, a v) * (r : ℝ≥0) / 2 := by
          gcongr
          exact limitDensity_le_sum N a
      _ = ∑ v ∈ N, (r : ℝ≥0) * a v / 2 := by
          rw [Finset.sum_mul, Finset.sum_div]
          exact Finset.sum_congr rfl fun v _ => by ring
      _ ≤ ∑ v ∈ N, (b v + (r : ℝ≥0) * a v / 2) := Finset.sum_le_sum fun v _ => le_add_self
  have hT : nodeShellPoint S 1 (affineRampTable r U (limitDensity N a) (∑ v ∈ N, (b v + (r : ℝ≥0) * a v / 2))) (levelOneValues ι r)
      (ℓ (limitSlopeMap N a s)) =
        limitDensity N a • (nodeShellPoint S 1 (descendingProfileFamily r 1 (indicatorWeight U)) (levelOneValues ι r) (ℓ (limitSlopeMap N a s)) ⊞₂
          ((r : ℝ≥0) / 2) • S.tailPart (indicatorWeight U) lam ι 0 (r + 1)) ⊞₂
        (∑ v ∈ N, (a v * ((r : ℝ≥0) / 2) + b v)) • S.finiteBlockFiltration (indicatorWeight U) ι (low p 0 (r + 1)) := by
    rw [point_of_affine_table_decomp S hW hUo hUI hWithin4 (T := affineRampTable r U (limitDensity N a) (∑ v ∈ N, (b v + (r : ℝ≥0) * a v / 2)))
      (limitDensity N a) (∑ v ∈ N, (b v + (r : ℝ≥0) * a v / 2) - limitDensity N a * (r : ℝ≥0) / 2) ?_ _, hmul]
    · congr 2
      have e : limitDensity N a * ((r : ℝ≥0) / 2) = limitDensity N a * (r : ℝ≥0) / 2 := by ring
      rw [e, add_tsub_cancel_of_le hle]
      exact Finset.sum_congr rfl fun v _ => by ring
    · funext i j μ
      by_cases hj : j < 1 <;>
        simp [affineRampTable, descendingProfileFamily, ZeroEstimates.Cone.prefixProfile, hj, Pi.add_apply, Pi.smul_apply, nsmul_eq_mul]
      ring
  rw [ImportedGap.projective_op_congr N s hA,
    ZeroEstimates.Cone.PerturbedInterpolationNorm.fibreInterp_boxAdd_smul hOpposite (fun v hWitness => Orthogonal2.box hBlockAddTailZero ((hBlockTailRelation _).smul _) (hxp v hWitness))
      (fun v => a v * ((r : ℝ≥0) / 2) + b v) s, hScaledSumProperty, hT,
    ImportedGap.box_smul_swap_of_orthogonal hOpposite ((hBlockTailRelation _).smul _) (ImportedGap.orthogonal_fibre_interp N s hOpposite hxp) _]

end ZetaTheory.ProjectiveLineShells.LevelOneEnergyBound
