/- Reading edition
Collects compatibility of window terms with reduction of the modulus, with scalar
multiplication of weights, with stabilizer projection, and with admissibility of indicator
weights on measurable sets.
-/

module

public import P.Zeta.K.KappaFoldGramLowerBound
public import P.Zeta.P.ProjectiveNodeLevels
public import P.Zeta.N.NodeFilterFamilies
public import P.Zeta.F.FilterKernelAndPlaceTransforms
import P.ZeroEstimates.S.SingleCoordinateLayeredDigitSumProperties
import P.ZeroEstimates.M.MultiCoordinateLayeredConeProperties
import P.ZeroEstimates.C.CATZeroMidpointAndLayeredSumDistance
import P.Zeta.T.TriangularChangeOfDigitCoordinates
import P.Zeta.G.GeometricBandWindowIntervals
import P.PrimeCoordinates.P.PAdicDigitsAndFinitaryLinearActions
import P.PrimeCoordinates.R.RenamingGroupFixedProjection
import P.PrimeCoordinates.N.NondegenerateVariablesAndDigitRecombination
import P.Zeta.S.ShellPointTriangularInvariance
import P.Zeta.L.LayeredDigitSumProfileEstimates
import P.PrimeCoordinates.R.RenamingGroupStabilizerProjections
import P.CoordinateModels.P.PairedLevelFunctionOrder
import P.PrimeCoordinates.C.CutOutWeightProjections
import P.PrimeCoordinates.F.FixedPolarOrthogonalityAndBoxSums
import P.PrimeCoordinates.S.SignedDigitExpansionPartitions
import P.PrimeCoordinates.F.FixedPointProjectionsInConeGeometry
import P.PrimeCoordinates.P.PartitionElementsAndEntropyGeometry
import P.PrimeCoordinates.D.DigitPartitionGeometryLemmas
import P.PrimeCoordinates.B.BoxSumAndControlledApproxCalculus
import P.PrimeCoordinates.G.GeneralPositionDigitPartitions
import P.PrimeCoordinates.F.FixedPointProjectionStabilizer
import P.Auxiliary.O.OrthogonalOppositePairsInConeMetrics
import P.Auxiliary.C.ConeMetricInnerProductLemmas
import P.Auxiliary.F.FiniteRangeFiltrationIntegrals
import P.Auxiliary.T.TripleFiltrationShiftedSteps
import P.PrimeCoordinates.F.FiniteProbabilityRenamingCouplings

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.Filter.WindowStability

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.ProjectiveLineShells ZetaTheory.Filter

section Digits

variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} [W.IsDense] {D : WeightedSupportSystem W} (S : AuxiliaryTheory.CoordinateModels.Scheme2 D)

theorem nondegenerate_eval2 {σ Γ : Type} [Fintype σ] [DecidableEq σ] [Fintype Γ] {F : SampleDomain → σ → Γ} (hF : Uniform2 F)
    (α : σ) : Uniform2 fun ω => F ω α :=
  ((nondegenerate_family_iff (E := fun α ω => F ω α)).1 hF).1 α

theorem binomialMatrix_reduce {r m n : ℕ} (hmn : m ≤ n) (v : ℤ) (x : Fin (r + 1) → ZMod (p ^ n)) (i : Fin (r + 1)) :
    reduce2 p m (binomialMatrix (v : ZMod (p ^ n)) x i) = binomialMatrix (v : ZMod (p ^ m)) (fun l => reduce2 p m (x l)) i := by
  simp only [reduce_eq_castHom hmn, binomialMatrix, pascalShiftMatrix, Matrix.mulVec, dotProduct, map_sum, map_mul, map_pow, map_natCast,
    map_intCast]

theorem windowTerm_eq_of_reduce {r m n : ℕ} (hmn : m ≤ n) {a : ProfileFamily r} (ha : IsDecreasingTable m a) {Z : SampleDomain → Fin (r + 1) → ZMod (p ^ n)}
    (hDataZ : Uniform2 Z) (v : IntegralProjectivePoint) :
    nodeShellPoint S n a Z v = nodeShellPoint S m a (fun ω i => reduce2 p m (Z ω i)) v := by
  cases v with
  | none =>
    simp only [nodeShellPoint, infinityShellPoint, ZeroEstimates.Cone.coneSum2]
    refine finsetBoxSum_congr fun α _ => ?_
    exact (ZeroEstimates.Cone.layered_digit_sum_truncate S (ha (Fin.rev α)) hmn (nondegenerate_eval2 hDataZ α)).2
  | some u =>
    simp only [nodeShellPoint, finiteShellPoint, ZeroEstimates.Cone.coneSum2]
    refine finsetBoxSum_congr fun α _ => ?_
    rw [(ZeroEstimates.Cone.layered_digit_sum_truncate S (ha α) hmn (nondegenerate_eval2 (ZetaTheory.ProjectiveLineShells.Rational2.nondegenerate_binomialMatrix_map hDataZ _) α)).2]
    congr 1
    funext ω
    exact binomialMatrix_reduce hmn u (Z ω) α

theorem isDecreasingProfile_nsmul {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : IsDecreasingProfile n a) (k : ℕ) : IsDecreasingProfile n (k • a) := by
  have h := ZetaTheory.LayeredProfileEstimates.isDecreasingProfile_smul3 ha (k : ℝ≥0)
  rwa [Nat.cast_smul_eq_nsmul] at h

theorem isAdmissible_indicator {m : ℕ} {𝒥 : Set ℝ} (hMeasurable3 : MeasurableSet 𝒥) :
    IsDecreasingTable m (descendingProfileFamily m m (𝒥.indicator fun _ => (1 : ℝ≥0))) := fun i =>
  isDecreasingProfile_nsmul (ZetaTheory.Filter.BandWindows.isDecreasingProfile_truncatedRamp hMeasurable3 m) _

theorem windowTerm_smul {r n : ℕ} {a : ProfileFamily r} (ha : IsDecreasingTable n a) (c : ℝ≥0) {Z : SampleDomain → Fin (r + 1) → ZMod (p ^ n)}
    (hDataZ : Uniform2 Z) (v : IntegralProjectivePoint) : nodeShellPoint S n (c • a) Z v = c • nodeShellPoint S n a Z v := by
  cases v with
  | none => exact ZeroEstimates.Cone.cone_sum_smul S (fun i => ha (Fin.rev i)) c hDataZ
  | some u => exact ZeroEstimates.Cone.cone_sum_smul S ha c (ZetaTheory.ProjectiveLineShells.Rational2.nondegenerate_binomialMatrix_map hDataZ _)

theorem fixedByStabilizer_boxSum3 {Γ : Type} {Z : SampleDomain → Γ} {σ : Type} (s : Finset σ) (u : σ → W.M.F)
    (hu : ∀ i ∈ s, Invariant2 Z (u i)) : Invariant2 Z (coneSum s u) := by
  unfold coneSum
  have hl : ∀ i ∈ s.toList, Invariant2 Z (u i) := fun i hi => hu i (Finset.mem_toList.mp hi)
  generalize s.toList = l at hl ⊢
  induction l with
  | nil => exact fun g _ => action_zero g
  | cons a l ih =>
    simp only [List.map_cons, List.foldr_cons]
    exact EquivariantPartitions.fixed_box (hl a (by simp)) (ih fun i hi => hl i (by simp [hi]))

theorem fixedByStabilizer_windowFibreSum {κ r n : ℕ} (level2 : ℝ≥0) {𝒥 : Set ℝ} (hMeasurable3 : MeasurableSet 𝒥)
    {Z : SampleDomain → Fin κ → Fin (r + 1) → ZMod (p ^ n)} (hDataZ : Uniform2 Z) (hrn : r ≤ n) :
    Invariant2 Z (scaledWindowFibreSum S level2 𝒥 Z) := by
  unfold scaledWindowFibreSum
  refine AuxiliaryTheory.CoordinateModels.LevelFunctionOrder.fixedByStabilizer_fibreInterp (fun x _ => fixedByStabilizer_boxSum3 _ _ fun k _ => ?_) _
  refine Invariant2.mono (ZetaTheory.ProjectiveLineShells.nodeShellPoint_fixedByStabilizer S (fun i => ?_) (nondegenerate_eval2 hDataZ k) _) fun ω ω' h => by rw [h]
  exact ZetaTheory.LayeredProfileEstimates.isDecreasingProfile_smul3 (ZeroEstimates.Cone.StageBounds.is_decreasing_profile_mono9 (isAdmissible_indicator hMeasurable3 i) hrn) _

theorem windowFibreSum_reduce {κ r n : ℕ} (hrn : r ≤ n) (level2 : ℝ≥0) {𝒥 : Set ℝ} (hMeasurable3 : MeasurableSet 𝒥)
    {Z : SampleDomain → Fin κ → Fin (r + 1) → ZMod (p ^ n)} (hDataZ : Uniform2 Z) :
    scaledWindowFibreSum S level2 𝒥 Z = scaledWindowFibreSum S level2 𝒥 (fun ω k i => reduce2 p r (Z ω k i)) := by
  unfold scaledWindowFibreSum
  congr 1
  funext x
  refine finsetBoxSum_congr fun k _ => ?_
  exact windowTerm_eq_of_reduce S hrn (fun i => ZetaTheory.LayeredProfileEstimates.isDecreasingProfile_smul3 (isAdmissible_indicator hMeasurable3 i) _) (nondegenerate_eval2 hDataZ k) _

theorem weight_auxNode_eq (v : Fin 3) : nodeWeight (nodeOfIndex2 v) = 5 * (complementWeight v).toNNReal := by
  apply NNReal.coe_injective
  fin_cases v <;> simp [nodeWeight, nodeOfIndex2, complementWeight, A, Real.coe_toNNReal'] <;> norm_num

theorem fibreInterp_eq_windowFibreSum {κ m : ℕ} (ϖ : ℝ≥0) {𝒥 : Set ℝ} (hMeasurable3 : MeasurableSet 𝒥)
    {E : SampleDomain → Fin κ → Fin (m + 1) → ZMod (p ^ m)} (hE : Uniform2 E) :
    fibreInterp p (nodeLevels p) (fun x => (ϖ * nodeWeight (nodeOfIndex2 (nodeIndex p x))) • coneSum Finset.univ fun k : Fin κ =>
      nodeShellPoint S m (fun i : Fin (m + 1) => ((m : ℕ) - (i : ℕ)) • ZeroEstimates.Cone.prefixProfile m (𝒥.indicator fun _ => (1 : ℝ≥0)))
        (fun o => E o k) (nodeOfIndex2 (nodeIndex p x))) (IntegralProjectivePoint.weightLevelSet p (some 0)) = scaledWindowFibreSum S (5 * ϖ) 𝒥 E := by
  unfold scaledWindowFibreSum
  congr 1
  funext x
  rw [smul_box_sum]
  refine finsetBoxSum_congr fun k _ => ?_
  rw [show (fun i : Fin (m + 1) => ((m : ℕ) - (i : ℕ)) • ZeroEstimates.Cone.prefixProfile m (𝒥.indicator fun _ => (1 : ℝ≥0))) =
      descendingProfileFamily m m (𝒥.indicator fun _ => (1 : ℝ≥0)) from rfl,
    ← windowTerm_smul S (isAdmissible_indicator hMeasurable3) _ (nondegenerate_eval2 hE k), weight_auxNode_eq]
  congr 2
  ring

end Digits

section Approximation5

variable {K : Type} [Field K] {W : EquivariantModel K} {Γ : Type} [Fintype Γ]

theorem stabilizerProj_smul4 (Z : SampleDomain → Γ) (c : ℝ≥0) (z : W.M.F) : stabilizerProj Z (c • z) = c • stabilizerProj Z z := by
  have hp := subcone_projection_estimates (stabilizer_fixed_closed_subcone Z).1 (stabilizer_fixed_closed_subcone Z).2 z
  have hp1 : Invariant2 Z (stabilizerProj Z z) := hp.1
  have hp2 : pairing2 z (stabilizerProj Z z) = norm2 (stabilizerProj Z z) ^ 2 := hp.2.1
  have hp3 : ∀ u, Invariant2 Z u → pairing2 z u ≤ pairing2 (stabilizerProj Z z) u := fun u hu => hp.2.2.1 u hu
  refine EquivariantIndependence.proj_eq_of_gram_bounds (stabilizer_fixed_closed_subcone Z).1 (stabilizer_fixed_closed_subcone Z).2 ((stabilizer_fixed_closed_subcone Z).1.smul c _ hp1)
    (fun v hv => ?_) ?_
  · rw [MetricCone.inner_smul_left2, MetricCone.inner_smul_left2]
    exact mul_le_mul_of_nonneg_left (hp3 v hv) (NNReal.coe_nonneg c)
  · rw [MetricCone.normOf_smul, MetricCone.inner_smul_smul, hp2]
    exact le_of_eq (by ring)

theorem cutOut_smul_comm [W.IsDense] {X : SampleDomain → Γ} (hX : Uniform2 X) {u : W.M.F} (hu : Invariant2 X u) (θ c : ℝ≥0) :
    cut2 W (c * θ) (c • u) = c • cut2 W θ u := by
  obtain ⟨B, hB⟩ := DigitPartitionGeometry.exists_signed_digit_expansion2 hX
  have hcu : Invariant2 X (c • u) := (stabilizer_fixed_closed_subcone X).1.smul c _ hu
  rw [signedStep_eq hB hcu (c * θ), signedStep_eq hB hu θ, mul_smul, ← MetricCone.smul_box, stabilizerProj_smul4]

end Approximation5

section Bounds5

theorem bounds_of_reduce {σ : Type} [Fintype σ] [DecidableEq σ] {p : ℕ} [Fact p.Prime] {m n : ℕ} (hmn : m ≤ n) {τ : ℝ}
    {E : σ → SampleDomain → ZMod (p ^ n)} {V : σ → SampleDomain → ℤ} (h : Bounds5 τ E V) :
    Bounds5 τ (fun α ω => reduce2 p m (E α ω)) V := by
  refine ⟨?_, fun α => le_trans (AuxiliaryTheory.PrimeCoordinates.FiniteProbability.prob_mono fun ω hω => ?_) (h.2 α)⟩
  · refine AuxiliaryTheory.EffectiveMixedShimuraModelForm.HenselLift.nondegenerate_surjective_add_map h.1 (fun x α => reduce2 p m (x α)) (fun a b => ?_) (fun y => ?_)
    · funext α
      exact reduce_add hmn (a α) (b α)
    · refine ⟨fun α => ((y α).val : ZMod (p ^ n)), funext fun α => ?_⟩
      show reduce2 p m (((y α).val : ℕ) : ZMod (p ^ n)) = y α
      rw [reduce_eq_castHom hmn, map_natCast, ZMod.natCast_zmod_val]
  · intro he
    apply hω
    show reduce2 p m (E α ω) = project2 (p ^ m) (V α) ω
    rw [he]
    simp only [project2, reduce_eq_castHom hmn, map_intCast]

end Bounds5

end ZetaTheory.Filter.WindowStability
