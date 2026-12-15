/- Reading edition
Develops decreasing profile facts, a binomial shift equivalence, stabilizer invariance of
node and three-point evaluations, and absorption identities, concluding that the base
saturated evaluation is exactly approximated by scaled partitions.
-/

module
public import P.Zeta.N.NodeGradedFamiliesAndPrimeEvaluations
public import P.Zeta.M.MainApproximationStatement
public import P.ZeroEstimates.C.ComponentStatementsForMainAssembly
import P.Zeta.S.ShellPackageLowerBounds
import P.ZeroEstimates.M.MultiCoordinateLayeredConeProperties
import P.ZeroEstimates.S.SingleCoordinateLayeredDigitSumProperties
import P.Zeta.P.PascalShiftMatrixAlgebra
import P.Zeta.T.TriangularChangeOfDigitCoordinates
import P.ZeroEstimates.P.PartitionPairingsAndSignedDigits
import P.PrimeCoordinates.F.FibreInterpolationOrthogonalPairs
import P.PrimeCoordinates.P.ProjectiveInterpolationClosedCones
import P.PrimeCoordinates.S.SupportFiberLimitReparametrization
import P.PrimeCoordinates.S.SignedDigitExpansionPartitions
import P.PrimeCoordinates.D.DigitPartitionGeometryLemmas
import P.PrimeCoordinates.C.CoordinateBlocksAndIndependentCopies
import P.PrimeCoordinates.B.BoxSumAndIndependenceToolkit
import P.Auxiliary.F.FiltrationPairingAndOpposites


@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZetaTheory.Full2.ConeApproximationAssembly
open ZetaTheory.Full2
open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone CompleteCATZeroSpace ZetaTheory.ProjectiveLineShells ZetaTheory.Filter

section Auxiliary9
open AuxiliaryTheory.CoordinateModels

variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} [W.IsDense] {D : WeightedSupportSystem W} (S : Scheme2 D) {n : ℕ}
variable {ϖ : ℝ≥0} {f : ℝ → ℕ}

private theorem isDecreasingProfile_boolIndicator2 (hfm : Measurable f) (hFLe6 : ∀ μ, f μ ≤ n) : ZeroEstimates.IsDecreasingProfile n (IsSaturated2.indicator2 f) := by
  refine ⟨fun j => ?_, ⟨1, fun j μ => ?_⟩, fun j μ => ?_, fun j hj => ?_⟩
  · unfold IsSaturated2.indicator2
    exact Measurable.ite (measurableSet_lt measurable_const hfm) measurable_const measurable_const
  · unfold IsSaturated2.indicator2
    split_ifs <;> simp
  · unfold IsSaturated2.indicator2
    split_ifs with h₁ h₂ <;> simp <;> omega
  · funext μ
    have := hFLe6 μ
    simp only [IsSaturated2.indicator2, Pi.zero_apply]
    rw [ite_eq_right_iff]
    intro h
    exact absurd h (by omega)

private theorem isDecreasingProfile_smul10 {a : ℕ → ℝ → ℝ≥0} (ha : ZeroEstimates.IsDecreasingProfile n a) (t : ℝ≥0) :
    ZeroEstimates.IsDecreasingProfile n (t • a) := by
  obtain ⟨hm, ⟨B, hB⟩, hd, hz⟩ := ha
  refine ⟨fun i => (hm i).const_smul t, ⟨t * B, fun i μ => ?_⟩, fun i μ => ?_, fun i hi => ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (hB i μ) zero_le
  · simp only [Pi.smul_apply, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (hd i μ) zero_le
  · simp [hz i hi]

private theorem smul_scaledIndicator_apply {q : ℕ} (c : Fin (q + 1) → ℕ) (t : ℝ≥0) (i : Fin (q + 1)) :
    (t • IsSaturated2.weightedIndicatorTable c f) i = (t * (c i : ℝ≥0)) • IsSaturated2.indicator2 f := by
  funext j μ
  simp [IsSaturated2.weightedIndicatorTable, nsmul_eq_mul, mul_assoc]

private theorem decreasingFamily_smul_scaledIndicator2 (hfm : Measurable f) (hFLe6 : ∀ μ, f μ ≤ n) {q : ℕ} (c : Fin (q + 1) → ℕ) (t : ℝ≥0) :
    IsDecreasingTable n (t • IsSaturated2.weightedIndicatorTable c f) := fun i => by
  rw [smul_scaledIndicator_apply]
  exact isDecreasingProfile_smul10 (isDecreasingProfile_boolIndicator2 hfm hFLe6) _

private theorem smul_scaledIndicator_le {q : ℕ} (c : Fin (q + 1) → ℕ) (K : ℕ) (hc : ∀ i, c i ≤ K) (t : ℝ≥0)
    (i : Fin (q + 1)) (μ : ℝ) : (t • IsSaturated2.weightedIndicatorTable c f) i 0 μ ≤ t * (K : ℝ≥0) := by
  rw [smul_scaledIndicator_apply]
  simp only [Pi.smul_apply, smul_eq_mul, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ zero_le
  unfold IsSaturated2.indicator2
  split_ifs
  · simpa using (Nat.cast_le (α := ℝ≥0)).2 (hc i)
  · simp

private def binomialShiftEquiv {q : ℕ} (s : ZMod (p ^ n)) : (Fin (q + 1) → ZMod (p ^ n)) ≃ (Fin (q + 1) → ZMod (p ^ n)) where
  toFun x := binomialMatrix s x
  invFun x := binomialMatrix (-s) x
  left_inv x := by simp only [binomialMatrix, Matrix.mulVec_mulVec, pascalShiftMatrix_mul, neg_add_cancel, pascalShiftMatrix_zero, Matrix.one_mulVec]
  right_inv x := by simp only [binomialMatrix, Matrix.mulVec_mulVec, pascalShiftMatrix_mul, add_neg_cancel, pascalShiftMatrix_zero, Matrix.one_mulVec]

private theorem fixedByStabilizer_nodeEval {q : ℕ} {a : ProfileFamily q} (ha : IsDecreasingTable n a) {Z : SampleDomain → Fin (q + 1) → ZMod (p ^ n)}
    (hDataZ : Uniform2 Z) (u : IntegralProjectivePoint) : Invariant2 Z (nodeShellPoint S n a Z u) := by
  cases u with
  | none => exact ZeroEstimates.Cone.cone_sum_fixed_by_stabilizer S (fun i => ha _) hDataZ
  | some w =>
    exact (ZeroEstimates.Cone.cone_sum_fixed_by_stabilizer S ha (Rational2.nondegenerate_binomialMatrix_map hDataZ _)).mono fun ω ω' h => by simp only [h]

private theorem nodeEval_add_absorb {q : ℕ} {a : ProfileFamily q} (ha : IsDecreasingTable n a) {ϱ : ℝ≥0} (hGammaLe10 : ∀ i, ∀ μ ∈ admissibleWindow p, a i 0 μ ≤ ϱ)
    {E E' : SampleDomain → Fin (q + 1) → ZMod (p ^ n)} (hE : Uniform2 (pair2 E E')) (u : IntegralProjectivePoint) :
    nodeShellPoint S n a (fun ω => E ω + E' ω) u ⊞₂ ϱ • partitionValue W E' = nodeShellPoint S n a E u ⊞₂ ϱ • partitionValue W E' := by
  cases u with
  | none => exact ZeroEstimates.Cone.cone_sum_le_scaled_partition S (fun i => ha _) (fun i μ hμ => hGammaLe10 _ μ hμ) E E' hE
  | some w =>
    have hU : Uniform2 (pair2 (fun ω => binomialMatrix (w : ZMod (p ^ n)) (E ω)) fun ω => binomialMatrix (w : ZMod (p ^ n)) (E' ω)) :=
      DigitPartitionGeometry.nondegenerate_pair_comp_balanced hE (uniform_fibers_equiv (binomialShiftEquiv (q := q) (w : ZMod (p ^ n))))
        (uniform_fibers_equiv (binomialShiftEquiv (q := q) (w : ZMod (p ^ n))))
    have hL := ZeroEstimates.Cone.cone_sum_le_scaled_partition S ha hGammaLe10 _ _ hU
    have hF : partitionValue W (fun ω => binomialMatrix (w : ZMod (p ^ n)) (E' ω)) = partitionValue W E' :=
      partitionElement_eq_of_refines (fun ω ω' h => by simp only [h]) fun ω ω' h =>
        (binomialShiftEquiv (q := q) (w : ZMod (p ^ n))).injective h
    have hMapAddEq : (fun ω => binomialMatrix (w : ZMod (p ^ n)) (E ω + E' ω)) =
        fun ω => binomialMatrix (w : ZMod (p ^ n)) (E ω) + binomialMatrix (w : ZMod (p ^ n)) (E' ω) :=
      funext fun ω => Matrix.mulVec_add _ _ _
    show ZeroEstimates.Cone.coneSum2 S n a (fun ω => binomialMatrix (w : ZMod (p ^ n)) (E ω + E' ω)) ⊞₂ ϱ • partitionValue W E' =
      ZeroEstimates.Cone.coneSum2 S n a (fun ω => binomialMatrix (w : ZMod (p ^ n)) (E ω)) ⊞₂ ϱ • partitionValue W E'
    rw [hMapAddEq, ← hF]
    exact hL

private theorem fibreInterp_box_smul2 {Γ Δ : Type} [Fintype Δ] {T : SampleDomain → Δ} (hT : Uniform2 T) {X : SampleDomain → Γ} (hi : Indep T X)
    (N : Finset (OnePoint (ZMod p))) (y : OnePoint (ZMod p) → W.M.F) (hy : ∀ v ∈ N, Invariant2 X (y v))
    (a : OnePoint (ZMod p) → ℝ≥0) (s : OnePoint (ZMod p)) :
    fibreInterp p N (fun v => y v ⊞₂ a v • partitionValue W T) s = fibreInterp p N y s ⊞₂ (∑ v ∈ N, a v) • partitionValue W T := by
  obtain ⟨B, hB, hoff⟩ := Uniform2.exists_representative_of_blocks hT hi
  rw [← hB.top]
  have hk : ∀ v ∈ N.map (embed2 (K := PrimeFieldClosure p) p), Filtration2.CancelsOnSteps (B.top W) (B.neg2 W) (y (Function.invFun (embed2 (K := PrimeFieldClosure p) p) v)) := by
    intro v hVMemMap
    obtain ⟨w, hw, rfl⟩ := Finset.mem_map.1 hVMemMap
    rw [Function.leftInverse_invFun (embed2 (K := PrimeFieldClosure p) p).injective w]
    exact SignedDigitExpansion.cancelsOnSteps_of_adapted ((hy w hw).agreeOff hoff)
  have h := support_fiber_add_smul p (N.map (embed2 (K := PrimeFieldClosure p) p)) (fun v => y (Function.invFun (embed2 (K := PrimeFieldClosure p) p) v)) (embed2 (K := PrimeFieldClosure p) p s) (SignedDigitExpansion.of_equiv2 B) hk
    (fun v => a (Function.invFun (embed2 (K := PrimeFieldClosure p) p) v))
  have hsum : ∑ v ∈ N.map (embed2 (K := PrimeFieldClosure p) p), a (Function.invFun (embed2 (K := PrimeFieldClosure p) p) v) = ∑ v ∈ N, a v := by
    rw [Finset.sum_map]
    exact Finset.sum_congr rfl fun w _ => by rw [Function.leftInverse_invFun (embed2 (K := PrimeFieldClosure p) p).injective w]
  rw [hsum] at h
  exact h

private theorem three_points_distinct : IntegralProjectivePoint.weightLevelSet p (some (-1)) ≠ IntegralProjectivePoint.weightLevelSet p (some (-2)) ∧
    IntegralProjectivePoint.weightLevelSet p (some (-1)) ≠ IntegralProjectivePoint.weightLevelSet p none ∧ IntegralProjectivePoint.weightLevelSet p (some (-2)) ≠ IntegralProjectivePoint.weightLevelSet p none := by
  refine ⟨fun h => ?_, fun h => OnePoint.coe_ne_infty _ h, fun h => OnePoint.coe_ne_infty _ h⟩
  have h' : ((-1 : ℤ) : ZMod p) = ((-2 : ℤ) : ZMod p) := OnePoint.coe_injective h
  push_cast at h'
  have h1 : (1 : ZMod p) = 0 := by linear_combination h'
  exact one_ne_zero h1

private theorem sum_threePoints2 {β : Type*} [AddCommMonoid β] (φ : OnePoint (ZMod p) → β) :
    ∑ v ∈ IsSaturated2.threePoints p, φ v = φ (IntegralProjectivePoint.weightLevelSet p (some (-1))) + φ (IntegralProjectivePoint.weightLevelSet p (some (-2))) + φ (IntegralProjectivePoint.weightLevelSet p none) := by
  classical
  obtain ⟨h₁₂, h₁₃, h₂₃⟩ := three_points_distinct (p := p)
  unfold IsSaturated2.threePoints
  rw [Finset.sum_insert (by simp [h₁₂, h₁₃]), Finset.sum_insert (by simp [h₂₃]), Finset.sum_singleton,
    add_assoc]

private theorem fixedByStabilizer_threePointFun {q : ℕ} {t₁ t₂ t₃ : ProfileFamily q} (h₁ : IsDecreasingTable n t₁) (h₂ : IsDecreasingTable n t₂) (h₃ : IsDecreasingTable n t₃)
    {Z : SampleDomain → Fin (q + 1) → ZMod (p ^ n)} (hDataZ : Uniform2 Z) (v : OnePoint (ZMod p)) :
    Invariant2 Z (IsSaturated2.threePointFun S n t₁ t₂ t₃ Z v) := by
  unfold IsSaturated2.threePointFun
  split_ifs
  · exact fixedByStabilizer_nodeEval S h₃ hDataZ _
  · exact fixedByStabilizer_nodeEval S h₂ hDataZ _
  · exact fixedByStabilizer_nodeEval S h₁ hDataZ _

private theorem saturatedEval_zero_approx (hϖ : 0 < ϖ) (hfm : Measurable f) (hFLe6 : ∀ μ, f μ ≤ n) (r : ℕ) :
    ApproxLe 0 (IsSaturated2.normalizedThreePointFibreInterp S n ϖ 0 r f) fun Z => ((4 * r : ℕ) : ℝ≥0) • partitionValue W Z := by
  classical
  intro E E' hE
  have hT₁ := decreasingFamily_smul_scaledIndicator2 hfm hFLe6 (fun i : Fin (0 + 1) => 3 * (0 - (i : ℕ))) ϖ
  have hT₃ := decreasingFamily_smul_scaledIndicator2 hfm hFLe6 (fun i : Fin (0 + 1) => 4 * (0 - (i : ℕ) + r)) ϖ
  have hb₁ : ∀ i, ∀ μ ∈ admissibleWindow p, (ϖ • IsSaturated2.weightedIndicatorTable (fun i : Fin (0 + 1) => 3 * (0 - (i : ℕ))) f) i 0 μ ≤
      ϖ * ((0 : ℕ) : ℝ≥0) := fun i μ _ => smul_scaledIndicator_le _ _ (fun i => by omega) ϖ i μ
  have hScaledComponentBound : ∀ i, ∀ μ ∈ admissibleWindow p, (ϖ • IsSaturated2.weightedIndicatorTable (fun i : Fin (0 + 1) => 4 * (0 - (i : ℕ) + r)) f) i 0 μ ≤
      ϖ * ((4 * r : ℕ) : ℝ≥0) := fun i μ _ => smul_scaledIndicator_le _ _ (fun i => by omega) ϖ i μ
  have hS : Uniform2 (pair2 (fun ω => E ω + E' ω) E') := DigitPartitionGeometry.nondegenerate_pair_add_left hE
  have hT : Uniform2 E' := Locality.nondegenerate_snd_of_pair hE
  have hi₁ : Indep E' fun ω => E ω + E' ω := (WeightedDigitApproximation.indep_of_nondegenerate_pair hS).symm
  have hi₀ : Indep E' E := (WeightedDigitApproximation.indep_of_nondegenerate_pair hE).symm
  have hu₁ : Uniform2 fun ω => E ω + E' ω := Locality.nondegenerate_fst_of_pair hS
  have hNondegE : Uniform2 E := Locality.nondegenerate_fst_of_pair hE
  obtain ⟨h₁₂, h₁₃, h₂₃⟩ := three_points_distinct (p := p)
  let c : OnePoint (ZMod p) → ℝ≥0 := fun v =>
    if v = IntegralProjectivePoint.weightLevelSet p none then ϖ * ((4 * r : ℕ) : ℝ≥0) else ϖ * ((0 : ℕ) : ℝ≥0)
  let L := IsSaturated2.threePointFun S n (ϖ • IsSaturated2.weightedIndicatorTable (fun i : Fin (0 + 1) => 3 * (0 - (i : ℕ))) f)
    (ϖ • IsSaturated2.weightedIndicatorTable (fun i : Fin (0 + 1) => 3 * (0 - (i : ℕ))) f)
    (ϖ • IsSaturated2.weightedIndicatorTable (fun i : Fin (0 + 1) => 4 * (0 - (i : ℕ) + r)) f)
  have hBoxTensorAddEq : ∀ v, L (fun ω => E ω + E' ω) v ⊞₂ c v • partitionValue W E' = L E v ⊞₂ c v • partitionValue W E' := by
    intro v
    dsimp only [L, c]
    unfold IsSaturated2.threePointFun
    split_ifs
    · exact nodeEval_add_absorb S hT₃ hScaledComponentBound hE _
    · exact nodeEval_add_absorb S hT₁ hb₁ hE _
    · exact nodeEval_add_absorb S hT₁ hb₁ hE _
  have hsum : ∑ v ∈ IsSaturated2.threePoints p, c v = ϖ * ((4 * r : ℕ) : ℝ≥0) := by
    rw [sum_threePoints2]
    simp only [c, h₁₃, h₂₃, if_false, if_true]
    push_cast
    ring
  have k₁ := fibreInterp_box_smul2 hT hi₁ (IsSaturated2.threePoints p) (L fun ω => E ω + E' ω)
    (fun v _ => fixedByStabilizer_threePointFun S hT₁ hT₁ hT₃ hu₁ v) c (IntegralProjectivePoint.weightLevelSet p (some 0))
  have k₀ := fibreInterp_box_smul2 hT hi₀ (IsSaturated2.threePoints p) (L E) (fun v _ => fixedByStabilizer_threePointFun S hT₁ hT₁ hT₃ hNondegE v) c
    (IntegralProjectivePoint.weightLevelSet p (some 0))
  rw [hsum] at k₁ k₀
  have key : fibreInterp p (IsSaturated2.threePoints p) (L fun ω => E ω + E' ω) (IntegralProjectivePoint.weightLevelSet p (some 0)) ⊞₂
      (ϖ * ((4 * r : ℕ) : ℝ≥0)) • partitionValue W E' =
      fibreInterp p (IsSaturated2.threePoints p) (L E) (IntegralProjectivePoint.weightLevelSet p (some 0)) ⊞₂ (ϖ * ((4 * r : ℕ) : ℝ≥0)) • partitionValue W E' := by
    rw [← k₁, ← k₀]
    exact congrArg (fun z => fibreInterp p (IsSaturated2.threePoints p) z (IntegralProjectivePoint.weightLevelSet p (some 0))) (funext hBoxTensorAddEq)
  have hF : ((4 * r : ℕ) : ℝ≥0) • partitionValue W E' = ϖ⁻¹ • ((ϖ * ((4 * r : ℕ) : ℝ≥0)) • partitionValue W E') := by
    rw [smul_smul, ← mul_assoc, inv_mul_cancel₀ hϖ.ne', one_mul]
  show dist (ϖ⁻¹ • fibreInterp p (IsSaturated2.threePoints p) (L fun ω => E ω + E' ω) (IntegralProjectivePoint.weightLevelSet p (some 0)) ⊞₂
      ((4 * r : ℕ) : ℝ≥0) • partitionValue W E') (ϖ⁻¹ • fibreInterp p (IsSaturated2.threePoints p) (L E) (IntegralProjectivePoint.weightLevelSet p (some 0)) ⊞₂
      ((4 * r : ℕ) : ℝ≥0) • partitionValue W E') ≤ 0
  rw [hF, ← smul_box, ← smul_box, key, dist_self]

end Auxiliary9



theorem saturated_eval_approx_budget_cone : ∃ c : ℕ, ∀ (w : ZeroEstimates.Setup2) (sc : InfiniteDepthScaling) (g : ExtendedGridPoint), ScaleConditions2 c sc g →
    (g.β * sc.T) ^ c ≤ sc.G → PrimePowerApproximation.isAdmissible2 sc → sc.G ^ c ≤ sc.ω.Λ →
    ∀ (Θ : ℝ) (r : ℕ), 1 ≤ r → r ≤ sc.n → (r : ℝ) ≤ Θ → 100 ≤ Θ → Θ ^ c ≤ sc.T →
      sc.n * Real.log sc.Y ≤ Θ → Real.log (g.β * sc.T) ≤ Θ → g.η ≤ 1 / 10 →
    ∀ (ϖ : ℝ≥0) (i₀ : ℕ), i₀ + ⌈Real.log 2 / g.η⌉₊ ≤ g.K →
      (ϖ : ℝ) = 2 / 5 * (g.β * Real.exp (i₀ * g.η)) →
    ∀ f : ℕ → ℕ, (∀ i, f i ≤ sc.n) →
      (∀ i, f i ≠ 0 → i < g.K ∧ g.schemeTensor i ⊆ Set.Icc (3 * (ϖ : ℝ)) (4 * ϖ)) →
    ∀ i₁ kl logTwoSteps : ℕ, sc.ω.ForMostGoodPrimes (PrimePowerApproximation.lowDigitSum sc 6) fun P =>
        ApproxLe (PrimePowerApproximation.lowDigitSum sc 6) (hkLe4 sc.n ϖ 0 r g f P) (budgetConePrimeEval (w := w) r 0 r sc.n g i₁ kl logTwoSteps P) := by
  classical
  refine ⟨0, ?_⟩
  intro w sc g _ _ _ _ Θ r _ hrn _ _ _ _ _ _ ϖ i₀ _ hϖ f hFLe6 hft i₁ kl logTwoSteps
  have hVarpiPos : 0 < ϖ := by
    have h0 : (0 : ℝ) < ϖ := by
      rw [hϖ]
      have := g.betaPos
      positivity
    exact_mod_cast h0
  have hdisj : ∀ i j : ℕ, ∀ μ, μ ∈ g.schemeTensor i → μ ∈ g.schemeTensor j → i = j := by
    intro i j μ hi hj
    by_contra hNonzero
    rcases Nat.lt_or_gt_of_ne hNonzero with h | h
    · have h1 : g.β * Real.exp ((i + 1 : ℕ) * g.η) ≤ g.β * Real.exp (j * g.η) := by
        gcongr
        · exact g.betaPos.le
        · exact g.etaPos.le
        · exact_mod_cast h
      have := hi.2
      have := hj.1
      push_cast at h1
      linarith
    · have h1 : g.β * Real.exp ((j + 1 : ℕ) * g.η) ≤ g.β * Real.exp (i * g.η) := by
        gcongr
        · exact g.betaPos.le
        · exact g.etaPos.le
        · exact_mod_cast h
      have := hj.2
      have := hi.1
      push_cast at h1
      linarith
  have hIndexLeN : ∀ μ, gridWeightSum g f μ ≤ sc.n := by
    intro μ
    unfold gridWeightSum
    by_cases hex : ∃ i ∈ Finset.range g.K, μ ∈ g.schemeTensor i
    · obtain ⟨i, hiMem, hμ⟩ := hex
      rw [Finset.sum_eq_single_of_mem i hiMem fun j _ hji => if_neg fun hMemJ => hji (hdisj j i μ hMemJ hμ)]
      rw [if_pos hμ]
      exact hFLe6 i
    · push_neg at hex
      rw [Finset.sum_eq_zero fun i hi => if_neg (hex i hi)]
      exact Nat.zero_le _
  have hfm : Measurable (gridWeightSum g f) := by
    unfold gridWeightSum
    refine Finset.measurable_sum _ fun i _ => ?_
    exact Measurable.ite measurableSet_Ioc measurable_const measurable_const
  have hLowDigitSumNonneg : 0 ≤ PrimePowerApproximation.lowDigitSum sc 6 := by
    unfold PrimePowerApproximation.lowDigitSum
    exact Real.rpow_nonneg (by linarith [sc.hundred_le_T]) _
  have key : ∀ P : Nat.Primes, ApproxLe (PrimePowerApproximation.lowDigitSum sc 6) (hkLe4 sc.n ϖ 0 r g f P) (budgetConePrimeEval (w := w) r 0 r sc.n g i₁ kl logTwoSteps P) := by
    intro P
    by_cases h : 7 ≤ (P : ℕ)
    · intro E E' hE
      let e : (Unit × Fin (0 + 1) → ZMod ((P : ℕ) ^ sc.n)) ≃ (Fin (0 + 1) → ZMod ((P : ℕ) ^ sc.n)) :=
        Equiv.arrowCongr (Equiv.punitProd (Fin (0 + 1))) (Equiv.refl _)
      have hDataZ : Uniform2 (pair2 (fun ω (i : Fin (0 + 1)) => E ω ((), i)) fun ω i => E' ω ((), i)) :=
        DigitPartitionGeometry.nondegenerate_pair_comp_balanced hE (uniform_fibers_equiv e) (uniform_fibers_equiv e)
      have hZ' : Uniform2 fun ω (i : Fin (0 + 1)) => E' ω ((), i) := Locality.nondegenerate_snd_of_pair hDataZ
      have h0 := saturatedEval_zero_approx (w.sys P h) hVarpiPos hfm hIndexLeN r _ _ hDataZ
      have hst : ∀ _ : Fin (0 + 1), ZeroEstimates.IsDecreasingProfile sc.n (ZeroEstimates.Cone.prefixProfile sc.n (1 : ℝ → ℝ≥0)) := by
        intro _
        refine ⟨fun m => ?_, ⟨1, fun m μ => ?_⟩, fun m μ => ?_, fun m hm => ?_⟩
        · unfold ZeroEstimates.Cone.prefixProfile
          split_ifs
          · exact measurable_const
          · exact measurable_const
        · unfold ZeroEstimates.Cone.prefixProfile
          split_ifs <;> simp
        · unfold ZeroEstimates.Cone.prefixProfile
          split_ifs <;> simp <;> omega
        · unfold ZeroEstimates.Cone.prefixProfile
          rw [if_neg (by omega)]
      have hb : ∀ F : SampleDomain → Fin (0 + 1) → ZMod ((P : ℕ) ^ sc.n), Uniform2 F →
          ZeroEstimates.Cone.coneSum2 (w.sys P h) sc.n (scaledBandProfile r 0 r sc.n g i₁ kl logTwoSteps) F =
            ((4 * r : ℕ) : ℝ≥0) • partitionValue (w.core P).W' F := by
        intro F hF
        have hScaledBoxBudgetEq : scaledBandProfile r 0 r sc.n g i₁ kl logTwoSteps =
            ((4 * r : ℕ) : ℝ≥0) • fun _ : Fin (0 + 1) => ZeroEstimates.Cone.prefixProfile sc.n (1 : ℝ → ℝ≥0) := by
          funext i j μ
          have hFiveMulSub : 5 * r - r = 4 * r := by omega
          simp only [scaledBandProfile, ZeroEstimates.Cone.prefixProfile, Pi.smul_apply, smul_eq_mul, hFiveMulSub]
          split_ifs <;> simp
        have hF0 : Uniform2 fun ω => F ω 0 := ((nondegenerate_family_iff (E := fun α ω => F ω α)).1 hF).1 0
        rw [hScaledBoxBudgetEq, ZeroEstimates.Cone.cone_sum_smul _ hst _ hF]
        congr 1
        have hu : (Finset.univ : Finset (Fin (0 + 1))) = {0} := by
          ext i
          simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
          exact Fin.fin_one_eq_zero i
        simp only [ZeroEstimates.Cone.coneSum2]
        rw [hu, finsetBoxSum_singleton]
        rw [ZeroEstimates.Cone.layered_digit_sum_unit_step _ w.uniform_zilber_pink_of_reduction le_rfl hF0]
        refine partitionElement_eq_of_refines (fun ω ω' hω => ?_) fun ω ω' hω => ?_
        · simp only [Function.comp, hω]
        · funext i
          have hi : i = 0 := Fin.fin_one_eq_zero i
          subst hi
          simpa [Function.comp, reduce2, ZMod.natCast_zmod_val] using hω
      simp only [hkLe4, budgetConePrimeEval, h, ↓reduceDIte]
      rw [hb _ hZ']
      exact h0.trans hLowDigitSumNonneg
    · intro E E' _
      simp only [hkLe4, budgetConePrimeEval, h, ↓reduceDIte]
      rw [dist_self]
      exact hLowDigitSumNonneg
  unfold PrimeWeights2.ForMostGoodPrimes
  rw [Finset.filter_false_of_mem fun P _ => not_not.2 (key P), Finset.sum_empty]
  exact hLowDigitSumNonneg

end ZetaTheory.Full2.ConeApproximationAssembly
