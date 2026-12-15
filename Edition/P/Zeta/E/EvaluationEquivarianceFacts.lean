/- Reading edition
Proves indicator profiles are decreasing, grid weight sums are bounded and measurable,
node evaluations commute with renaming, and saturated and cone evaluations are
equivariant.
-/

module
public import P.Zeta.N.NodeGradedFamiliesAndPrimeEvaluations
public import P.Zeta.B.BudgetApproxSplitting
import P.Zeta.T.ThreePointInterpolationProperties
import P.Zeta.S.ShellPackageLowerBounds
import P.ZeroEstimates.M.MultiCoordinateLayeredConeProperties
import P.ZeroEstimates.S.SingleCoordinateLayeredDigitSumProperties
import P.Zeta.P.PascalShiftMatrixAlgebra
import P.Zeta.T.TriangularChangeOfDigitCoordinates
import P.PrimeCoordinates.C.CoordinateBlocksAndIndependentCopies
import P.PrimeCoordinates.B.BoxSumAndIndependenceToolkit

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZetaTheory.Full2.ConeApproximationAssembly
open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.CoordinateModels MetricCone CompleteCATZeroSpace ZetaTheory.ProjectiveLineShells ZetaTheory.Filter ZetaTheory.Full2

section Local

variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} [W.IsDense] {D : WeightedSupportSystem W} (S : Scheme2 D) {n : ℕ}

private theorem isDecreasingProfile_boolIndicator {f : ℝ → ℕ} (hfm : Measurable f) (hFLe6 : ∀ μ, f μ ≤ n) : ZeroEstimates.IsDecreasingProfile n (IsSaturated2.indicator2 f) := by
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

private theorem decreasingFamily_smul_scaledIndicator {f : ℝ → ℕ} (hfm : Measurable f) (hFLe6 : ∀ μ, f μ ≤ n) {q : ℕ} (c : Fin (q + 1) → ℕ)
    (t : ℝ≥0) : IsDecreasingTable n (t • IsSaturated2.weightedIndicatorTable c f) := fun i => by
  have : (t • IsSaturated2.weightedIndicatorTable c f) i = (t * (c i : ℝ≥0)) • IsSaturated2.indicator2 f := by
    funext j μ
    simp [IsSaturated2.weightedIndicatorTable, nsmul_eq_mul, mul_assoc]
  rw [this]
  exact isDecreasingProfile_smul3 (isDecreasingProfile_boolIndicator hfm hFLe6) _

private theorem nodeEval_rename_equivariant {q : ℕ} {a : ProfileFamily q} (ha : IsDecreasingTable n a) (g : RenamingGroup) {E : SampleDomain → Fin (q + 1) → ZMod (p ^ n)}
    (hE : Uniform2 E) (u : IntegralProjectivePoint) : g • nodeShellPoint S n a E u = nodeShellPoint S n a (rename2 g E) u := by
  cases u with
  | none => exact (ZeroEstimates.Cone.cone_sum_equivariant_polar S (fun i => ha _)).eqv g E hE
  | some w => exact (ZeroEstimates.Cone.cone_sum_equivariant_polar S ha).eqv g _ (Rational2.nondegenerate_binomialMatrix_map hE _)

private theorem eqv_saturatedEval {ϖ : ℝ≥0} {f : ℝ → ℕ} (hfm : Measurable f) (hFLe6 : ∀ μ, f μ ≤ n) (m k : ℕ) :
    Eqv (IsSaturated2.normalizedThreePointFibreInterp S n ϖ m k f) := by
  intro g E hE
  have hT₁ := decreasingFamily_smul_scaledIndicator hfm hFLe6 (fun i : Fin (m + 1) => 3 * (m - (i : ℕ))) ϖ
  have hT₃ := decreasingFamily_smul_scaledIndicator hfm hFLe6 (fun i : Fin (m + 1) => 4 * (m - (i : ℕ) + k)) ϖ
  unfold IsSaturated2.normalizedThreePointFibreInterp
  rw [smul_comm g ϖ⁻¹, smul_projective_op]
  refine congrArg (fun z => ϖ⁻¹ • fibreInterp p (IsSaturated2.threePoints p) z (IntegralProjectivePoint.weightLevelSet p (some 0))) (funext fun v => ?_)
  unfold IsSaturated2.threePointFun
  split_ifs
  · exact nodeEval_rename_equivariant S hT₃ g hE _
  · exact nodeEval_rename_equivariant S hT₁ g hE _
  · exact nodeEval_rename_equivariant S hT₁ g hE _

end Local

theorem gridWeightSum_le (g : ExtendedGridPoint) {f : ℕ → ℕ} {n : ℕ} (hFLe6 : ∀ i, f i ≤ n) (μ : ℝ) : gridWeightSum g f μ ≤ n := by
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
  unfold gridWeightSum
  by_cases hex : ∃ i ∈ Finset.range g.K, μ ∈ g.schemeTensor i
  · obtain ⟨i, hiMem, hμ⟩ := hex
    rw [Finset.sum_eq_single_of_mem i hiMem fun j _ hji => if_neg fun hMemJ => hji (hdisj j i μ hMemJ hμ)]
    rw [if_pos hμ]
    exact hFLe6 i
  · push_neg at hex
    rw [Finset.sum_eq_zero fun i hi => if_neg (hex i hi)]
    exact Nat.zero_le _

theorem measurable_gridWeightSum (g : ExtendedGridPoint) (f : ℕ → ℕ) : Measurable (gridWeightSum g f) := by
  unfold gridWeightSum
  refine Finset.measurable_sum _ fun i _ => ?_
  exact Measurable.ite measurableSet_Ioc measurable_const measurable_const

theorem eqv_saturatedPrimeEval {w : ZeroEstimates.Setup2} (n : ℕ) (ϖ : ℝ≥0) (m k : ℕ) (g : ExtendedGridPoint) {f : ℕ → ℕ} (hFLe6 : ∀ i, f i ≤ n)
    (P : Nat.Primes) : Eqv (hkLe4 (w := w) n ϖ m k g f P) := by
  intro γ E hE
  by_cases h : 7 ≤ (P : ℕ)
  · simp only [hkLe4, dif_pos h]
    exact eqv_saturatedEval (w.sys P h) (measurable_gridWeightSum g f) (gridWeightSum_le g hFLe6) m k γ _ (nondegenerate_unit_drop hE)
  · simp only [hkLe4, dif_neg h]
    exact action_zero γ

theorem eqv_coneEval_tiered {w : ZeroEstimates.Setup2} (n m : ℕ) (hmn : m ≤ n) (g : ExtendedGridPoint) (i₀ kl logTwoSteps : ℕ) (P : Nat.Primes) :
    Eqv (fun E : SampleDomain → Unit × Fin (m + 1) → ZMod ((P : ℕ) ^ n) => if h : 7 ≤ (P : ℕ) then
      ZeroEstimates.Cone.coneSum2 (w.sys P h) n (fun i => (5 * m : ℝ≥0) • BlockIndex3.tieredWeight g (κ := 1) i₀ kl logTwoSteps ((0 : Fin 1), i))
        (fun o i => E o ((), i)) else (0 : (w.core P).W'.M.F)) := by
  intro γ E hE
  by_cases h : 7 ≤ (P : ℕ)
  · simp only [dif_pos h]
    exact (ZeroEstimates.Cone.cone_sum_equivariant_polar (w.sys P h) fun i => isDecreasingProfile_smul3 (isDecreasingProfile_tieredWeight g hmn i₀ kl logTwoSteps _) _).eqv γ _
      (nondegenerate_unit_drop hE)
  · simp only [dif_neg h]
    exact action_zero γ

end ZetaTheory.Full2.ConeApproximationAssembly
