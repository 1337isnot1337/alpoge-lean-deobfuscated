/- Reading edition
States for the transfer scale regime that the exception rate eventually dominates powers
of λ and that strict minimizers eventually satisfy the split-along property with explicit
λ-dependent parameters.
-/

module
public import P.PrimeCoordinates.S.StrictMinimizerEvaluationSplittingPart3
public import P.PrimeCoordinates.B.BoxAverageEnergyTransfer
public import P.Arithmetic.E.ExplicitScaleFilterEstimatesPart2
public import P.PrimeCoordinates.S.StrictMinimizerEvaluationSplittingPart4
public import P.PrimeCoordinates.S.SplitAlongDefinitionEventualPart2

@[expose] public section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates.EventMeasure
variable [ArithmeticCore.canTransfer.logT]
open MetricCone
section
variable {K : Type} [Field K] [Infinite K] {W : EquivariantModel K} {ι Δ : Type} [Fintype ι]
end
theorem _root_.ArithmeticCore.canTransfer.eventually_exception_rate_dominates : ∀ᶠ s : Sc in ArithmeticCore.canTransfer.scaleFilter, 0 < s.invLambdaPow 16 ∧ 0 ≤ s.lam ∧ 2 * (2 * s.lam ^ 5) * s.J⁻¹ ≤ s.invLambdaPow 16 := by
  filter_upwards [ArithmeticCore.canTransfer.eventually_le_lambda 1 (ArithmeticCore.canTransfer.le_T_of_le_million (by norm_num)),
    ArithmeticCore.canTransfer.eventually_mul_lambda_pow_le_J 4 21 (ArithmeticCore.canTransfer.le_T_of_le_million (by norm_num)) (ArithmeticCore.canTransfer.affineLineGrading (by intro _ _; omega))] with s hl hIndexJ
  have pos : 0 < s.lam := by linarith
  refine ⟨by unfold Sc.invLambdaPow; positivity, pos.le, ?_⟩
  calc _ ≤ 2 * (2 * s.lam ^ 5) * (4 * s.lam ^ 21)⁻¹ := by gcongr
    _ = s.invLambdaPow 16 := by rw [Sc.invLambdaPow, inv_pow]; field_simp; ring
theorem _root_.ArithmeticCore.canTransfer.eventually_minimizer_transfer : ∀ᶠ s : Sc in ArithmeticCore.canTransfer.scaleFilter, ∀ {K : Type} [Field K] [Infinite K] (W : EquivariantModel K) [W.IsDense]
    (L : EvaluationTransfer W.M W.mass) {ι Δ : Type} [Fintype ι] [Nonempty ι] (ν : ι → K) (m : ℝ) (Z : SampleDomain → Δ)
    (z : ι → W.M.F) (psi5 : Filtration2 L.S), HasBoundedFibers ν s.J⁻¹ → (∀ i, Invariant2 Z (z i) ∧ IsBoundedBy (z i) (s.lam ^ 5) ∧ norm2 (z i) ≤ m) →
    L.IsStrictMinimizer ν (s.invLambdaPow 16) z psi5 → IsBoundedBy psi5 (s.lam ^ 5) →
    IsSplitAlong L ν (s.invLambdaPow 16) (s.lam ^ 5) (s.invLambdaPow 17) (20 * √(m + 1)) Z z (L.evalAt 0 psi5) := by
  filter_upwards [ArithmeticCore.canTransfer.split 16 (ArithmeticCore.canTransfer.affineLineGrading (by intro _ _; omega)),
    ArithmeticCore.canTransfer.eventually_exception_rate_dominates,
    ArithmeticCore.canTransfer.eventually_le_lambda 1 (ArithmeticCore.canTransfer.le_T_of_le_million (by norm_num))] with s hs ⟨hTheta13, hl, hπ⟩ hl₁ K _ _ W _ L ι Δ _ _ ν m Z z psi5 hν hz h₀ r₀
    Γ _ E x indexedWittVariables x₀ χ g δ hE hi hx n₀ f₀ hχ fin dg controlled_approx_of_same_point dist_le_of_le hg
  have hm : 0 ≤ m := (normOf_nonneg _).trans (hz (Classical.arbitrary ι)).2.2
  have range : ∀ i, IsBoundedBy (indexedWittVariables i ⊞₂ z i) (2 * s.lam ^ 5) := fun i => two_mul (s.lam ^ 5) ▸ (hx i).2.2.1.box (hz i).2.1
  obtain ⟨ξ, h, r⟩ := L.exists_strict_minimizer hν hTheta13 (by positivity) hπ _ range
  have close := hs W L ν _ _ m E Z x indexedWittVariables z x₀ 0 χ psi5 ξ hν le_rfl (pow_le_pow_right₀ hl₁ (by norm_num)) hm hE hi hx n₀ f₀
    hz hχ fin dg controlled_approx_of_same_point dist_le_of_le h₀ r₀ h r
  have close' : dist (L.evalAt 0 ξ) (x₀ ⊞₂ L.evalAt 0 psi5) ≤ 10 * √(m + 1) := by
    refine (abs_le_of_sq_le_sq' (close.trans_eq ?_) (by positivity)).2
    rw [mul_pow, Real.sq_sqrt (by linarith)]
    norm_num
  have move := dist_smul_eval_minimizer_le L hTheta13.le g h h hg ⟨_, _, hν, hTheta13, by positivity, hπ, range⟩ 0
  linarith [displacement_le_add_two_mul_dist g (x₀ ⊞₂ L.evalAt 0 psi5) (L.evalAt 0 ξ), dist_comm (L.evalAt 0 ξ) (x₀ ⊞₂ L.evalAt 0 psi5)]
end AuxiliaryTheory.PrimeCoordinates.EventMeasure
