/- Reading edition
Defines a condition transferring uniform displacement bounds to evaluation at zero and
proves it eventually for bounded minimizing filtrations with error 20√(m + 1).
-/

module

public import P.PrimeCoordinates.E.EvaluationMinimizerSplitting
public import P.PrimeCoordinates.I.IndependentCopyAveragingAndEvaluation

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates.IteratedContraction
open MetricCone

theorem displacement_le_add_two_mul_dist {X : Type} [MetricSpace X] [MulAction RenamingGroup X] [IsIsometricSMul RenamingGroup X] (g : RenamingGroup) (x y : X) :
    dist (g • x) x ≤ dist (g • y) y + 2 * dist x y := by
  linarith [dist_triangle4 (g • x) (g • y) y x, _root_.dist_smul g x y, dist_comm y x]

section
variable {K : Type} [Field K] [Infinite K] {W : EquivariantModel K} {ι Δ : Type} [Fintype ι]

def IsSplitAlong (L : EvaluationTransfer W.M W.mass) (ν : ι → K) (ϑ R τ D : ℝ) (Z : SampleDomain → Δ) (z : ι → W.M.F) (u : W.M.F) : Prop :=
  ∀ {Γ : Type} [Fintype Γ] (E : SampleDomain → Γ) (x indexedWittVariables : ι → W.M.F) (x₀ : W.M.F) (χ : Filtration2 L.S) (g : RenamingGroup) (δ : ℝ),
    Uniform2 E → Indep E Z → (∀ i, InFixedPolar (x i) ∧ Invariant2 E (x i) ∧ IsBoundedBy (indexedWittVariables i) R ∧ dist (indexedWittVariables i) (x i) ≤ τ) → InFixedPolar x₀ →
    Invariant2 E x₀ → IsBoundedBy χ R → L.totalDegree2 χ ≠ ∞ → ϑ * (L.totalDegree2 χ).toReal ≤ 1 → (∀ i, dist (L.evalAt (ν i) χ) (x i) ≤ 3) →
    dist (L.evalAt 0 χ) x₀ ≤ 3 → (∀ i, dist (g • (indexedWittVariables i ⊞₂ z i)) (indexedWittVariables i ⊞₂ z i) ≤ δ) →
    dist (g • (x₀ ⊞₂ u)) (x₀ ⊞₂ u) ≤ δ + D
end

theorem eventually_exception_rate_dominates : ∀ᶠ s : Sc in scaleFilter, 0 < s.invLambdaPow 16 ∧ 0 ≤ s.lam ∧ 2 * (2 * s.lam ^ 5) * s.J⁻¹ ≤ s.invLambdaPow 16 := by
  filter_upwards [eventually_le_lambda 1, eventually_mul_lambda_pow_le_J 4 21] with s hl hIndexJ
  have pos : 0 < s.lam := by linarith
  refine ⟨by unfold Sc.invLambdaPow; positivity, pos.le, ?_⟩
  calc _ ≤ 2 * (2 * s.lam ^ 5) * (4 * s.lam ^ 21)⁻¹ := by gcongr
    _ = s.invLambdaPow 16 := by rw [Sc.invLambdaPow, inv_pow]; field_simp; ring

theorem eventually_minimizer_transfer : ∀ᶠ s : Sc in scaleFilter, ∀ {K : Type} [Field K] [Infinite K] (W : EquivariantModel K) [W.IsDense]
    (L : EvaluationTransfer W.M W.mass) {ι Δ : Type} [Fintype ι] [Nonempty ι] (ν : ι → K) (m : ℝ) (Z : SampleDomain → Δ)
    (z : ι → W.M.F) (pZero : Filtration2 L.S), HasBoundedFibers ν s.J⁻¹ → (∀ i, Invariant2 Z (z i) ∧ IsBoundedBy (z i) (s.lam ^ 5) ∧ norm2 (z i) ≤ m) →
    L.IsStrictMinimizer ν (s.invLambdaPow 16) z pZero → IsBoundedBy pZero (s.lam ^ 5) →
    IsSplitAlong L ν (s.invLambdaPow 16) (s.lam ^ 5) (s.invLambdaPow 17) (20 * √(m + 1)) Z z (L.evalAt 0 pZero) := by
  filter_upwards [split 16, eventually_exception_rate_dominates, eventually_le_lambda 1] with s hs ⟨hComparisonStep, hl, hπ⟩ hl₁ K _ _ W _ L ι Δ _ _ ν m Z z pZero hν hz h₀ r₀
    Γ _ E x indexedWittVariables x₀ χ g δ hE hi hx n₀ f₀ hχ fin dg controlled_approx_of_same_point dist_le_of_le hg
  have hm : 0 ≤ m := (normOf_nonneg _).trans (hz (Classical.arbitrary ι)).2.2
  have range : ∀ i, IsBoundedBy (indexedWittVariables i ⊞₂ z i) (2 * s.lam ^ 5) := fun i => two_mul (s.lam ^ 5) ▸ (hx i).2.2.1.box (hz i).2.1
  obtain ⟨ξ, h, r⟩ := L.exists_strict_minimizer hν hComparisonStep (by positivity) hπ _ range
  have close := hs W L ν _ _ m E Z x indexedWittVariables z x₀ 0 χ pZero ξ hν le_rfl (pow_le_pow_right₀ hl₁ (by norm_num)) hm hE hi hx n₀ f₀
    hz hχ fin dg controlled_approx_of_same_point dist_le_of_le h₀ r₀ h r
  have close' : dist (L.evalAt 0 ξ) (x₀ ⊞₂ L.evalAt 0 pZero) ≤ 10 * √(m + 1) := by
    refine (abs_le_of_sq_le_sq' (close.trans_eq ?_) (by positivity)).2
    rw [mul_pow, Real.sq_sqrt (by linarith)]
    norm_num
  have move := dist_smul_eval_minimizer_le L hComparisonStep.le g h h hg ⟨_, _, hν, hComparisonStep, by positivity, hπ, range⟩ 0
  linarith [displacement_le_add_two_mul_dist g (x₀ ⊞₂ L.evalAt 0 pZero) (L.evalAt 0 ξ), dist_comm (L.evalAt 0 ξ) (x₀ ⊞₂ L.evalAt 0 pZero)]

end AuxiliaryTheory.PrimeCoordinates.IteratedContraction
