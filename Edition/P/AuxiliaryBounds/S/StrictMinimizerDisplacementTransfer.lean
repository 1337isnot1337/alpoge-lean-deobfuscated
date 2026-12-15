/- Reading edition
Combines an isometric displacement estimate and eventual scale bounds to transfer
approximate invariance from sampled evaluations to a strict minimizer evaluated at zero.
-/

module

public import P.AuxiliaryBounds.S.StrictMinimizerEvaluationSplitting
public import P.PrimeCoordinates.B.BoxAverageEnergyTransfer

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates.EventMeasure
open _root_.AuxiliaryTheory _root_.AuxiliaryTheory.PrimeCoordinates _root_.AuxiliaryTheory.PrimeCoordinates.EventMeasure
open MetricCone

theorem dist_smul_self_le_add_two_mul_dist {X : Type} [MetricSpace X] [MulAction RenamingGroup X] [IsIsometricSMul RenamingGroup X] (g : RenamingGroup)
    (x y : X) : dist (g • x) x ≤ dist (g • y) y + 2 * dist x y := by
  linarith [dist_triangle4 (g • x) (g • y) y x, dist_smul g x y, dist_comm y x]

section
variable {K : Type} [Field K] [Infinite K] {W : EquivariantModel K} {ι Δ : Type} [Fintype ι]

def IsSplitAlong (L : EvaluationTransfer W.M W.mass) (ν : ι → K) (ϑ R τ D : ℝ) (Z : SampleDomain → Δ) (z : ι → W.M.F)
    (u : W.M.F) : Prop :=
  ∀ {Γ : Type} [Fintype Γ] (E : SampleDomain → Γ) (x indexedWittVariables : ι → W.M.F) (x₀ : W.M.F) (χ : Filtration2 L.S) (g : RenamingGroup)
    (δ : ℝ), Uniform2 E → Indep E Z →
    (∀ i, InFixedPolar (x i) ∧ Invariant2 E (x i) ∧ IsBoundedBy (indexedWittVariables i) R ∧ dist (indexedWittVariables i) (x i) ≤ τ) → InFixedPolar x₀ →
    Invariant2 E x₀ → IsBoundedBy χ R → L.totalDegree2 χ ≠ ∞ → ϑ * (L.totalDegree2 χ).toReal ≤ 1 →
    (∀ i, dist (L.evalAt (ν i) χ) (x i) ≤ 3) → dist (L.evalAt 0 χ) x₀ ≤ 3 →
    (∀ i, dist (g • (indexedWittVariables i ⊞₂ z i)) (indexedWittVariables i ⊞₂ z i) ≤ δ) → dist (g • (x₀ ⊞₂ u)) (x₀ ⊞₂ u) ≤ δ + D
end

theorem eventually_inv_lambda_pow_lower_bound :
    ∀ᶠ s : Sc in scaleFilter, 0 < s.invLambdaPow 16 ∧ 0 ≤ s.lam ∧ 2 * (2 * s.lam ^ 5) * s.J⁻¹ ≤ s.invLambdaPow 16 := by
  filter_upwards [eventually_le_lambda 1, eventually_mul_lambda_pow_le_J 4 21] with s hl hIndexJ
  refine ⟨by unfold Sc.invLambdaPow; positivity, by linarith, ?_⟩
  calc _ ≤ 2 * (2 * s.lam ^ 5) * (4 * s.lam ^ 21)⁻¹ := by gcongr
    _ = s.invLambdaPow 16 := by rw [Sc.invLambdaPow, inv_pow]; field_simp; ring

theorem eventually_is_split_along_eval_zero : ∀ᶠ s : Sc in scaleFilter, ∀ {K : Type} [Field K] [Infinite K] (W : EquivariantModel K)
    [W.IsDense] (L : EvaluationTransfer W.M W.mass) {ι Δ : Type} [Fintype ι] [Nonempty ι] (ν : ι → K) (m : ℝ)
    (Z : SampleDomain → Δ) (z : ι → W.M.F) (psi5 : Filtration2 L.S), HasBoundedFibers ν s.J⁻¹ →
    (∀ i, Invariant2 Z (z i) ∧ IsBoundedBy (z i) (s.lam ^ 5) ∧ norm2 (z i) ≤ m) →
    L.IsStrictMinimizer ν (s.invLambdaPow 16) z psi5 → IsBoundedBy psi5 (s.lam ^ 5) →
    IsSplitAlong L ν (s.invLambdaPow 16) (s.lam ^ 5) (s.invLambdaPow 17) (20 * √(m + 1)) Z z (L.evalAt 0 psi5) := by
  filter_upwards [_root_.AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates.split 16, eventually_inv_lambda_pow_lower_bound, eventually_le_lambda 1] with s sp ⟨pos, hLamPos8, hBoundLe5⟩ hl
    K _ _ W _ L ι Δ _ _ ν m Z z psi5 hν hz h₀ r₀
  intro Γ _ E x indexedWittVariables x₀ χ g δ hE hi hx n₀ f₀ hχ fin hLeOne hSamePointApprox hDistBound hg
  have hm : 0 ≤ m := (normOf_nonneg _).trans (hz (Classical.arbitrary ι)).2.2
  have hEachSumBound : ∀ i, IsBoundedBy (indexedWittVariables i ⊞₂ z i) (2 * s.lam ^ 5) := fun i => by
    simpa [two_mul] using (hx i).2.2.1.box (hz i).2.1
  obtain ⟨ξ, hξ, hXiSpec⟩ := L.exists_strict_minimizer hν pos (by positivity) hBoundLe5 _ hEachSumBound
  have sq := sp W L ν (s.invLambdaPow 16) (s.lam ^ 5) m E Z x indexedWittVariables z x₀ 0 χ psi5 ξ hν le_rfl
    (pow_le_pow_right₀ hl (by norm_num)) hm hE hi hx n₀ f₀ hz hχ fin hLeOne hSamePointApprox hDistBound h₀ r₀ hξ hXiSpec
  have hDistLe := (pow_le_pow_iff_left₀ dist_nonneg (by positivity) two_ne_zero).1 (sq.trans
    (by rw [mul_pow, Real.sq_sqrt (by linarith)]; norm_num : _ ≤ (10 * √(m + 1)) ^ 2))
  have move := dist_smul_eval_at_minimizers_le L pos.le g hξ hξ hg ⟨_, _, hν, pos, by positivity, hBoundLe5, hEachSumBound⟩ 0
  linarith [dist_smul_self_le_add_two_mul_dist g (x₀ ⊞₂ L.evalAt 0 psi5) (L.evalAt 0 ξ), dist_comm (L.evalAt 0 ξ) (x₀ ⊞₂ L.evalAt 0 psi5)]

end AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates.EventMeasure
