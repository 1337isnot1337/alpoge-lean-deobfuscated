/- Reading edition
Shows that evaluations of strict minimizers are group equivariant up to perturbation and
preserve stabilizer-fixedness. Assembles these facts into an eventual splitting estimate
bounding a squared distance by 100(m+1).
-/

module

public import P.AuxiliaryBounds.E.EntropyContinuityAndBoxCutEstimates
import P.PrimeCoordinates.C.CombinedFiltrationEvaluationBound

namespace AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates
export _root_.AuxiliaryTheory.PrimeCoordinates (EvaluationTransfer IsBoundedBy HasBoundedFibers action_preserves_bounds_and_grid)
end AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates
namespace AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates.Sc
export _root_.AuxiliaryTheory.PrimeCoordinates.Sc (invLambdaPow)
end AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates.Sc
namespace AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates.EventMeasure
export _root_.AuxiliaryTheory.PrimeCoordinates.EventMeasure (exists_lifted_group_action perturbed_minimizer_eval_dist_sq_le)
end AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates.EventMeasure
namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates
open _root_.AuxiliaryTheory _root_.AuxiliaryTheory.PrimeCoordinates
open MetricCone

variable {K : Type} [Field K] [Infinite K] {W : EquivariantModel K}

theorem dist_smul_eval_at_minimizers_le (L : EvaluationTransfer W.M W.mass) {ι : Type} [Fintype ι] [Nonempty ι] {ν : ι → K} {ϑ : ℝ}
    (hTheta13 : 0 ≤ ϑ) (g : RenamingGroup) {z z' : ι → W.M.F} {ξ compositeMap : Filtration2 L.S} (h : L.IsStrictMinimizer ν ϑ z ξ)
    (h' : L.IsStrictMinimizer ν ϑ z' compositeMap) {δ : ℝ} (hd : ∀ i, dist (g • z i) (z' i) ≤ δ)
    (hπ : ∃ π R, HasBoundedFibers ν π ∧ 0 < ϑ ∧ 0 ≤ R ∧ 2 * R * π ≤ ϑ ∧ ∀ i, IsBoundedBy (z i) R) (c : K) :
    dist (g • L.evalAt c ξ) (L.evalAt c compositeMap) ≤ δ := by
  obtain ⟨π, R, hν, hPiSpec, hR, hRAux, hz⟩ := hπ
  obtain ⟨Ψ, ev, -, -, uniq⟩ := EventMeasure.exists_lifted_group_action L g
  obtain ⟨ζ, hζ, -⟩ := L.exists_strict_minimizer hν hPiSpec hR hRAux (fun i => g • z i)
    fun i => (action_preserves_bounds_and_grid g (δ := 0)).1 (hz i)
  rw [← ev, ← uniq ν ϑ z ξ ζ hTheta13 h hζ]
  exact (L.dist_evalAt_le c _ _).trans <| (hζ.distBound2 h').trans <|
    Finset.expect_le Finset.univ_nonempty fun i _ => hd i

theorem fixed_by_stabilizer_eval_at_minimizer (L : EvaluationTransfer W.M W.mass) {ι Γ : Type} [Fintype ι] [Nonempty ι] {ν : ι → K}
    {ϑ : ℝ} (hTheta13 : 0 ≤ ϑ) {Z : SampleDomain → Γ} {z : ι → W.M.F} (hz : ∀ i, Invariant2 Z (z i)) {ξ : Filtration2 L.S}
    (h : L.IsStrictMinimizer ν ϑ z ξ) (c : K) : Invariant2 Z (L.evalAt c ξ) := by
  intro g hg
  obtain ⟨Ψ, ev, -, -, uniq⟩ := EventMeasure.exists_lifted_group_action L g
  have e : (fun i => g • z i) = z := funext fun i => hz i g hg
  rw [← ev, ← uniq ν ϑ z ξ ξ hTheta13 h (by rwa [e])]

private theorem eventually_exists_nat_scale_bounds3 (c : ℕ) : ∀ᶠ s : Sc in scaleFilter, 20 ≤ s.lam ∧ 0 < s.J ∧ ∃ N : ℕ, 0 < N ∧
    (s.lam ^ c) ^ 2 ≤ N * s.invLambdaPow (c + 1) ^ 2 ∧
    16 * s.J⁻¹ * N ^ 2 * (s.lam ^ c) ^ 4 ≤ s.invLambdaPow (c + 1) ^ 2 := by
  filter_upwards [eventually_le_lambda 20, eventually_mul_lambda_pow_le_J 64 (14 * c + 6)] with s hl hIndexJ
  have hLamPos8 : 0 < s.lam := by linarith
  have hN := Nat.ceil_lt_add_one (by positivity : 0 ≤ s.lam ^ (4 * c + 2))
  have hJPos : 0 < s.J := lt_of_lt_of_le (by positivity) hIndexJ
  refine ⟨hl, hJPos, ⌈s.lam ^ (4 * c + 2)⌉₊,
    Nat.ceil_pos.2 (by positivity), ?_, ?_⟩ <;> rw [Sc.invLambdaPow, inv_pow] <;> field_simp
  · rw [show (s.lam ^ c) ^ 2 * (s.lam ^ (c + 1)) ^ 2 = s.lam ^ (4 * c + 2) by ring]
    exact Nat.le_ceil _
  calc _ ≤ 16 * (2 * s.lam ^ (4 * c + 2)) ^ 2 * (s.lam ^ c) ^ 4 * (s.lam ^ (c + 1)) ^ 2 := by
        gcongr; linarith [one_le_pow₀ (n := 4 * c + 2) (by linarith : 1 ≤ s.lam)]
    _ = 64 * s.lam ^ (14 * c + 6) := by ring
    _ ≤ s.J := hIndexJ

theorem split (c : ℕ) : ∀ᶠ s : Sc in scaleFilter, ∀ {K : Type} [Field K] [Infinite K] (W : EquivariantModel K)
    [W.IsDense] (L : EvaluationTransfer W.M W.mass) {ι Γ Δ : Type} [Fintype ι] [Nonempty ι] [Fintype Γ]
    (ν : ι → K) (ϑ R m : ℝ) (E : SampleDomain → Γ) (Z : SampleDomain → Δ) (x indexedWittVariables z : ι → W.M.F) (x₀ : W.M.F) (c₀ : K)
    (χ psi5 ξ : Filtration2 L.S),
    HasBoundedFibers ν s.J⁻¹ → s.invLambdaPow c ≤ ϑ → R ≤ s.lam ^ c → 0 ≤ m → Uniform2 E → Indep E Z →
    (∀ i, InFixedPolar (x i) ∧ Invariant2 E (x i) ∧ IsBoundedBy (indexedWittVariables i) R ∧ dist (indexedWittVariables i) (x i) ≤ s.invLambdaPow (c + 1)) →
    InFixedPolar x₀ → Invariant2 E x₀ → (∀ i, Invariant2 Z (z i) ∧ IsBoundedBy (z i) R ∧ norm2 (z i) ≤ m) →
    IsBoundedBy χ R → L.totalDegree2 χ ≠ ∞ → ϑ * (L.totalDegree2 χ).toReal ≤ 1 →
    (∀ i, dist (L.evalAt (ν i) χ) (x i) ≤ 3) → dist (L.evalAt c₀ χ) x₀ ≤ 3 →
    L.IsStrictMinimizer ν ϑ z psi5 → IsBoundedBy psi5 R → L.IsStrictMinimizer ν ϑ (fun i => indexedWittVariables i ⊞₂ z i) ξ → IsBoundedBy ξ (2 * R) →
    dist (L.evalAt c₀ ξ) (x₀ ⊞₂ L.evalAt c₀ psi5) ^ 2 ≤ 100 * (m + 1) := by
  filter_upwards [eventually_exists_nat_scale_bounds3 c] with s ⟨hl, hIndexJ, N, hN, hκ, hε⟩
  intro K _ _ W _ L ι Γ Δ _ _ _ ν ϑ R m E Z x indexedWittVariables z x₀ c₀ χ psi5 ξ hν hTheta13 hR hm hE hi hx n₀ f₀ hz hχ fin
    hLe1 controlled_approx_of_same_point dist_le_of_le h₀ r₀ h r
  have hLamPos8 : 0 < s.lam := by linarith
  have one : s.invLambdaPow c * s.lam ^ c = 1 := by rw [Sc.invLambdaPow, ← mul_pow, inv_mul_cancel₀ hLamPos8.ne', one_pow]
  refine EventMeasure.perturbed_minimizer_eval_dist_sq_le hν (inv_nonneg.2 hIndexJ.le) (one_le_pow₀ (by linarith))
    (one.symm.le.trans (mul_le_mul_of_nonneg_right hTheta13 (pow_nonneg hLamPos8.le c))) hR ?_ hN hκ hε hE hi
    hx n₀ f₀ hz hχ fin hLe1 controlled_approx_of_same_point dist_le_of_le h₀ r₀
    (fixed_by_stabilizer_eval_at_minimizer L ((pow_nonneg (inv_nonneg.2 hLamPos8.le) c).trans hTheta13) (fun i => (hz i).1) h₀) h r
  rw [Sc.invLambdaPow, pow_succ, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hLamPos8.ne', one_pow, one_mul, one_div]
  exact inv_anti₀ (by norm_num) hl

end AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates
