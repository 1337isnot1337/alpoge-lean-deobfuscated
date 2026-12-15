/- Reading edition
Establishes stability and stabilizer invariance of evaluated minimizers and bounds the
squared distance between a combined evaluation and the sum of separate contributions.
-/

module

public import P.PrimeCoordinates.B.BoxWitnessConstruction
import P.PrimeCoordinates.P.PerturbedMinimizerEvaluationBound

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates
open MetricCone

variable {K : Type} [Field K] [Infinite K] {W : EquivariantModel K}

theorem dist_smul_eval_minimizer_le (L : EvaluationTransfer W.M W.mass) {ι : Type} [Fintype ι] [Nonempty ι] {ν : ι → K} {ϑ : ℝ} (hComparisonStep : 0 ≤ ϑ)
    (g : RenamingGroup) {z z' : ι → W.M.F} {ξ combined : Filtration2 L.S} (h : L.IsStrictMinimizer ν ϑ z ξ) (h' : L.IsStrictMinimizer ν ϑ z' combined) {δ : ℝ}
    (hd : ∀ i, dist (g • z i) (z' i) ≤ δ)
    (hπ : ∃ π R, HasBoundedFibers ν π ∧ 0 < ϑ ∧ 0 ≤ R ∧ 2 * R * π ≤ ϑ ∧ ∀ i, IsBoundedBy (z i) R) (c : K) :
    dist (g • L.evalAt c ξ) (L.evalAt c combined) ≤ δ := by
  obtain ⟨π, R, hν, pos, hR, hπ, hz⟩ := hπ
  obtain ⟨Ψ, ev, -, -, push⟩ := IteratedContraction.exists_lifted_group_action L g
  obtain ⟨ζ, hζ, -⟩ := L.exists_strict_minimizer hν pos hR hπ (fun i => g • z i) fun i => (action_preserves_bounds_and_grid (δ := 0) g).1 (hz i)
  rw [← ev, ← push ν ϑ z ξ ζ hComparisonStep h hζ]
  exact (L.dist_evalAt_le c ζ combined).trans ((hζ.distBound2 h').trans (Finset.expect_le Finset.univ_nonempty fun i _ => hd i))
theorem fixed_by_stabilizer_eval_minimizer (L : EvaluationTransfer W.M W.mass) {ι Γ : Type} [Fintype ι] [Nonempty ι] {ν : ι → K} {ϑ : ℝ} (hComparisonStep : 0 ≤ ϑ)
    {Z : SampleDomain → Γ} {z : ι → W.M.F} (hz : ∀ i, Invariant2 Z (z i)) {ξ : Filtration2 L.S} (h : L.IsStrictMinimizer ν ϑ z ξ) (c : K) :
    Invariant2 Z (L.evalAt c ξ) := fun g hg => by
  obtain ⟨Ψ, ev, -, -, push⟩ := IteratedContraction.exists_lifted_group_action L g
  rw [← ev, ← push ν ϑ z ξ ξ hComparisonStep h (by simpa only [hz _ g hg] using h)]

private theorem eventually_exists_split_sample_size (c : ℕ) : ∀ᶠ s : Sc in scaleFilter, 20 ≤ s.lam ∧ 0 < s.J ∧ ∃ N : ℕ, 0 < N ∧
    (s.lam ^ c) ^ 2 ≤ N * s.invLambdaPow (c + 1) ^ 2 ∧ 16 * s.J⁻¹ * N ^ 2 * (s.lam ^ c) ^ 4 ≤ s.invLambdaPow (c + 1) ^ 2 := by
  filter_upwards [eventually_le_lambda 20, eventually_le_J 1, eventually_mul_lambda_pow_le_J 64 (14 * c + 6)] with s hl hJ₁ hIndexJ
  have pos : 0 < s.lam := by linarith
  have one : 1 ≤ s.lam ^ (4 * c + 2) := one_le_pow₀ (by linarith)
  have low := Nat.le_ceil (s.lam ^ (4 * c + 2))
  have up : (⌈s.lam ^ (4 * c + 2)⌉₊ : ℝ) ≤ 2 * s.lam ^ (4 * c + 2) := by
    linarith [Nat.ceil_lt_add_one (zero_le_one.trans one)]
  refine ⟨hl, by linarith, ⌈s.lam ^ (4 * c + 2)⌉₊, Nat.ceil_pos.2 (by positivity), ?_, ?_⟩
  · refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right low (sq_nonneg _))
    rw [Sc.invLambdaPow, inv_pow]
    field_simp
    ring
  · calc _ ≤ 16 * (64 * s.lam ^ (14 * c + 6))⁻¹ * (2 * s.lam ^ (4 * c + 2)) ^ 2 * (s.lam ^ c) ^ 4 := by gcongr
      _ = s.invLambdaPow (c + 1) ^ 2 := by rw [Sc.invLambdaPow, inv_pow]; field_simp; ring

theorem split (c : ℕ) : ∀ᶠ s : Sc in scaleFilter, ∀ {K : Type} [Field K] [Infinite K] (W : EquivariantModel K) [W.IsDense]
    (L : EvaluationTransfer W.M W.mass) {ι Γ Δ : Type} [Fintype ι] [Nonempty ι] [Fintype Γ] (ν : ι → K) (ϑ R m : ℝ)
    (E : SampleDomain → Γ) (Z : SampleDomain → Δ) (x indexedWittVariables z : ι → W.M.F) (x₀ : W.M.F) (c₀ : K) (χ pZero ξ : Filtration2 L.S),
    HasBoundedFibers ν s.J⁻¹ → s.invLambdaPow c ≤ ϑ → R ≤ s.lam ^ c → 0 ≤ m → Uniform2 E → Indep E Z →
    (∀ i, InFixedPolar (x i) ∧ Invariant2 E (x i) ∧ IsBoundedBy (indexedWittVariables i) R ∧ dist (indexedWittVariables i) (x i) ≤ s.invLambdaPow (c + 1)) → InFixedPolar x₀ → Invariant2 E x₀ →
    (∀ i, Invariant2 Z (z i) ∧ IsBoundedBy (z i) R ∧ norm2 (z i) ≤ m) →
    IsBoundedBy χ R → L.totalDegree2 χ ≠ ∞ → ϑ * (L.totalDegree2 χ).toReal ≤ 1 →
    (∀ i, dist (L.evalAt (ν i) χ) (x i) ≤ 3) → dist (L.evalAt c₀ χ) x₀ ≤ 3 →
    L.IsStrictMinimizer ν ϑ z pZero → IsBoundedBy pZero R → L.IsStrictMinimizer ν ϑ (fun i => indexedWittVariables i ⊞₂ z i) ξ → IsBoundedBy ξ (2 * R) →
    dist (L.evalAt c₀ ξ) (x₀ ⊞₂ L.evalAt c₀ pZero) ^ 2 ≤ 100 * (m + 1) := by
  filter_upwards [eventually_exists_split_sample_size c] with s ⟨hl, hIndexJ, N, hN, hκ, hε⟩ K _ _ W _ L ι Γ Δ _ _ _ ν ϑ R m E Z x indexedWittVariables z x₀ c₀ χ pZero ξ
    hν hComparisonStep hR _ hE hi hx n₀ f₀ hz hχ fin hLe1 controlled_approx_of_same_point dist_le_of_le h₀ r₀ h r
  have pos : 0 < s.lam := by linarith
  have hThetaNonneg : 0 ≤ ϑ := le_trans (by unfold Sc.invLambdaPow; positivity) hComparisonStep
  have hOneLeThetaMulPow : 1 ≤ ϑ * s.lam ^ c := by
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right hComparisonStep (by positivity))
    rw [Sc.invLambdaPow, ← mul_pow, inv_mul_cancel₀ pos.ne', one_pow]
  have hτ : s.lam ^ c * s.invLambdaPow (c + 1) ≤ 1 / 20 := by
    rw [Sc.invLambdaPow, pow_succ, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ pos.ne', one_pow, one_mul, one_div]
    gcongr
  exact IteratedContraction.perturbed_minimizer_eval_dist_sq_le hν (by positivity) (one_le_pow₀ (by linarith)) hOneLeThetaMulPow hR hτ hN hκ hε hE hi hx n₀ f₀ hz hχ fin hLe1
    controlled_approx_of_same_point dist_le_of_le h₀ r₀ (fixed_by_stabilizer_eval_minimizer L hThetaNonneg (fun i => (hz i).1) h₀) h r

end AuxiliaryTheory.PrimeCoordinates
