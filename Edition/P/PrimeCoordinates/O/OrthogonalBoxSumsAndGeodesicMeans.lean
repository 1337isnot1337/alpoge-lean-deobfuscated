/- Reading edition
Shows that orthogonal partial box sums have linearly growing squared norm and proves
convergence of scaled geodesic means after translation by a common orthogonal term.
-/

module

public import P.PrimeCoordinates.S.SwapSymmetricMeansAndAsymptoticMaps
import P.Auxiliary.O.OrthogonalBoxCancellation

@[expose] public section

open Filter Topology
open scoped NNReal
namespace AuxiliaryTheory.PrimeCoordinates.FrameGeometry
open MetricCone CompleteCATZeroSpace
variable {X : Type*} [MetricSpace X] [MetricCone X] [CompleteCATZeroSpace X] {n n' : X} {x : ℕ → X}

theorem orthogonal_partialBoxSum (o : n ⊞₂ n' = 0) {k : ℕ} (h : ∀ i < k, Orthogonal2 n n' (x i)) : Orthogonal2 n n' (partialBoxSum x k) := by
  induction k with
  | zero => exact compatible_zero n n'
  | succ k ih => exact Orthogonal2.box o (ih fun i hi => h i (by omega)) (h k (by omega))

theorem gram_partialBoxSum_eq_zero (o : n ⊞₂ n' = 0) {k : ℕ} (h : ∀ i < k, Orthogonal2 n n' (x i)) (h0 : ∀ i < k, pairing2 n (x i) = 0) :
    pairing2 n (partialBoxSum x k) = 0 := by
  induction k with
  | zero => exact inner_zero_right2 n
  | succ k ih =>
    rw [partialBoxSum, Orthogonal2.inner_box_of_compatible o (orthogonal_partialBoxSum o fun i hi => h i (by omega)) (h k (by omega)),
      ih (fun i hi => h i (by omega)) fun i hi => h0 i (by omega), h0 k (by omega), add_zero]

theorem norm_partialBoxSum_sq {x' : ℕ → X} {r : ℝ} (o : ∀ i, x i ⊞₂ x' i = 0) (hr : ∀ i, norm2 (x i) = r)
    (h : ∀ i k, i < k → Orthogonal2 (x k) (x' k) (x i) ∧ pairing2 (x k) (x i) = 0) (k : ℕ) : norm2 (partialBoxSum x k) ^ 2 = r ^ 2 * k := by
  induction k with
  | zero => simp [partialBoxSum]
  | succ k ih =>
    rw [partialBoxSum, normOf_box_sq, ih, hr, inner_comm,
      gram_partialBoxSum_eq_zero (o k) (fun i hi => (h i k hi).1) fun i hi => (h i k hi).2]
    push_cast
    ring

theorem partialBoxSum_box_const (o : n ⊞₂ n' = 0) (h : ∀ i, Orthogonal2 n n' (x i)) (k : ℕ) :
    partialBoxSum (fun i => x i ⊞₂ n) k = partialBoxSum x k ⊞₂ (k : ℝ≥0) • n := by
  induction k with
  | zero => simp [partialBoxSum]
  | succ k ih =>
    have admissibleMultiplicityFamilies := orthogonal_partialBoxSum o fun i (_ : i < k) => h i
    rw [partialBoxSum, partialBoxSum, ih, Orthogonal2.box_box_comm2 (smul_box_eq_zero o k) o (admissibleMultiplicityFamilies.smul_left2 k) ((h k).smul_left2 k) admissibleMultiplicityFamilies (h k)
      ((compatible_self_of_box_eq_zero o).smul k), Nat.cast_succ, ← smul_box_smul_same, one_smul]

theorem geodesicMean_smul (c : ℝ≥0) (x : ℕ → X) (k : ℕ) : runningMean (fun i => c • x i) k = c • runningMean x k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [runningMean, runningMean, ih, MetricCone.smul_geodesic _ _ _ ⟨by positivity, by
      rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) k]⟩]

theorem tendsto_geodesicMean_smul_box_const (o : n ⊞₂ n' = 0) (h : ∀ i, Orthogonal2 n n' (x i)) {C : ℝ}
    (hC : ∀ k, norm2 (partialBoxSum x k) ^ 2 = C * k) (c : ℝ≥0) :
    Tendsto (runningMean fun i => c • (x i ⊞₂ n)) atTop (𝓝 (c • n)) := by
  have mean : ∀ k, runningMean (fun i => x i ⊞₂ n) k = n ⊞₂ runningMean x k := fun k => by
    rw [inductiveMean_eq_inv_smul_sum, inductiveMean_eq_inv_smul_sum, ← partial_box_sum_eq_box_sum, ← partial_box_sum_eq_box_sum, partialBoxSum_box_const o h, smul_box, box_comm, smul_smul,
      Nat.cast_succ, inv_mul_cancel₀ (by positivity), one_smul]
  have secondaryExponentRate : ∀ k, norm2 (runningMean x k) = √(C * (1 / (k + 1))) := fun k => by
    have := hC (k + 1)
    rw [partial_box_sum_succ_eq_smul_mean, normOf_smul] at this
    push_cast at this
    refine ((Real.sqrt_eq_iff_eq_sq ?_ (normOf_nonneg _)).2 ?_).symm
    · have : 0 ≤ C := by simpa using (sq_nonneg _).trans_eq (hC 1)
      positivity
    · field_simp
      nlinarith [Nat.cast_nonneg (α := ℝ) k]
  have lim : Tendsto (runningMean fun i => x i ⊞₂ n) atTop (𝓝 n) := by
    rw [tendsto_iff_dist_tendsto_zero]
    simp only [mean, dist_comm _ n, dist_self_box, secondaryExponentRate]
    simpa using (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul C).sqrt
  simp only [funext (geodesicMean_smul c _)]
  exact (MetricCone.continuous_smul2.tendsto (c, n)).comp (tendsto_const_nhds.prodMk_nhds lim)

end AuxiliaryTheory.PrimeCoordinates.FrameGeometry
