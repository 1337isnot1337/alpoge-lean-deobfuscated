/- Reading edition
Proves orthogonality and norm growth for iterated box sums of mutually orthogonal steps,
shifting identities by a fixed opposite element, and convergence of running means of
shifted scaled sequences toward the shift.
-/

module

public import P.PrimeCoordinates.S.SwapSymmetricSequencesAndTheirCenters
import P.Auxiliary.O.OrthogonalBoxCommutation

@[expose] public section

open Filter Topology
open scoped NNReal
namespace AuxiliaryTheory.PrimeCoordinates.FrameGeometry
open MetricCone CompleteCATZeroSpace
variable {X : Type*} [MetricSpace X] [MetricCone X] [CompleteCATZeroSpace X] {n n' : X} {x : ℕ → X}

theorem orthogonal_partialBoxSum (o : n ⊞₂ n' = 0) {k : ℕ} (h : ∀ i < k, Orthogonal2 n n' (x i)) :
    Orthogonal2 n n' (partialBoxSum x k) := by
  induction k with
  | zero => exact compatible_zero n n'
  | succ k ih => exact Orthogonal2.box o (ih fun i hi => h i (by omega)) (h k (by omega))

theorem gram_partialBoxSum_eq_zero (o : n ⊞₂ n' = 0) {k : ℕ} (h : ∀ i < k, Orthogonal2 n n' (x i))
    (h0 : ∀ i < k, pairing2 n (x i) = 0) : pairing2 n (partialBoxSum x k) = 0 := by
  induction k with
  | zero => simp [partialBoxSum]
  | succ k ih =>
    rw [partialBoxSum, Orthogonal2.inner_box_of_compatible o (orthogonal_partialBoxSum o fun i hi => h i (by omega)) (h k (by omega)),
      ih (fun i hi => h i (by omega)) (fun i hi => h0 i (by omega)), h0 k (by omega), add_zero]

theorem norm_partialBoxSum_sq {x' : ℕ → X} {r : ℝ} (o : ∀ i, x i ⊞₂ x' i = 0) (hr : ∀ i, norm2 (x i) = r)
    (h : ∀ i k, i < k → Orthogonal2 (x k) (x' k) (x i) ∧ pairing2 (x k) (x i) = 0) (k : ℕ) :
    norm2 (partialBoxSum x k) ^ 2 = r ^ 2 * k := by
  induction k with
  | zero => simp [partialBoxSum]
  | succ k ih =>
    rw [partialBoxSum, normOf_box_sq, ih, hr, inner_comm, gram_partialBoxSum_eq_zero (o k) (fun i hi => (h i k hi).1)
      fun i hi => (h i k hi).2]
    push_cast; ring

theorem partialBoxSum_box_const (o : n ⊞₂ n' = 0) (h : ∀ i, Orthogonal2 n n' (x i)) (k : ℕ) :
    partialBoxSum (fun i => x i ⊞₂ n) k = partialBoxSum x k ⊞₂ (k : ℝ≥0) • n := by
  induction k with
  | zero => simp [partialBoxSum]
  | succ k ih =>
    have hb : Orthogonal2 n n' (partialBoxSum x k) := orthogonal_partialBoxSum o fun i _ => h i
    rw [partialBoxSum, partialBoxSum, ih, Orthogonal2.box_box_comm2 (smul_box_eq_zero o k) o (hb.smul_left2 k) ((h k).smul_left2 k) hb
      (h k) ((compatible_self_of_box_eq_zero o).smul k), Nat.cast_succ, ← smul_box_smul_same, one_smul]

theorem geodesicMean_smul (c : ℝ≥0) (x : ℕ → X) (k : ℕ) :
    runningMean (fun i => c • x i) k = c • runningMean x k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [runningMean, ih, MetricCone.smul_geodesic c _ _ (t := 1 / ((k : ℝ) + 2)) ⟨by positivity,
      div_le_one_of_le₀ (by linarith [k.cast_nonneg (α := ℝ)]) (by positivity)⟩]

theorem tendsto_geodesicMean_smul_box_const (o : n ⊞₂ n' = 0) (h : ∀ i, Orthogonal2 n n' (x i)) {C : ℝ}
    (hC : ∀ k, norm2 (partialBoxSum x k) ^ 2 = C * k) (c : ℝ≥0) :
    Tendsto (runningMean fun i => c • (x i ⊞₂ n)) atTop (𝓝 (c • n)) := by
  have key (k : ℕ) : dist (runningMean (fun i => x i ⊞₂ n) k) n = √(C / ((k : ℝ) + 1)) := by
    rw [inductiveMean_eq_inv_smul_sum, ← partial_box_sum_eq_box_sum, partialBoxSum_box_const o h, smul_box, smul_smul, Nat.cast_succ,
      inv_mul_cancel₀ (by positivity), one_smul]
    nth_rw 2 [← zero_box n]
    rw [Orthogonal2.dist_box_eq_of_compatible o ((orthogonal_partialBoxSum o fun i _ => h i).smul _) (compatible_zero n n'), ← norm2, normOf_smul,
      ← Real.sqrt_sq (mul_nonneg (NNReal.coe_nonneg _) (normOf_nonneg _)), mul_pow, hC]
    congr 1; push_cast; field_simp
  have hm : Tendsto (runningMean fun i => x i ⊞₂ n) atTop (𝓝 n) := by
    rw [tendsto_iff_dist_tendsto_zero]
    simp only [key]
    have h1 : Tendsto (fun k : ℕ => C / ((k : ℝ) + 1)) atTop (𝓝 0) := by
      simpa using (tendsto_add_atTop_iff_nat 1).2 (tendsto_const_div_atTop_nhds_zero_nat C)
    simpa [Function.comp_def] using (Real.continuous_sqrt.tendsto 0).comp h1
  exact (((MetricCone.continuous_smul2.comp (continuous_const.prodMk continuous_id)).tendsto n).comp
    hm).congr fun k => (geodesicMean_smul c _ k).symm

end AuxiliaryTheory.PrimeCoordinates.FrameGeometry
