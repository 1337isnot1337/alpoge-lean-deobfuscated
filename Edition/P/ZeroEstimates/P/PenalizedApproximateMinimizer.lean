/- Reading edition
Finds a point in a pseudometric space subset with controlled function value and
displacement satisfying a global approximate minimality inequality with a distance
penalty.
-/

module
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Mathlib.Order.ConditionallyCompleteLattice.Basic
public import Mathlib.Data.Real.Archimedean

@[expose] public section

noncomputable section
namespace ZeroEstimates.Field.TruncationLemmas

theorem exists_penalized_approx_minimizer {X : Type*} [PseudoMetricSpace X] (C : Set X) (f : X → ℝ)
    (hf : ∀ u ∈ C, 0 ≤ f u) {S₀ : X} (hSZeroMem2 : S₀ ∈ C) {B s : ℝ} (hB : f S₀ ≤ B) (hs : 0 < s) :
    ∃ basePoint6 ∈ C, f basePoint6 ≤ B + 1 ∧ s * dist basePoint6 S₀ ≤ B + 1 ∧ ∀ u ∈ C, f basePoint6 - 1 - s * dist u basePoint6 ≤ f u := by
  have hImageNonempty : ((fun u => f u + s * dist u S₀) '' C).Nonempty := ⟨_, S₀, hSZeroMem2, rfl⟩
  have hbdd : BddBelow ((fun u => f u + s * dist u S₀) '' C) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨u, hu, rfl⟩
    exact add_nonneg (hf u hu) (mul_nonneg hs.le dist_nonneg)
  obtain ⟨_, ⟨basePoint6, hPointMem, rfl⟩, hlt⟩ := exists_lt_of_csInf_lt hImageNonempty (lt_add_one _)
  beta_reduce at hlt
  have hinf : ∀ u ∈ C, sInf ((fun u => f u + s * dist u S₀) '' C) ≤ f u + s * dist u S₀ :=
    fun u hu => csInf_le hbdd ⟨u, hu, rfl⟩
  have h0 := hinf S₀ hSZeroMem2
  rw [dist_self, mul_zero, add_zero] at h0
  have hd : 0 ≤ s * dist basePoint6 S₀ := mul_nonneg hs.le dist_nonneg
  have hPointBound := hf basePoint6 hPointMem
  refine ⟨basePoint6, hPointMem, by linarith, by linarith, fun u hu => ?_⟩
  have hu' := hinf u hu
  have hDistTriangle : dist u S₀ ≤ dist u basePoint6 + dist basePoint6 S₀ := dist_triangle u basePoint6 S₀
  have := mul_le_mul_of_nonneg_left hDistTriangle hs.le
  linarith

end ZeroEstimates.Field.TruncationLemmas
