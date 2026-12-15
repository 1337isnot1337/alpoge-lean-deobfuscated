/- Reading edition
Gives cancellation for nonzero scalar actions, continuity of scalar and box operations
along limits, convergence of floor-truncated p-adic approximations ⌊a·pᶠ⌋/pᶠ → a, and
preservation of integer steps under dimension maps.
-/

module
public import P.PrimeCoordinates.S.SupportFiberApproximationByShiftedSteps

@[expose] public section

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates.LimitEstimates
open MetricCone LocalModels

section Cone
variable {X : Type*} [MetricSpace X] [MetricCone X] {α : Type*} {l : Filter α}

theorem smul_cancel_of_ne_zero {c : ℝ≥0} (hc : c ≠ 0) {x y : X} (h : c • x = c • y) : x = y := by
  simpa [smul_smul, inv_mul_cancel₀ hc] using congrArg (c⁻¹ • ·) h

theorem tendsto_cone_smul {c : α → ℝ≥0} {c' : ℝ≥0} {x : α → X} {x' : X} (hc : Tendsto c l (𝓝 c'))
    (hx : Tendsto x l (𝓝 x')) : Tendsto (fun i => c i • x i) l (𝓝 (c' • x')) := by
  rw [tendsto_iff_dist_tendsto_zero] at hx ⊢
  have hc' := NNReal.tendsto_coe.2 hc
  refine squeeze_zero (fun _ => dist_nonneg) (fun i => (dist_triangle _ (c i • x') _).trans_eq
    (by rw [dist_smul_smul2, dist_scale])) ?_
  simpa using (hc'.mul hx).add ((hc'.sub_const (c' : ℝ)).abs.mul_const (dist x' 0))

theorem tendsto_translated_box_error_zero [CompleteCATZeroSpace X] {x y : α → X} {x' y' : X} (hx : Tendsto x l (𝓝 x')) (hy : Tendsto y l (𝓝 y')) :
    Tendsto (fun i => x i ⊞₂ y i) l (𝓝 (x' ⊞₂ y')) := by
  have h : (1 / 2 : ℝ) ∈ Set.Icc 0 1 := ⟨by norm_num, by norm_num⟩
  exact tendsto_cone_smul tendsto_const_nhds
    (CompleteCATZeroSpace.tendsto_geodesic hx hy tendsto_const_nhds (fun _ => h) h)
end Cone

theorem tendsto_floor_mul_pow_div_pow (p : ℕ) [Fact p.Prime] (a : ℝ≥0) :
    Tendsto (fun f : ℕ => (⌊(a : ℝ) * p ^ f⌋₊ / p ^ f : ℝ≥0)) atTop (𝓝 a) := by
  rw [← NNReal.tendsto_coe]
  push_cast
  exact (tendsto_nat_floor_mul_div_atTop a.2).comp (tendsto_prime_pow_atTop p)

variable {K : Type} [Field K] {M : FiniteRankModel.{0} K}

theorem is_integer_step_to_filtration {M' : FiniteRankModel.{0} K} (d : FiniteRankModel.DimensionPreservingMap M M') {z : M.F} {R : ℕ} (h : IsIntegerStep z R) :
    IsIntegerStep (d.toFiltration3 z) R := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨fun a => ?_, ?_, ?_⟩ <;> simp only [FiniteRankModel.DimensionPreservingMap.toFiltration_step]
  · exact congrArg _ (h1 a)
  · rw [h2, d.graph_subgroup_top_eq]
  · rw [h3, d.split_bot]

end AuxiliaryTheory.PrimeCoordinates.LimitEstimates
