/- Reading edition
Proves scalar cancellation and continuity of cone operations, convergence of prime power
floor approximations, and preservation of integer steps under dimension-preserving maps.
-/

module

public import P.PrimeCoordinates.I.IntegerStepSupportFiberApproximation

@[expose] public section

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates.SupportFiberApproximation
open MetricCone LocalModels

section Cone
variable {X : Type*} [MetricSpace X] [MetricCone X] {α : Type*} {l : Filter α}

theorem smul_cancel_of_ne_zero {c : ℝ≥0} (hc : c ≠ 0) {x y : X} (h : c • x = c • y) : x = y := by
  rw [← inv_smul_smul₀ hc x, h, inv_smul_smul₀ hc]

theorem tendsto_cone_smul {c : α → ℝ≥0} {c' : ℝ≥0} {x : α → X} {x' : X} (hc : Tendsto c l (𝓝 c'))
    (hx : Tendsto x l (𝓝 x')) : Tendsto (fun i => c i • x i) l (𝓝 (c' • x')) :=
  (MetricCone.continuous_smul2.tendsto (c', x')).comp (hc.prodMk_nhds hx)

theorem tendsto_translated_box_error_zero [CompleteCATZeroSpace X] {x y : α → X} {x' y' : X} (hx : Tendsto x l (𝓝 x')) (hy : Tendsto y l (𝓝 y')) :
    Tendsto (fun i => x i ⊞₂ y i) l (𝓝 (x' ⊞₂ y')) :=
  (continuous_box.tendsto (x', y')).comp (f := fun i => (x i, y i)) (hx.prodMk_nhds hy)
end Cone

theorem tendsto_floor_mul_pow_div_pow (p : ℕ) [Fact p.Prime] (a : ℝ≥0) :
    Tendsto (fun f : ℕ => (⌊(a : ℝ) * p ^ f⌋₊ / p ^ f : ℝ≥0)) atTop (𝓝 a) := by
  rw [← NNReal.tendsto_coe]
  push_cast
  exact (tendsto_nat_floor_mul_div_atTop a.coe_nonneg).comp (tendsto_prime_pow_atTop p)

variable {K : Type} [Field K] {M : FiniteRankModel.{0} K}

theorem isIntegerStep_pushforward {M' : FiniteRankModel.{0} K} (d : FiniteRankModel.DimensionPreservingMap M M') {z : M.F} {R : ℕ} (h : IsIntegerStep z R) :
    IsIntegerStep (d.toFiltration3 z) R :=
  ⟨fun a => congrArg (d.inducedMap Unit) (h.1 a), (congrArg (d.inducedMap Unit) h.2.1).trans (d.split_top Unit),
    (congrArg (d.inducedMap Unit) h.2.2).trans (Filtration2.map_bot_of_val_eq _ (d.rank_split_eq Unit))⟩

end AuxiliaryTheory.PrimeCoordinates.SupportFiberApproximation
