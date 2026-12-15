/- Reading edition
Equips filtrations with a metric from integrated shift overlaps, proving the metric
axioms, a coupling formula for squared distance, density of finite-step filtrations,
completeness, and almost-everywhere convergent subsequences.
-/

module

public import P.Auxiliary.F.FiltrationJointMeasureGram
import P.Auxiliary.D.DiscretizedFiltrationApproximation
import P.Auxiliary.F.FiltrationSpaceCompleteness

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
universe u

namespace Filtration2
variable {L : Type*} [CompleteValuedLattice L]
theorem filtrationDist_self (x : Filtration2 L) : filtrationDist x x = 0 := FiltrationDistance.filtrationDist_self x
theorem filtrationDist_comm (x y : Filtration2 L) : filtrationDist x y = filtrationDist y x := by
  simp only [filtrationDist, add_comm]
theorem filtrationDist_triangle (x y z : Filtration2 L) : filtrationDist x z ≤ filtrationDist x y + filtrationDist y z :=
  FiltrationDistance.filtrationDist_triangle x y z
theorem eq_of_filtrationDist_eq_zero {x y : Filtration2 L} (h : filtrationDist x y = 0) : x = y := FiltrationDistance.eq_of_filtrationDist_eq_zero h
instance : MetricSpace (Filtration2 L) where
  dist := filtrationDist
  dist_self := filtrationDist_self
  dist_comm := filtrationDist_comm
  dist_triangle := filtrationDist_triangle
  eq_of_dist_eq_zero := eq_of_filtrationDist_eq_zero
theorem dist_eq_sqrt_shiftOverlap (x y : Filtration2 L) :
    dist x y = √(2 * ∫ r in Set.Ioi (0:ℝ), (shiftOverlap x y r + shiftOverlap y x r)) := rfl
theorem dist_sq_eq_integral_shiftOverlap (x y : Filtration2 L) : dist x y ^ 2 = ∫ p, (p.1 - p.2) ^ 2 ∂jointMeasure x y := filtrationDist_sq_eq_integral x y
theorem integrable_step_dist_and_bound (x y : Filtration2 L) : Integrable (fun a => ValuedLattice.dist2 (x.step a) (y.step a)) ∧
    ∫ a, ValuedLattice.dist2 (x.step a) (y.step a) ≤ √(mass2 L) * dist x y :=
  ⟨FiltrationDistance.integrable_step_dist x y, FiltrationDistance.integrable_step_dist_and_bound x y⟩
theorem exists_finite_step_approx (x : Filtration2 L) {ε : ℝ} (hε : 0 < ε) : ∃ y : Filtration2 L,
    (Set.range y.step).Finite ∧
    (∀ a, y.step a = ⊤ ∨ y.step a = ⊥ ∨ ∃ b, y.step a = x.step b) ∧ dist x y < ε :=
  FiltrationDistance.exists_finite_step_approx x hε
theorem dense_finite_step_range : Dense {x : Filtration2 L | (Set.range x.step).Finite} := by
  refine Metric.dense_iff.2 fun x ε hε => ?_
  obtain ⟨y, hy, -, hxy⟩ := exists_finite_step_approx x hε
  exact ⟨y, Metric.mem_ball'.2 hxy, hy⟩
theorem importedComplete : CompleteSpace (Filtration2 L) :=
  Metric.complete_of_convergent_controlled_sequences (fun N => (1 / 2 : ℝ) ^ N)
    (fun _ => by positivity) fun u hu => by
      obtain ⟨y, hy⟩ := FiltrationDistance.exists_limit_of_geometric_tail_bound u hu
      exact ⟨y, tendsto_iff_dist_tendsto_zero.2 hy⟩
theorem exists_subseq_step_dist_tendsto_zero {x : ℕ → Filtration2 L} {y : Filtration2 L} (h : Tendsto x atTop (𝓝 y)) :
    ∃ k : ℕ → ℕ, StrictMono k ∧
    ∀ᵐ a, Tendsto (fun n => ValuedLattice.dist2 ((x (k n)).step a) (y.step a)) atTop (𝓝 0) :=
  FiltrationDistance.exists_subseq_step_dist_tendsto_zero (tendsto_iff_dist_tendsto_zero.1 h)
end Filtration2

end AuxiliaryTheory
