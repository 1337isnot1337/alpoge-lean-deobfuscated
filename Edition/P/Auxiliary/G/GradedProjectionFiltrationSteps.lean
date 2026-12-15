/- Reading edition
Relates orthogonal projection images of submodules to scaled grading filtrations, proving
vanishing above degree thresholds, infimum step bounds under resolution of the identity,
and lower bounds for shifted filtration sums.
-/

module

public import P.Auxiliary.C.CellSplittingClosureOperators
public import P.Auxiliary.E.EndomorphismImagesAndDimensionBounds
import P.Auxiliary.F.FiltrationBoxSumAndFirstMoments

@[expose] public section

open Polynomial
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
open MetricCone
namespace LocalModels
namespace BoundIndependence
open SubmoduleModel SubmoduleModel.Sub
variable {K : Type} [Field K] {M : FiniteRankModel.{0} K}

section Cells
variable {c : CellDecomposition M} {π : ℤ → M.toSubmoduleModel.endomorphismAlgebra}

theorem proj_top_le_smul_step (commutant_bound_of_pow_sub : ∀ m, Sub.mapEnd (π m) ⊤ = c.z.step m ⊓ c.z'.step (-m)) (n : ℕ) (m : ℤ) :
    Sub.mapEnd (π m) ⊤ ≤ ((n : ℝ≥0) • c.z).step (n * m) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [Filtration2.zero_step]
  · rw [commutant_bound_of_pow_sub, Filtration2.smul_step_of_ne_zero (Nat.cast_ne_zero.2 hn), NNReal.coe_natCast, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.2 hn)]
    exact inf_le_left

theorem proj_smul_step_eq_bot (trace_zero_on_real_span : ∀ m m', m ≠ m' → π m * π m' = 0)
    (steps : ∀ m : ℤ, c.z.step m = ⨆ i ≥ m, Sub.mapEnd (π i) ⊤) (n : ℕ) {m : ℤ} {b : ℝ} (hb : n * m < b) :
    (((n : ℝ≥0) • c.z).step b).mapEnd (π m) = ⊥ := by
  rcases eq_or_ne n 0 with rfl | hn
  · rw [Nat.cast_zero, MetricCone.zero_smul', Filtration2.zero_eq_mk2, Filtration2.step_const_of_lt (by simpa using hb), Sub.endoMap_bot]
  · have lt : m < ⌈b / n⌉ := Int.lt_ceil.2 ((lt_div_iff₀' (Nat.cast_pos.2 hn.bot_lt)).2 hb)
    rw [Filtration2.smul_step_of_ne_zero (Nat.cast_ne_zero.2 hn), NNReal.coe_natCast, c.int.1, steps, FiniteRankModel.endoMap_iSup]
    refine iSup_eq_bot.2 fun i => ?_
    rw [FiniteRankModel.endoMap_iSup]
    exact iSup_eq_bot.2 fun hi => by rw [← mapEnd_mul, trace_zero_on_real_span m i (lt.trans_le hi).ne, mapEnd_zero]

theorem inf_smul_step_le_step_add (trace_zero_on_real_span : ∀ m m', m ≠ m' → π m * π m' = 0)
    (total : ∑ m ∈ Finset.Icc (-(c.R : ℤ)) c.R, π m = 1)
    (steps : ∀ m : ℤ, c.z.step m = ⨆ i ≥ m, Sub.mapEnd (π i) ⊤) {x y : M.F} {n : ℕ}
    (h : ∀ (m : ℤ) a, (x.step a).mapEnd (π m) ≤ y.step (a + n * m)) (a b : ℝ) :
    x.step a ⊓ ((n : ℝ≥0) • c.z).step b ≤ y.step (a + b) := by
  rw [← mapEnd_one (x.step a ⊓ _), ← total]
  refine endoMap_sum_le fun m _ => ?_
  rcases le_or_gt b (n * m) with hb | hb
  · exact (map_end_mono _ inf_le_left).trans ((h m a).trans (y.anti (add_le_add_right hb a)))
  · exact (map_end_mono _ inf_le_right).trans ((proj_smul_step_eq_bot trace_zero_on_real_span steps n hb).trans_le bot_le)

theorem proj_translate_step_le_add_smul (commutant_bound_of_pow_sub : ∀ m, Sub.mapEnd (π m) ⊤ = c.z.step m ⊓ c.z'.step (-m)) {x : M.F}
    (keep : ∀ a m, (x.step a).mapEnd (π m) ≤ x.step a) (n : ℕ) (m : ℤ) (a : ℝ) :
    ((x.translate2 (n * m : ℤ)).step a).mapEnd (π m) ≤ (x ⊞₂ (n : ℝ≥0) • c.z).step a := by
  have box := Filtration2.inf_step_le_box_step_add x ((n : ℝ≥0) • c.z) (a - n * m) (n * m)
  rw [sub_add_cancel] at box
  rw [Filtration2.step_translate, Int.cast_mul, Int.cast_natCast]
  exact (le_inf (keep _ m) ((map_end_mono _ le_top).trans (proj_top_le_smul_step commutant_bound_of_pow_sub n m))).trans box
end Cells

end BoundIndependence
end LocalModels
end AuxiliaryTheory
