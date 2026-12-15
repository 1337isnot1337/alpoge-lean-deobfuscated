/- Reading edition
Relates orthogonal projection families to filtration steps, bounding projected subspaces
by steps of scaled filtrations, showing vanishing beyond thresholds, and comparing
intersections with steps of sums and translates.
-/

module
public import P.Auxiliary.C.CellDecompositionClosure
public import P.Auxiliary.E.EndomorphismImagesOfSubobjects
import P.Auxiliary.F.FiltrationAdditionAndFirstMoments

@[expose] public section

open Polynomial
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
open MetricCone
namespace LocalModels
namespace BoundedSubmoduleSystem
open SubmoduleModel SubmoduleModel.Sub
variable {K : Type} [Field K] {M : FiniteRankModel.{0} K}

section Cells
variable {c : CellDecomposition M} {π : ℤ → M.toSubmoduleModel.endomorphismAlgebra}

theorem proj_top_le_smul_step (commutant_bound_of_pow_sub : ∀ m, Sub.mapEnd (π m) ⊤ = c.z.step m ⊓ c.z'.step (-m)) (n : ℕ) (m : ℤ) :
    Sub.mapEnd (π m) ⊤ ≤ ((n : ℝ≥0) • c.z).step (n * m) := by
  rw [commutant_bound_of_pow_sub]; refine inf_le_left.trans ?_
  rcases eq_or_ne n 0 with rfl | hn
  · simp [Filtration2.zero_step]
  · rw [Filtration2.smul_step_of_ne_zero (by exact_mod_cast hn), NNReal.coe_natCast, mul_div_cancel_left₀ _ (by exact_mod_cast hn)]

theorem proj_smul_step_eq_bot (trace_zero_on_real_span : ∀ m m', m ≠ m' → π m * π m' = 0)
    (steps : ∀ m : ℤ, c.z.step m = ⨆ i ≥ m, Sub.mapEnd (π i) ⊤) (n : ℕ) {m : ℤ} {b : ℝ} (hb : n * m < b) :
    (((n : ℝ≥0) • c.z).step b).mapEnd (π m) = ⊥ := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp only [Nat.cast_zero, zero_mul] at hb
    simp [Filtration2.zero_step, not_le.2 hb, SubmoduleModel.Sub.endoMap_bot]
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 (Nat.pos_of_ne_zero hn)
  have hle : ((n : ℝ≥0) • c.z).step b ≤ c.z.step (m + 1 : ℤ) := by
    rw [Filtration2.smul_step_of_ne_zero (by exact_mod_cast hn), NNReal.coe_natCast, c.int.1]
    exact c.z.anti (Int.cast_le.2 (Int.lt_ceil.2 ((lt_div_iff₀ hn').2 (by linarith))))
  refine le_bot_iff.1 ((Sub.gc_mapEnd_comapEnd _).le_iff_le.2 (hle.trans ?_))
  rw [steps]; refine iSup₂_le fun i hi => (Sub.gc_mapEnd_comapEnd _).le_iff_le.1 ?_
  rw [← Sub.mapEnd_mul, trace_zero_on_real_span m i (by omega), Sub.mapEnd_zero]

theorem inf_smul_step_le_step_add (trace_zero_on_real_span : ∀ m m', m ≠ m' → π m * π m' = 0)
    (total : ∑ m ∈ Finset.Icc (-(c.R : ℤ)) c.R, π m = 1)
    (steps : ∀ m : ℤ, c.z.step m = ⨆ i ≥ m, Sub.mapEnd (π i) ⊤) {x y : M.F} {n : ℕ}
    (h : ∀ (m : ℤ) a, (x.step a).mapEnd (π m) ≤ y.step (a + n * m)) (a b : ℝ) :
    x.step a ⊓ ((n : ℝ≥0) • c.z).step b ≤ y.step (a + b) := by
  refine (Sub.mapEnd_one _).symm.le.trans (total ▸ endoMap_sum_le fun m _ => ?_)
  by_cases hm : (n : ℝ) * m < b
  · exact ((Sub.gc_mapEnd_comapEnd _).monotone_l inf_le_right).trans
      ((proj_smul_step_eq_bot trace_zero_on_real_span steps n hm).le.trans bot_le)
  · exact ((Sub.gc_mapEnd_comapEnd _).monotone_l inf_le_left).trans ((h m a).trans (y.anti (by linarith)))

theorem proj_translate_step_le_add_smul (commutant_bound_of_pow_sub : ∀ m, Sub.mapEnd (π m) ⊤ = c.z.step m ⊓ c.z'.step (-m)) {x : M.F}
    (keep : ∀ a m, (x.step a).mapEnd (π m) ≤ x.step a) (n : ℕ) (m : ℤ) (a : ℝ) :
    ((x.translate2 (n * m : ℤ)).step a).mapEnd (π m) ≤ (x ⊞₂ (n : ℝ≥0) • c.z).step a := by
  rw [Filtration2.step_translate]
  refine (le_inf (keep _ m) (((Sub.gc_mapEnd_comapEnd _).monotone_l le_top).trans (proj_top_le_smul_step commutant_bound_of_pow_sub n m))).trans ?_
  convert Filtration2.inf_step_le_box_step_add x _ (a - ((n * m : ℤ) : ℝ)) (n * m) using 2; push_cast; ring
end Cells
end BoundedSubmoduleSystem
end LocalModels
end AuxiliaryTheory
