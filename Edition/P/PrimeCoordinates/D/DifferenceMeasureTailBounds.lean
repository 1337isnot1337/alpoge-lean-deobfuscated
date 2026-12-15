/- Reading edition
Defines difference measures whose second moment equals squared distance and proves tail
truncation estimates. Develops asymptotic distance along a direction, bounding it by
shifted distances and identifying it with ordinary distance under additivity.
-/

module

public import P.PrimeCoordinates.A.AsymptoticDistanceUnderShifts

import P.Auxiliary.D.DiscretizedFiltrationApproximation

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace AuxiliaryTheory.PrimeCoordinates.LimitRepresentation
open MetricCone CompleteCATZeroSpace

variable {K : Type} [Field K] {M : FiniteRankModel.{0} K}

private theorem sq_pos_part_le (t A : ℝ) : max (|t| - A) 0 ^ 2 ≤ 2 * t ^ 2 + 2 * A ^ 2 := by
  rcases le_total (|t| - A) 0 with h | h <;> simp only [max_eq_right, max_eq_left, h] <;>
    nlinarith [sq_nonneg t, sq_nonneg A, sq_abs t, sq_nonneg (|t| + A)]

private theorem sq_le_two_tail_sq_add (t A : ℝ) : t ^ 2 ≤ 2 * max (|t| - A) 0 ^ 2 + 2 * A ^ 2 := by
  have h1 : |t| ≤ max (|t| - A) 0 + |A| := by linarith [le_max_left (|t| - A) 0, le_abs_self A]
  nlinarith [sq_abs t, sq_abs A, sq_nonneg (max (|t| - A) 0 - |A|),
    pow_le_pow_left₀ (abs_nonneg t) h1 2]

private theorem dist_sq_eq_norm_sq_sub_two_gram (a b : M.F) : dist a b ^ 2 = norm2 a ^ 2 + norm2 b ^ 2 - 2 * pairing2 a b := by
  unfold pairing2; ring

instance (x y : M.F) : IsFiniteMeasure (differenceMeasure x y) := by unfold differenceMeasure; infer_instance

theorem memLp_id_differenceMeasure (x y : M.F) : MemLp (fun t : ℝ => t) 2 (differenceMeasure x y) :=
  (memLp_map_measure_iff aestronglyMeasurable_id (by fun_prop)).2
    ((Filtration2.memLp_fst_jointMeasure x y).sub (Filtration2.memLp_snd_jointMeasure x y))

theorem integral_sq_differenceMeasure (x y : M.F) : ∫ t, t ^ 2 ∂differenceMeasure x y = dist x y ^ 2 := by
  rw [differenceMeasure, integral_map (by fun_prop) (by fun_prop), Filtration2.dist_sq_eq_integral_shiftOverlap]

theorem differenceMeasure_real_univ (x y : M.F) : (differenceMeasure x y).real Set.univ = M.mass2 := by
  rw [differenceMeasure, map_measureReal_apply (by fun_prop) .univ, Set.preimage_univ, Filtration2.jointMeasure_univ]; rfl

theorem integrable_sq_pos_part_abs_sub {μ : Measure ℝ} [IsFiniteMeasure μ] (h : MemLp (fun t : ℝ => t) 2 μ)
    (A : ℝ) : Integrable (fun t : ℝ => (max (|t| - A) 0) ^ 2) μ :=
  ((((memLp_two_iff_integrable_sq (by fun_prop)).1 h).const_mul 2).add
    (integrable_const (2 * A ^ 2))).mono' (by fun_prop) (.of_forall fun t => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact sq_pos_part_le t A)

theorem tendsto_dist_truncate2 {μ : Measure ℝ} [IsFiniteMeasure μ] (h : MemLp (fun t : ℝ => t) 2 μ) :
    Tendsto (fun A : ℝ => ∫ t, (max (|t| - A) 0) ^ 2 ∂μ) atTop (𝓝 0) := by
  simpa using tendsto_integral_filter_of_dominated_convergence (f := fun _ => (0 : ℝ))
    (fun t : ℝ => t ^ 2)
    (.of_forall fun A => by fun_prop)
    ((eventually_ge_atTop 0).mono fun A hA => .of_forall fun t => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs t]
      exact pow_le_pow_left₀ (le_max_right _ _) (max_le (by linarith) (abs_nonneg t)) 2)
    ((memLp_two_iff_integrable_sq (by fun_prop)).1 h)
    (.of_forall fun t => tendsto_const_nhds.congr' ((eventually_ge_atTop |t|).mono fun A hA => by
      simp [max_eq_right (by linarith : |t| - A ≤ 0)]))

theorem dist_sq_le_tail_integral_add_mass (x y : M.F) (A : ℝ) :
    dist x y ^ 2 ≤ 2 * (∫ t, (max (|t| - A) 0) ^ 2 ∂differenceMeasure x y) + 2 * A ^ 2 * M.mass2 := by
  have hint := integrable_sq_pos_part_abs_sub (memLp_id_differenceMeasure x y) A
  have := integral_mono ((memLp_two_iff_integrable_sq (by fun_prop)).1 (memLp_id_differenceMeasure x y))
    ((hint.const_mul 2).add (integrable_const (2 * A ^ 2))) fun t => sq_le_two_tail_sq_add t A
  simp only [Pi.add_apply] at this
  rw [integral_sq_differenceMeasure, integral_add (hint.const_mul 2) (integrable_const _), integral_const_mul,
    integral_const, smul_eq_mul, differenceMeasure_real_univ] at this; linarith

theorem gram_box_self_right {X : Type*} [MetricSpace X] [MetricCone X] [CompleteCATZeroSpace X] (V x : X) :
    pairing2 V (x ⊞₂ V) = pairing2 V x + pairing2 V V := by
  rw [box_comm x V]; unfold pairing2; rw [dist_self_box, normOf_box_sq, dist_self]; unfold pairing2; ring

theorem asymptoticDist_le_dist_box_smul (V x y : M.F) (t : ℝ≥0) : asymptoticDist V x y ≤ dist (x ⊞₂ t • V) (y ⊞₂ t • V) :=
  ciInf_le ⟨0, by rintro _ ⟨s, rfl⟩; exact dist_nonneg⟩ t

theorem asymptoticDist_le_dist_box (V x y : M.F) : asymptoticDist V x y ≤ dist (x ⊞₂ V) (y ⊞₂ V) := by
  simpa using asymptoticDist_le_dist_box_smul V x y 1

theorem asymptoticDist_eq_of_gram_add {V u u' : M.F} (h : pairing2 V (u ⊞₂ u') = pairing2 V u + pairing2 V u') :
    asymptoticDist V u u' = dist u u' := by
  unfold asymptoticDist; simp_rw [FiniteRankModel.dist_add_smul_eq_of_gram_add h]; exact ciInf_const

theorem asymptoticDist_box_eq_of_gram_add {V u u' : M.F} (h : pairing2 V (u ⊞₂ u') = pairing2 V u + pairing2 V u') :
    asymptoticDist V (u ⊞₂ V) (u' ⊞₂ V) = dist u u' := by
  unfold asymptoticDist
  simp_rw [show ∀ (t : ℝ≥0) (w : M.F), (w ⊞₂ V) ⊞₂ t • V = w ⊞₂ (1 + t) • V from fun t w => by
    simpa using box_smul_assoc w V 1 t, FiniteRankModel.dist_add_smul_eq_of_gram_add h]
  exact ciInf_const

theorem asymptoticDist_self_right (V x : M.F) : asymptoticDist V x V = dist x V := asymptoticDist_eq_of_gram_add (gram_box_self_right V x)

theorem differenceMeasure_box_self (V u : M.F) : differenceMeasure (u ⊞₂ V) V = differenceMeasure u 0 := by
  have h0 : Filtration2.jointMeasure u (0 : M.F) = (Filtration2.extendedGroupLaw u).map (fun a => (a, (0 : ℝ))) :=
    FiltrationDistance.jointMeasure_eq_map_graph measurable_const fun b => by
      by_cases hb : b ≤ 0 <;> simp_all [Filtration2.zero_step]
  unfold differenceMeasure
  rw [box_comm u V, Filtration2.jointMeasure_swap V (V ⊞₂ u), Filtration2.distribution_sum_eq_convolution, h0, ← Filtration2.map_snd_jointMeasure V u]
  repeat rw [Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1; funext p; simp

theorem gram_sub_gram_le (V x u : M.F) :
    pairing2 x u - pairing2 V u ≤ (dist x V ^ 2 + norm2 u ^ 2 - asymptoticDist V x (u ⊞₂ V) ^ 2) / 2 := by
  have := pow_le_pow_left₀ (asymptotic_dist_nonneg V x (u ⊞₂ V)) (asymptotic_dist_le_dist V x (u ⊞₂ V)) 2
  linarith [dist_sq_eq_norm_sq_sub_two_gram x (u ⊞₂ V), dist_sq_eq_norm_sq_sub_two_gram x V, normOf_box_sq u V, MetricCone.inner_box_left_of_compatible x u V, inner_comm V u]

theorem dist_sq_of_box_eq_and_gram_add {V x y z : M.F} (h : pairing2 V (x ⊞₂ y) = pairing2 V x + pairing2 V y)
    (e : x ⊞₂ y = z ⊞₂ V) : dist z V ^ 2 = 2 * dist x V ^ 2 + 2 * dist y V ^ 2 - dist x y ^ 2 := by
  have h1 := FiniteRankModel.dist_add_smul_eq_of_gram_add (gram_box_self_right V z) 1
  rw [one_smul, ← e, show V ⊞₂ V = (2 : ℝ≥0) • V by
    simpa [one_add_one_eq_two] using smul_box_smul_same (1 : ℝ≥0) 1 V] at h1
  rw [← h1, dist_sq_eq_norm_sq_sub_two_gram, dist_sq_eq_norm_sq_sub_two_gram x V, dist_sq_eq_norm_sq_sub_two_gram y V, dist_sq_eq_norm_sq_sub_two_gram x y, normOf_box_sq, ← inner_self ((2 : ℝ≥0) • V), inner_smul_smul,
    inner_smul_right2, inner_self, inner_comm (x ⊞₂ y) V, h, inner_comm x V, inner_comm y V]
  push_cast; ring

theorem asymptoticDist_le_of_box_eq {V x y z : M.F} (e : x ⊞₂ y = z ⊞₂ V) : asymptoticDist V z x ≤ dist y V :=
  (asymptoticDist_le_dist_box V z x).trans (by rw [← e]; simpa using dist_box_eq_of_compatible x y x V)

end AuxiliaryTheory.PrimeCoordinates.LimitRepresentation
