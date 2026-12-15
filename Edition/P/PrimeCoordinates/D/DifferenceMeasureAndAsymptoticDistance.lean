/- Reading edition
Identifies squared filtration distance with the second moment of the difference measure
and derives truncation bounds and asymptotic distance identities under Gram additivity.
-/

module

public import P.PrimeCoordinates.A.AsymptoticDistanceAndCancellation

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates.AsymptoticFiltrationGeometry
open MetricCone CompleteCATZeroSpace
variable {K : Type} [Field K] {M : FiniteRankModel.{0} K}

instance (x y : M.F) : IsFiniteMeasure (differenceMeasure x y) := by unfold differenceMeasure; infer_instance

theorem memLp_id_differenceMeasure (x y : M.F) : MemLp (fun t : ℝ => t) 2 (differenceMeasure x y) :=
  (memLp_map_measure_iff (by fun_prop) (by fun_prop)).2 ((Filtration2.memLp_fst_jointMeasure x y).sub (Filtration2.memLp_snd_jointMeasure x y))

theorem integral_sq_differenceMeasure (x y : M.F) : ∫ t, t ^ 2 ∂differenceMeasure x y = dist x y ^ 2 := by
  rw [Filtration2.dist_sq_eq_integral_shiftOverlap, differenceMeasure, integral_map (by fun_prop) (by fun_prop)]

theorem differenceMeasure_real_univ (x y : M.F) : (differenceMeasure x y).real Set.univ = M.mass2 := by
  rw [differenceMeasure, map_measureReal_apply (by fun_prop) MeasurableSet.univ, Set.preimage_univ, Filtration2.jointMeasure_univ]
  rfl

theorem integrable_sq_pos_part_abs_sub {μ : Measure ℝ} [IsFiniteMeasure μ] (h : MemLp (fun t : ℝ => t) 2 μ) (A : ℝ) :
    Integrable (fun t : ℝ => (max (|t| - A) 0) ^ 2) μ :=
  ((h.abs.sub (memLp_const A)).sup (memLp_const 0)).integrable_sq

theorem tendsto_dist_truncate2 {μ : Measure ℝ} [IsFiniteMeasure μ] (h : MemLp (fun t : ℝ => t) 2 μ) :
    Tendsto (fun A : ℝ => ∫ t, (max (|t| - A) 0) ^ 2 ∂μ) atTop (𝓝 0) := by
  have := tendsto_integral_filter_of_dominated_convergence (μ := μ) (l := atTop)
    (F := fun (A : ℝ) (t : ℝ) => (max (|t| - A) 0) ^ 2) (f := fun _ => 0) (fun t => t ^ 2)
    (.of_forall fun A => by fun_prop) ?_ h.integrable_sq (ae_of_all _ fun t => ?_)
  · simpa using this
  · filter_upwards [eventually_ge_atTop 0] with A hA
    refine ae_of_all _ fun t => ?_
    rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs t]
    exact pow_le_pow_left₀ (le_max_right _ _) (max_le (by linarith) (abs_nonneg t)) 2
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop |t|] with A hA
    rw [max_eq_right (by linarith), zero_pow two_ne_zero]

theorem dist_sq_le_tail_integral_add_mass (x y : M.F) (A : ℝ) :
    dist x y ^ 2 ≤ 2 * (∫ t, (max (|t| - A) 0) ^ 2 ∂differenceMeasure x y) + 2 * A ^ 2 * M.mass2 := by
  have int := integrable_sq_pos_part_abs_sub (memLp_id_differenceMeasure x y) A
  rw [← integral_sq_differenceMeasure, ← differenceMeasure_real_univ x y, mul_comm (2 * A ^ 2), ← smul_eq_mul (Measure.real _ _),
    ← integral_const, ← integral_const_mul, ← integral_add (int.const_mul 2) (integrable_const _)]
  refine integral_mono (memLp_id_differenceMeasure x y).integrable_sq ((int.const_mul 2).add (integrable_const _)) fun t => ?_
  have h₁ : |t| ≤ max (|t| - A) 0 + A := by linarith [le_max_left (|t| - A) 0]
  have h₂ := pow_le_pow_left₀ (abs_nonneg t) h₁ 2
  rw [sq_abs] at h₂
  dsimp only
  nlinarith [sq_nonneg (max (|t| - A) 0 - A)]

theorem gram_box_self_right {X : Type*} [MetricSpace X] [MetricCone X] [CompleteCATZeroSpace X] (V x : X) :
    pairing2 V (x ⊞₂ V) = pairing2 V x + pairing2 V V := by
  have h₁ := dist_sq_eq_norm_sq_sub_inner V (V ⊞₂ x)
  rw [dist_self_box, normOf_box_sq] at h₁
  rw [box_comm, inner_self]
  linarith

theorem asymptoticDist_le_dist_box_smul (V x y : M.F) (t : ℝ≥0) : asymptoticDist V x y ≤ dist (x ⊞₂ t • V) (y ⊞₂ t • V) :=
  ciInf_le ⟨0, by rintro _ ⟨t, rfl⟩; exact dist_nonneg⟩ t

theorem asymptoticDist_le_dist_box (V x y : M.F) : asymptoticDist V x y ≤ dist (x ⊞₂ V) (y ⊞₂ V) := by
  simpa only [one_smul] using asymptoticDist_le_dist_box_smul V x y 1

theorem asymptoticDist_eq_of_gram_add {V u u' : M.F} (h : pairing2 V (u ⊞₂ u') = pairing2 V u + pairing2 V u') : asymptoticDist V u u' = dist u u' := by
  simp only [asymptoticDist, preserves_pairing_of_additivity V u u' h, ciInf_const]

theorem asymptoticDist_box_eq_of_gram_add {V u u' : M.F} (h : pairing2 V (u ⊞₂ u') = pairing2 V u + pairing2 V u') :
    asymptoticDist V (u ⊞₂ V) (u' ⊞₂ V) = dist u u' := by
  have shift : ∀ (x : M.F) (t : ℝ≥0), (x ⊞₂ V) ⊞₂ t • V = x ⊞₂ (1 + t) • V := fun x t => by
    rw [← box_smul_assoc, one_smul]
  simp only [asymptoticDist, shift, preserves_pairing_of_additivity V u u' h, ciInf_const]

theorem asymptoticDist_self_right (V x : M.F) : asymptoticDist V x V = dist x V := asymptoticDist_eq_of_gram_add (gram_box_self_right V x)

theorem differenceMeasure_box_self (V u : M.F) : differenceMeasure (u ⊞₂ V) V = differenceMeasure u 0 := by
  simpa only [zero_box] using difference_measure_of_additivity V u 0 (by simp)

theorem gram_sub_le_of_asymptoticDist (V x u : M.F) :
    pairing2 x u - pairing2 V u ≤ (dist x V ^ 2 + norm2 u ^ 2 - asymptoticDist V x (u ⊞₂ V) ^ 2) / 2 := by
  have h₁ := pow_le_pow_left₀ (asymptotic_dist_nonneg V x (u ⊞₂ V)) (asymptotic_dist_le_dist V x (u ⊞₂ V)) 2
  rw [dist_sq_eq_norm_sq_sub_inner, normOf_box_sq] at h₁
  have h₂ := inner_box_left_of_compatible x u V
  rw [dist_sq_eq_norm_sq_sub_inner, inner_comm V u]
  linarith

theorem dist_sq_of_box_eq_and_gram_add {V x y z : M.F} (h : pairing2 V (x ⊞₂ y) = pairing2 V x + pairing2 V y) (e : x ⊞₂ y = z ⊞₂ V) :
    dist z V ^ 2 = 2 * dist x V ^ 2 + 2 * dist y V ^ 2 - dist x y ^ 2 := by
  have h₁ := preserves_pairing_of_additivity V z V (gram_box_self_right V z) 1
  have two : V ⊞₂ V = (2 : ℝ≥0) • V := by
    simpa only [one_smul, one_add_one_eq_two] using smul_box_smul_same 1 1 V
  rw [one_smul, ← e, two] at h₁
  rw [← h₁, dist_sq_eq_norm_sq_sub_inner, normOf_box_sq, normOf_smul, inner_smul_right2, inner_comm _ V, h, dist_sq_eq_norm_sq_sub_inner, dist_sq_eq_norm_sq_sub_inner, dist_sq_eq_norm_sq_sub_inner,
    inner_comm x V, inner_comm y V]
  push_cast
  ring

theorem asymptoticDist_le_of_box_eq {V x y z : M.F} (e : x ⊞₂ y = z ⊞₂ V) : asymptoticDist V z x ≤ dist y V := by
  refine (asymptoticDist_le_dist_box V z x).trans ?_
  rw [← e]
  simpa only [dist_self, zero_add] using dist_box_eq_of_compatible x y x V

end AuxiliaryTheory.PrimeCoordinates.AsymptoticFiltrationGeometry
