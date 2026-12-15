/- Reading edition
Establishes integrability under affine exponential decay, linear growth of Lipschitz
functions and boundedness of continuous functions converging at infinity.
-/

module

public import Mathlib

@[expose] public section

namespace ZeroEstimates.CompletedL

open Real MeasureTheory Filter Topology

theorem mul_exp_neg_le {ρ v : ℝ} (hρ : 0 < ρ) :
    v * rexp (-ρ * v) ≤ 2 / ρ * rexp (-(ρ / 2) * v) := by
  have h1 : ρ / 2 * v ≤ rexp (ρ / 2 * v) := by
    have := Real.add_one_le_exp (ρ / 2 * v)
    linarith
  calc v * rexp (-ρ * v) = 2 / ρ * (ρ / 2 * v) * rexp (-ρ * v) := by field_simp
    _ ≤ 2 / ρ * rexp (ρ / 2 * v) * rexp (-ρ * v) := by gcongr
    _ = 2 / ρ * rexp (-(ρ / 2) * v) := by
      rw [mul_assoc, ← Real.exp_add]
      congr 2
      ring

theorem integrableOn_Ioi_of_linear_exp_bound {E : Type*} [NormedAddCommGroup E] {g : ℝ → E} {A B ρ : ℝ}
    (hρ : 0 < ρ) (hB : 0 ≤ B) (hg : AEStronglyMeasurable g (volume.restrict (Set.Ioi 0)))
    (hb : ∀ v : ℝ, 0 < v → ‖g v‖ ≤ (A + B * v) * rexp (-ρ * v)) :
    IntegrableOn g (Set.Ioi 0) := by
  refine Integrable.mono'
    (g := fun v => A * rexp (-ρ * v) + B * (2 / ρ) * rexp (-(ρ / 2) * v)) ?_ hg ?_
  · exact ((exp_neg_integrableOn_Ioi 0 hρ).const_mul A).add
      ((exp_neg_integrableOn_Ioi 0 (half_pos hρ)).const_mul _)
  · refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun v hWitness => ?_)
    refine (hb v hWitness).trans ?_
    calc (A + B * v) * rexp (-ρ * v) = A * rexp (-ρ * v) + B * (v * rexp (-ρ * v)) := by ring
      _ ≤ A * rexp (-ρ * v) + B * (2 / ρ * rexp (-(ρ / 2) * v)) :=
        add_le_add_right (mul_le_mul_of_nonneg_left (mul_exp_neg_le hρ) hB) _
      _ = A * rexp (-ρ * v) + B * (2 / ρ) * rexp (-(ρ / 2) * v) := by ring

theorem norm_le_of_lipschitz_nonneg {D : ℝ → ℝ} {L : NNReal} (hD : LipschitzWith L D) {v : ℝ}
    (hWitness : 0 ≤ v) : ‖D v‖ ≤ ‖D 0‖ + L * v := by
  have h1 := hD.dist_le_mul v 0
  rw [Real.dist_eq, Real.dist_eq, sub_zero, abs_of_nonneg hWitness] at h1
  have h2 := abs_sub_abs_le_abs_sub (D v) (D 0)
  rw [Real.norm_eq_abs, Real.norm_eq_abs]
  linarith

theorem lipschitz_max_zero_extension {D : ℝ → ℝ} {L : NNReal} (hD : LipschitzOnWith L D (Set.Ici 0)) :
    LipschitzWith L (fun v => D (max v 0)) := by
  refine LipschitzWith.of_dist_le_mul fun v w => ?_
  refine (hD.dist_le_mul (max v 0) (le_max_right v 0) (max w 0) (le_max_right w 0)).trans ?_
  gcongr
  rw [Real.dist_eq, Real.dist_eq]
  exact abs_max_sub_max_le_abs v w 0

theorem bounded_on_Ici_of_tendsto_atTop {D : ℝ → ℝ} (hD : Continuous D) {c : ℝ}
    (hc : Tendsto D atTop (𝓝 c)) : ∃ M : ℝ, ∀ v : ℝ, 0 ≤ v → ‖D v‖ ≤ M := by
  obtain ⟨T, hT⟩ := eventually_atTop.1 (hc.eventually (Metric.closedBall_mem_nhds c one_pos))
  obtain ⟨M₀, hUniformBound⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := T)).exists_bound_of_continuousOn
    hD.continuousOn
  refine ⟨max M₀ (‖c‖ + 1), fun v hWitness => ?_⟩
  rcases le_total v T with h | h
  · exact (hUniformBound v ⟨hWitness, h⟩).trans (le_max_left _ _)
  · have h1 := hT v h
    rw [dist_eq_norm] at h1
    have h2 : ‖D v‖ ≤ ‖c‖ + ‖D v - c‖ := by simpa using norm_add_le c (D v - c)
    have h3 := le_max_right M₀ (‖c‖ + 1)
    linarith

end ZeroEstimates.CompletedL
