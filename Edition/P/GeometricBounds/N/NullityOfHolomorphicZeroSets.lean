/- Reading edition
Proves that the zero set of a holomorphic function on an open complex domain has measure
zero when nonzero values occur arbitrarily near every point.
-/

import P.GeometricBounds.C.ComplexLineSlicingOfIntegrals

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace ArithmeticCore.MilnorWood2.ChartCover2.HolomorphicZeroSetMeasure
open Hyperbolic2 (ComplexVec normSq2)

private theorem volume_zero_set_disc_eq_zero {η : ℂ → ℂ} {R : ℝ} (hη : DifferentiableOn ℂ η (ball 0 R)) {t₀ : ℂ}
    (h₀ : t₀ ∈ ball (0 : ℂ) R) (hNonzero : η t₀ ≠ 0) : volume {t ∈ ball (0 : ℂ) R | η t = 0} = 0 := by
  refine measure_null_of_locally_null _ fun t ht => ⟨{t}, ?_, measure_singleton t⟩
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds
    (eventually_nhdsWithin_iff.1 (eventually_ne_zero_punctured hη h₀ hNonzero ht.1)), self_mem_nhdsWithin] with s hs hs'
  by_contra h
  exact hs h hs'.2

theorem volume_zero_set_eq_zero_of_frequently {n : ℕ} {O : Set (ComplexVec n)} {h : ComplexVec n → ℂ} (hO : IsOpen O)
    (hh : DifferentiableOn ℂ h O) (hNonzero : ∀ ξ ∈ O, ∃ᶠ z in 𝓝 ξ, h z ≠ 0) : volume {ξ ∈ O | h ξ = 0} = 0 := by
  have hZeroSetMeas : MeasurableSet {ξ ∈ O | h ξ = 0} := by
    have ho : IsOpen (O ∩ h ⁻¹' {0}ᶜ) := hh.continuousOn.isOpen_inter_preimage hO isOpen_compl_singleton
    convert hO.measurableSet.diff ho.measurableSet using 1
    ext z
    simp +contextual
  refine measure_null_of_locally_null _ fun ξ hξ => ?_
  obtain ⟨v, ρ, hρ, hvSpec⟩ := exists_good_direction hO hh hξ.1 (hNonzero ξ hξ.1)
  set S := {ξ ∈ O | h ξ = 0} ∩ ball ξ (ρ / 2)
  refine ⟨S, inter_mem_nhdsWithin _ (ball_mem_nhds _ (half_pos hρ)), ?_⟩
  have hS : MeasurableSet S := hZeroSetMeas.inter measurableSet_ball
  set δ := min 1 (ρ / 2 / (‖v‖ + 1))
  have hδ : 0 < δ := lt_min one_pos (by positivity)
  have key := lintegral_line_shift (measurable_one.indicator hS) v (ball 0 δ)
  have hLintegralZero : ∀ z, ∫⁻ t in ball (0 : ℂ) δ, S.indicator (1 : ComplexVec n → ℝ≥0∞) (z + t • v) = 0 := by
    intro z
    rw [← nonpos_iff_eq_zero, ← lintegral_zero (μ := volume.restrict (ball (0 : ℂ) δ))]
    refine lintegral_mono_ae ((ae_restrict_iff' measurableSet_ball).2 ?_)
    by_cases hz : z ∈ closedBall ξ ρ
    · have hd : DifferentiableOn ℂ (fun t : ℂ => h (z + t • v)) (ball 0 2) :=
        hh.comp (by fun_prop) fun t ht => (hvSpec z hz).1 t ht
      have h0 := volume_zero_set_disc_eq_zero hd (t₀ := 1) (by simp) ((hvSpec z hz).2 1 (by simp))
      filter_upwards [measure_eq_zero_iff_ae_notMem.1 h0] with t ht htLt
      refine (indicator_of_notMem (fun hm => ht ⟨?_, hm.1.2⟩) _).le
      exact ball_subset_ball ((min_le_left _ _).trans one_le_two) htLt
    · refine Eventually.of_forall fun t ht => (indicator_of_notMem (fun hm => hz ?_) _).le
      have h1 : ‖t‖ * (‖v‖ + 1) ≤ ρ / 2 :=
        (le_div_iff₀ (by positivity)).1 ((mem_ball_zero_iff.1 ht).le.trans (min_le_right _ _))
      have h2 : dist z (z + t • v) ≤ ρ / 2 := by
        rw [dist_self_add_right, norm_smul]
        nlinarith [norm_nonneg t]
      have h3 := mem_ball.1 hm.2
      rw [mem_closedBall]
      linarith [dist_triangle z (z + t • v) ξ]
  simp only [hLintegralZero, lintegral_zero, lintegral_indicator_one hS] at key
  exact (mul_eq_zero.1 key.symm).resolve_left (measure_ball_pos _ _ hδ).ne'

end ArithmeticCore.MilnorWood2.ChartCover2.HolomorphicZeroSetMeasure
