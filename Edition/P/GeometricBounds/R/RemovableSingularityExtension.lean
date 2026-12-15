/- Reading edition
Proves that a holomorphic vector-valued function on a punctured open set extends
holomorphically across finitely many points when its squared norm weighted by a separable
polynomial is bounded.
-/

import Mathlib

noncomputable section

open Set Filter Topology Metric Polynomial Asymptotics

namespace ArithmeticCore.MilnorWood2.RootMonodromy.RemovableSingularityExtension

variable {k : ℕ}

theorem linear_lower_bound_of_separable {p : ℂ[X]} (hp : p.Separable) (s : ℂ) :
    ∃ c' > (0 : ℝ), ∀ᶠ T in 𝓝 s, c' * ‖T - s‖ ≤ ‖p.eval T‖ := by
  have hp0 : p ≠ 0 := hp.ne_zero
  obtain ⟨q, hpq, hq⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd p hp0 s
  have hm : p.rootMultiplicity s ≤ 1 := rootMultiplicity_le_one_of_separable hp s
  have hqs : q.eval s ≠ 0 := fun h => hq (dvd_iff_isRoot.2 h)
  have hQPos2 : 0 < ‖q.eval s‖ := norm_pos_iff.2 hqs
  refine ⟨‖q.eval s‖ / 2, by positivity, ?_⟩
  have h1 : ∀ᶠ T in 𝓝 s, ‖q.eval s‖ / 2 < ‖q.eval T‖ := by
    have hc : ContinuousAt (fun T => ‖q.eval T‖) s := (q.continuous.norm).continuousAt
    exact hc.eventually (lt_mem_nhds (by linarith))
  have h2 : ∀ᶠ T in 𝓝 s, ‖T - s‖ < 1 := by
    have : ∀ᶠ T in 𝓝 s, T ∈ ball s 1 := ball_mem_nhds s one_pos
    filter_upwards [this] with T hT
    simpa [dist_eq_norm] using hT
  filter_upwards [h1, h2] with T hT1 hUpperBound
  have hRealization : p.eval T = (T - s) ^ p.rootMultiplicity s * q.eval T := by
    conv_lhs => rw [hpq]
    simp
  rw [hRealization, norm_mul, norm_pow]
  have hn : 0 ≤ ‖T - s‖ := norm_nonneg _
  have hPowBound8 : ‖T - s‖ ≤ ‖T - s‖ ^ p.rootMultiplicity s := by
    interval_cases h : p.rootMultiplicity s
    · simp; linarith
    · simp
  calc ‖q.eval s‖ / 2 * ‖T - s‖ ≤ ‖q.eval T‖ * ‖T - s‖ := by gcongr
    _ ≤ ‖q.eval T‖ * ‖T - s‖ ^ p.rootMultiplicity s := by gcongr
    _ = _ := by ring

theorem isLittleO_inv_of_poly_sq_bound {g : ℂ → Fin k → ℂ} {p : ℂ[X]} {c K : ℝ} {s : ℂ} (hp : p.Separable)
    (hc : 0 < c) (hb : ∀ᶠ T in 𝓝[≠] s, ∀ a, c * ‖p.eval T‖ * ‖g T a‖ ^ 2 ≤ K) :
    (fun T => g T - g s) =o[𝓝[≠] s] fun T => (T - s)⁻¹ := by
  obtain ⟨c', hc', hRealization⟩ := linear_lower_bound_of_separable hp s
  rw [isLittleO_iff]
  intro ε hε
  set K' := max K 1
  have hK' : 0 < K' := lt_of_lt_of_le one_pos (le_max_right _ _)
  set δ := min ((ε / 2) ^ 2 * (c * c') / K') (ε / 2 / (‖g s‖ + 1))
  have hδ : 0 < δ := by positivity
  have hball : ∀ᶠ T in 𝓝[≠] s, ‖T - s‖ < δ := by
    have : ∀ᶠ T in 𝓝 s, T ∈ ball s δ := ball_mem_nhds s hδ
    filter_upwards [nhdsWithin_le_nhds this] with T hT
    simpa [dist_eq_norm] using hT
  filter_upwards [hb, nhdsWithin_le_nhds hRealization, hball, self_mem_nhdsWithin] with T hBetaT2 hEvLeT hLeOneDivT hTs
  have hTAux13 : 0 < ‖T - s‖ := norm_pos_iff.2 (sub_ne_zero.2 hTs)
  rw [norm_inv, ← div_eq_mul_inv, le_div_iff₀ hTAux13]
  have hWeightAux : ‖g T‖ * ‖T - s‖ ≤ ε / 2 := by
    have hcomp : ∀ a, ‖g T a‖ ≤ ε / 2 / ‖T - s‖ := by
      intro a
      rw [le_div_iff₀ hTAux13]
      have h2 : c * (c' * ‖T - s‖) * ‖g T a‖ ^ 2 ≤ K' :=
        le_trans (by gcongr) ((hBetaT2 a).trans (le_max_left _ _))
      have h3 : ‖T - s‖ * K' ≤ (ε / 2) ^ 2 * (c * c') := by
        have := hLeOneDivT.le.trans (min_le_left _ _)
        rwa [le_div_iff₀ hK'] at this
      have h5 : (c * c') * (‖g T a‖ * ‖T - s‖) ^ 2 ≤ (c * c') * (ε / 2) ^ 2 := by
        calc (c * c') * (‖g T a‖ * ‖T - s‖) ^ 2 = ‖T - s‖ * (c * (c' * ‖T - s‖) * ‖g T a‖ ^ 2) := by ring
          _ ≤ ‖T - s‖ * K' := mul_le_mul_of_nonneg_left h2 hTAux13.le
          _ ≤ _ := by linarith
      have h6 := le_of_mul_le_mul_left h5 (by positivity)
      have h7 : 0 ≤ ‖g T a‖ * ‖T - s‖ := by positivity
      nlinarith
    have := (pi_norm_le_iff_of_nonneg (by positivity)).2 hcomp
    rwa [le_div_iff₀ hTAux13] at this
  have hgs : ‖g s‖ * ‖T - s‖ ≤ ε / 2 := by
    have h1 : ‖T - s‖ ≤ ε / 2 / (‖g s‖ + 1) := hLeOneDivT.le.trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at h1
    nlinarith [norm_nonneg (g s)]
  calc ‖g T - g s‖ * ‖T - s‖ ≤ (‖g T‖ + ‖g s‖) * ‖T - s‖ := by gcongr; exact norm_sub_le _ _
    _ ≤ ε := by linarith

theorem exists_diffOn_ext_of_poly_sq_bound {O S : Set ℂ} {g : ℂ → Fin k → ℂ} {p : ℂ[X]} {c K : ℝ}
    (hp : p.Separable) (hc : 0 < c) (hO : IsOpen O) (hS : S.Finite) (hg : DifferentiableOn ℂ g (O \ S))
    (hb : ∀ T ∈ O \ S, ∀ a, c * ‖p.eval T‖ * ‖g T a‖ ^ 2 ≤ K) :
    ∃ f : ℂ → Fin k → ℂ, DifferentiableOn ℂ f O ∧ ∀ T ∈ O \ S, f T = g T := by
  classical
  refine ⟨fun T => if T ∈ S then limUnder (𝓝[≠] T) g else g T, ?_, fun T hT => by simp [hT.2]⟩
  intro T hT
  refine DifferentiableAt.differentiableWithinAt ?_
  by_cases hTS : T ∈ S
  · set V := O \ (S \ {T}) with hVDef
    have hV : V ∈ 𝓝 T :=
      (hO.sdiff (hS.subset sdiff_subset).isClosed).mem_nhds ⟨hT, fun h => h.2 rfl⟩
    have hAuxEq6 : V \ {T} = O \ S := by
      ext z
      simp only [hVDef, Set.mem_sdiff, mem_singleton_iff]
      constructor
      · rintro ⟨⟨hEvalMem3, hz⟩, hzBound3⟩
        exact ⟨hEvalMem3, fun h => hz ⟨h, hzBound3⟩⟩
      · rintro ⟨hEvalMem3, hz⟩
        exact ⟨⟨hEvalMem3, fun h => hz h.1⟩, fun h => hz (h ▸ hTS)⟩
    have hd : DifferentiableOn ℂ g (V \ {T}) := hAuxEq6 ▸ hg
    have hBetaT2 : ∀ᶠ z in 𝓝[≠] T, ∀ a, c * ‖p.eval z‖ * ‖g z a‖ ^ 2 ≤ K := by
      filter_upwards [sdiff_mem_nhdsWithin_compl hV {T}] with z hz
      exact hb z (hAuxEq6 ▸ hz)
    have hu := Complex.differentiableOn_update_limUnder_of_isLittleO hV hd (isLittleO_inv_of_poly_sq_bound hp hc hBetaT2)
    refine (hu.differentiableAt hV).congr_of_eventuallyEq ?_
    filter_upwards [hV] with z hz
    by_cases hzBound3 : z = T
    · subst hzBound3
      simp [hTS]
    · have hzLeS : z ∉ S := fun h => hz.2 ⟨h, hzBound3⟩
      simp [Function.update_of_ne hzBound3, hzLeS]
  · have hValuationAux9 : O \ S ∈ 𝓝 T := (hO.sdiff hS.isClosed).mem_nhds ⟨hT, hTS⟩
    refine (hg.differentiableAt hValuationAux9).congr_of_eventuallyEq ?_
    filter_upwards [hValuationAux9] with z hz
    simp [hz.2]

end ArithmeticCore.MilnorWood2.RootMonodromy.RemovableSingularityExtension
