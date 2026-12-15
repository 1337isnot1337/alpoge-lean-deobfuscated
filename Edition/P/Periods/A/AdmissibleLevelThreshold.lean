/- Reading edition
Shows for every dimension there is a positive level N such that every multiple of N
satisfies the required level property, using an explicit threshold built from the
reduction constant.
-/

import P.Periods.B.BigradedIntegralityOfThetaJetMinors
import P.Periods.W.WeightedThetaFrameSystems

namespace PeriodLatticeRealization

open Transcendence.K Matrix Complex ArithmeticCore.AbelianHeights2 HeightConstants

theorem exists_admissible_level_multiple : EventualThetaDeterminantIntegrality := by
  intro g
  obtain ⟨N, hN⟩ := exists_weighted_theta_frame_system g one_pos
  refine ⟨4 * (N + reductionConstant g + 1), by positivity, fun M hM hd => ?_⟩
  have h₄ : 4 ∣ M := (dvd_mul_right _ _).trans hd
  have le := Nat.le_of_dvd hM hd
  have hL : reductionConstant g ≤ M := by omega
  refine ⟨fun f => ?_, fun f => ?_, fun f => ?_⟩
  · by_cases h : ∀ i, ¬ (f i).isRight
    · exact ⟨Polynomial.X, Polynomial.monic_X, fun P _ => by simp [theta_jet_det_eq_zero_of_all_left h]⟩
    · push Not at h
      obtain ⟨i, hi⟩ := h
      exact theta_jet_det_bigraded_integral hL h₄ f id (by omega) (Finset.card_ne_zero.2 ⟨i, by simpa using hi⟩) rfl
        fun s c d P Q k => by rw [mul_add 4, ← mul_assoc 4 2]; exact k.thetaJetDeterminant_pow_four_eq f
  · exact theta_jet_det_bigraded_integral hL h₄ (fun i => .inr (f i)) (fun t => .inl (t.elim (.inl true) .inr)) (k := 2)
      (m := g + 1) (by omega) (by omega) (by simp) fun s c d P Q k => k.stableLead f
  · obtain ⟨S, _, X, h₁, -, s, n, hn, h₂⟩ :=
      hN M (by omega) (even_iff_two_dvd.2 ((show 2 ∣ 4 by norm_num).trans h₄))
    rcases Set.eq_empty_or_nonempty {τ : Matrix (Fin g) (Fin g) ℂ | sourceSiegel τ} with e | ⟨Ω, h₀⟩
    · exact ⟨1, Polynomial.monic_one, fun P hP => absurd hP (Set.eq_empty_iff_forall_notMem.1 e P.1)⟩
    obtain ⟨χ, hχ, ne⟩ := exists_nonvanishing_quarter_cover theta_first_jet_translation_law exists_nonzero_theta_level_two hM.ne' h₄ h₀
    obtain ⟨ξ, hξ, e, -⟩ := h₂ Ω h₀
    refine IsIntegralOverCoordinates.of_nsmul_pow hn four_ne_zero ((X.scaled_form_is_integral (by unfold thetaFrameExponent; omega) (h₁ χ hχ)
      (by positivity) s ⟨ξ, hξ, fun c => ?_⟩ f).transfer MvPolynomial.X fun ⟨τ, c⟩ hτ => ?_)
    · rw [e, theta_constant_eq_phase_mul_char h₀.1]
      exact mul_ne_zero (exp_ne_zero _) (ne c)
    · obtain ⟨ξ, hξ, e, e'⟩ := h₂ τ hτ
      exact ⟨(ξ, c), hξ, by simp only [e']; ring, fun i => by simp only [e, MvPolynomial.aeval_X]⟩

end PeriodLatticeRealization
