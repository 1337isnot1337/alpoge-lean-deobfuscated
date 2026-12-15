/- Reading edition
Shows the combined level 2·lcm(4, L g, L′ g) is positive and that its multiples are
divisible by 2, 4, L g and L′ g, then uses this level to derive the uniform statement from
the theta hypotheses.
-/

module
public import P.AbelianHeights.T.ThetaLevelStepInterfacesPart2
public import P.AbelianHeights.T.ThetaEmbeddingBoundAssemblyPart2

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open FaltingsHeightBounds

private theorem combined_level_pos {L L' : ℕ → ℕ} {g : ℕ} (hL : 0 < L g) (hL' : 0 < L' g) :
    0 < combinedLevel2 L L' g :=
  Nat.mul_pos two_pos (Nat.lcm_pos (by norm_num) (Nat.lcm_pos hL hL'))

private theorem dvd_of_combined_level_dvd {L L' : ℕ → ℕ} {g M : ℕ}
    (h : combinedLevel2 L L' g ∣ M) :
    2 ∣ M ∧ 4 ∣ M ∧ L g ∣ M ∧ L' g ∣ M := by
  have hl : Nat.lcm 4 (Nat.lcm (L g) (L' g)) ∣ M := Dvd.dvd.trans (Dvd.intro_left 2 rfl) h
  have hLcmDvd : Nat.lcm (L g) (L' g) ∣ M := (Nat.dvd_lcm_right _ _).trans hl
  exact ⟨(Dvd.intro _ rfl).trans h, (Nat.dvd_lcm_left _ _).trans hl,
    (Nat.dvd_lcm_left _ _).trans hLcmDvd, (Nat.dvd_lcm_right _ _).trans hLcmDvd⟩

theorem uniform_statement_at_combined_level : ConjugacyLevelAgreement := by
  intro primeParam hprime hHypA hHypB L L' hB hS g
  obtain ⟨hdesc, hDescAux⟩ := theta_ideal_assembly relations_spanned_by_cyclotomic
    theta_vanishing_assembly fourier_expansion_of_eval exp_unique_of_fourier_unique2
    signed_permute_vanishing vanishing_ideal_bihomogeneous
    (fun g M => gram_fiber_finite (g := g) (M := M)) theta_monomial_series_expansion
    fourier_coeffs_unique2 (fun g M => fourier_coeff_integrality (g := g) (M := M))
    kernel_spanned_by_subfield_solutions galois_twist_phase_transform bidegree_signed_permute
  refine ⟨combined_level_pos (hB g).1 (hS g).1, fun M hM hdvd => ?_⟩
  rcases Nat.eq_zero_or_pos g with rfl | hg
  · exact genus_zero_case M hM
  obtain ⟨hTwoPow, h4, hDvdAux, hLevelDvd⟩ := dvd_of_combined_level_dvd hdvd
  have h2 : 2 ≤ M := Nat.le_of_dvd hM hTwoPow
  exact projective_to_aut_theta_transformation theta_relations_vanish_under_scaling hprime hHypA
    prime_eq_of_same_transcendence_degree algebraicIndependent_map_automorphism g M hM hg h2 hTwoPow
    (primeParam exists_nonvanishing_theta_subset scaling_preserves_char_set_property hHypB twist_factor_properties g M hM h4
      ((hB g).2 M hM hDvdAux) ((hS g).2 M hM hLevelDvd)
      (galois_conjugate_theta_relations cyclotomic_field_stability g M hM (hdesc g M)
        (hDescAux g M hM)))

end ArithmeticCore.AbelianHeights2
