/- Reading edition
Shows that Eisenstein sums depend only on the period lattice and represents every period
lattice by a scaled upper half plane period pair.
-/

module
public import P.Consequences.S.ScaledStandardPeriodPairPart3

@[expose] public section

namespace ArithmeticResults

open UpperHalfPlane

theorem eisenstein_sum_eq_of_lattice_eq {L L' : PeriodPair} (h : L.lattice = L'.lattice) (n : ℕ) :
    L.G n = L'.G n := by
  rw [PeriodPair.G, PeriodPair.G, h]

private theorem omega_one_ne_zero (L : PeriodPair) : L.ω₁ ≠ 0 := by
  simpa using L.indep.ne_zero 0

private theorem period_pair_omega_two_ne_zero2 (L : PeriodPair) : L.ω₂ ≠ 0 := by
  simpa using L.indep.ne_zero 1

private theorem omega_two_div_omega_one_im_ne_zero (L : PeriodPair) : (L.ω₂ / L.ω₁).im ≠ 0 := by
  intro hImPos11
  set z := L.ω₂ / L.ω₁ with hz
  have h1 := omega_one_ne_zero L
  have hzr : z = (z.re : ℂ) := by
    apply Complex.ext <;> simp [hImPos11]
  have h2 : L.ω₂ = (z.re : ℂ) * L.ω₁ := by
    rw [← hzr, hz, div_mul_cancel₀ _ h1]
  have h3 : z.re • L.ω₁ + (-1 : ℝ) • L.ω₂ = 0 := by
    rw [h2, Complex.real_smul, Complex.real_smul]
    push_cast
    ring
  have := (LinearIndependent.pair_iff.1 L.indep) _ _ h3
  norm_num at this

theorem exists_scaled_period_pair_lattice (L : PeriodPair) :
    ∃ (τ : ℍ) (μ : ℂ) (hμ : μ ≠ 0), L.lattice = (scaledPeriodPair4 τ μ hμ).lattice := by
  have h1 := omega_one_ne_zero L
  have h2 := period_pair_omega_two_ne_zero2 L
  rcases lt_or_gt_of_ne (omega_two_div_omega_one_im_ne_zero L) with hImPos11 | hImPos11
  · have hRatioIm : 0 < (L.ω₁ / L.ω₂).im := by
      rw [← inv_div, Complex.inv_im, neg_div]
      exact neg_pos.2 (div_neg_of_neg_of_pos hImPos11 (Complex.normSq_pos.2 (div_ne_zero h2 h1)))
    refine ⟨UpperHalfPlane.mk (L.ω₁ / L.ω₂) hRatioIm, L.ω₂, h2, ?_⟩
    simp only [PeriodPair.lattice, scaledPeriodPair4, mul_div_cancel₀ _ h2,
      Set.pair_comm L.ω₁ L.ω₂]
  · refine ⟨UpperHalfPlane.mk (L.ω₂ / L.ω₁) hImPos11, L.ω₁, h1, ?_⟩
    simp only [PeriodPair.lattice, scaledPeriodPair4, mul_div_cancel₀ _ h1]

end ArithmeticResults
