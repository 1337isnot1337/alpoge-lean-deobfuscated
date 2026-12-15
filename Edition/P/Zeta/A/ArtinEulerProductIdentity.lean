/- Reading edition
Shows prime norms are at least two so norm powers lie in the unit disc, and identifies the
product of inverse Euler factors of a representation with the exponential of its Artin
logarithmic series.
-/

module

public import P.Zeta.A.ArtinLogSeriesData
public import P.Zeta.T.TraceLogSeriesInverseDeterminant
public import P.Zeta.F.FrobeniusAverageAsInertiaTrace
public import P.Zeta.E.ExpProductOfPartialSums
public import P.Zeta.A.ArtinLogSeriesAnalyticBounds

@[expose] public section

namespace ZetaTheory.LocalFactors

open NumberField IsDedekindDomain

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

namespace EulerProduct

theorem two_le_absNorm6 (v : HeightOneSpectrum (𝓞 K)) : 2 ≤ Ideal.absNorm v.asIdeal := by
  have h0 : Ideal.absNorm v.asIdeal ≠ 0 := by
    rw [Ne, Ideal.absNorm_eq_zero_iff]
    exact v.ne_bot
  have h1 : Ideal.absNorm v.asIdeal ≠ 1 := by
    rw [Ne, Ideal.absNorm_eq_one_iff]
    exact v.isPrime.ne_top
  omega

theorem norm_absNorm_cpow_neg_lt_one2 (v : HeightOneSpectrum (𝓞 K)) {s : ℂ} (hs : 1 < s.re) :
    ‖(Ideal.absNorm v.asIdeal : ℂ) ^ (-s)‖ < 1 := by
  have h2 := two_le_absNorm6 v
  rw [Complex.norm_natCast_cpow_of_pos (by omega)]
  apply Real.rpow_lt_one_of_one_lt_of_neg
  · exact_mod_cast (by omega : 1 < Ideal.absNorm v.asIdeal)
  · simp only [Complex.neg_re]
    linarith

end EulerProduct

open EulerProduct

theorem hasProd_inv_euler_factors_eq_exp [IsGalois K L] {V : Type} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (ρ : Representation ℂ Gal(L/K) V)
    (P : HeightOneSpectrum (𝓞 K) → ℂ → ℂ) (hP : ∀ v, IsEulerFactor2 ρ v (P v)) {s : ℂ}
    (hs : 1 < s.re) :
    HasProd (fun v => (P v ((Ideal.absNorm v.asIdeal : ℂ) ^ (-s)))⁻¹)
      (Complex.exp (artinLogSeries (representationTrace ρ) s)) := by
  choose Q hQ hComap4 σ hσ A hA hA3 using hP
  have key : ∀ v, (P v ((Ideal.absNorm v.asIdeal : ℂ) ^ (-s)))⁻¹ =
      Complex.exp (∑' j, artinLogTerm (representationTrace ρ) s (v, j)) := by
    intro v
    have hz := norm_absNorm_cpow_neg_lt_one2 v hs
    have hAPowApply : ∀ k : ℕ, ∀ x, ((A v ^ k) x : V) = ρ (σ v ^ k) x := by
      intro k
      induction k with
      | zero => intro x; simp
      | succ k ih =>
        intro x
        rw [pow_succ', Module.End.mul_apply, hA v, ih, pow_succ', map_mul, Module.End.mul_apply]
    have hAn : A v ^ orderOf (σ v) = 1 := by
      ext x
      rw [hAPowApply, pow_orderOf_eq_one, map_one]
      rfl
    obtain ⟨w, hw, hWSpec⟩ := exp_trace_log_series_eq_inv_det (A v) (orderOf (σ v))
      (orderOf_pos (σ v)) hAn hz
    have hSequenceEq : (fun j : ℕ => artinLogTerm (representationTrace ρ) s (v, j)) = fun j : ℕ =>
        LinearMap.trace ℂ _ (A v ^ (j + 1)) * ((Ideal.absNorm v.asIdeal : ℂ) ^ (-s)) ^ (j + 1) /
          ((j : ℂ) + 1) := by
      funext j
      simp only [artinLogTerm]
      rw [averageFrobeniusValue_eq_invariant_trace ρ v (Q v) (hQ v) (hComap4 v) (σ v) (hσ v) (A v) (hA v) (j + 1) (by omega),
        show -(((j : ℂ) + 1) * s) = ((j + 1 : ℕ) : ℂ) * (-s) by push_cast; ring,
        Complex.cpow_nat_mul]
    rw [hSequenceEq, hw.tsum_eq, hWSpec, hA3 v]
  rw [show (fun v => (P v ((Ideal.absNorm v.asIdeal : ℂ) ^ (-s)))⁻¹) =
      fun v => Complex.exp (∑' j, artinLogTerm (representationTrace ρ) s (v, j)) from funext key]
  exact hasProd_exp_partial_tsum (artinLogTerm (representationTrace ρ) s) (summable_artinLogTerm (representationTrace ρ) hs)

end ZetaTheory.LocalFactors
