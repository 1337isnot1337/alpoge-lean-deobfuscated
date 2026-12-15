/- Reading edition
Shows that for a one-dimensional Galois character matching a Hecke character at finite
primes, the exponential of its Artin logarithmic series equals the Hecke L-series when Re
s > 1.
-/

module

public import P.Zeta.A.ArtinLogSeriesData
public import P.Zeta.A.ArtinLogSeriesAnalyticBounds
public import P.Zeta.F.FrobeniusPairsAndHeckeCharacterAverages
public import P.Zeta.H.HeckeLSeriesEulerProduct

@[expose] public section

namespace ZetaTheory.LocalFactors

open NumberField IsDedekindDomain

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

theorem exp_artinLogSeries_eq_heckeLSeries [IsGalois K L] (ψ : Gal(L/K) →* ℂˣ) (c : HeckeCharacter K)
    (hc : matchesAtFinitePrimes ψ c) {s : ℂ} (hs : 1 < s.re) :
    Complex.exp (artinLogSeries (fun g => (ψ g : ℂ)) s) = c.lFunction s := by
  have hS := summable_artinLogTerm (fun g : Gal(L/K) => (ψ g : ℂ)) hs
  have hLocalTsumEq : ∀ v : HeightOneSpectrum (𝓞 K),
      ∑' j : ℕ, artinLogTerm (fun g : Gal(L/K) => (ψ g : ℂ)) s (v, j) =
        -Complex.log (1 - HeckeEulerProduct.heckeTermHom c s v.asIdeal) := by
    intro v
    refine Eq.trans ?_ (HeckeEulerProduct.hasSum_pow_div_neg_log_one_sub
      (HeckeEulerProduct.norm_heckeTermHom_prime_lt_one c hs v.isPrime v.ne_bot)).tsum_eq
    refine tsum_congr fun j => ?_
    have he : -(((j : ℂ) + 1) * s) = ((j + 1 : ℕ) : ℂ) * (-s) := by
      push_cast
      ring
    rw [artinLogTerm, average_frob_eq_hecke_char_pow ψ c hc v (j + 1) (by omega), HeckeEulerProduct.heckeTermHom_apply,
      mul_pow, he, Complex.cpow_nat_mul]
  let e : HeightOneSpectrum (𝓞 K) ≃ {P : Ideal (𝓞 K) // P.IsPrime ∧ P ≠ ⊥} :=
    { toFun := fun v => ⟨v.asIdeal, v.isPrime, v.ne_bot⟩
      invFun := fun P => ⟨P.1, P.2.1, P.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [artinLogSeries, hS.tsum_prod' (fun v => hS.prod_factor v), tsum_congr hLocalTsumEq,
    ← HeckeEulerProduct.hecke_lSeries_eulerProduct c hs,
    ← e.tsum_eq (fun P => -Complex.log (1 - HeckeEulerProduct.heckeTermHom c s P.1))]
  rfl

end ZetaTheory.LocalFactors
