/- Reading edition
Separates unramified from ramified primes in the logarithmic series and, assuming a Hecke
realization hypothesis, writes induced-character Frobenius sums as a negative log
derivative plus a bounded nonvanishing correction.
-/

module

public import P.Zeta.A.ArtinLogSeriesData
public import P.Zeta.A.ArtinLogSeriesAnalyticBounds
public import P.Zeta.F.FrobeniusPairsAndHeckeCharacterAverages
public import P.Zeta.U.UnramifiedFrobeniusShareAverageIdentity
public import P.Zeta.F.FiniteEulerProductAnalyticProperties
public import P.Zeta.I.InducedFrobeniusSeriesOverRationals
public import P.Zeta.I.InducedCharacterFromFixedField
public import P.Zeta.R.RationalPrimeNormsAndDiscriminantFiniteness
public import P.Zeta.F.FrobeniusShareSeriesBounds
public import P.Zeta.F.FrobeniusShareConjugationInvariance

@[expose] public section

namespace ZetaTheory.LocalFactors

open NumberField IsDedekindDomain

open scoped Classical

variable {M : Type} [Field M] [NumberField M] [IsGalois ℚ M]

namespace CharacterMap

theorem hasSum_unramified_log_terms (φ : Gal(M/ℚ) → ℂ) {s : ℂ} (hs : 1 < s.re) :
    HasSum (fun vj : HeightOneSpectrum (𝓞 ℚ) × ℕ =>
      if ¬ ((Ideal.absNorm vj.1.asIdeal : ℕ) : ℤ) ∣ discr M then
        averageFrobeniusValue (K := ℚ) φ vj.1 (vj.2 + 1) * Complex.log (Ideal.absNorm vj.1.asIdeal : ℂ) *
          (Ideal.absNorm vj.1.asIdeal : ℂ) ^ (-(((vj.2 : ℂ) + 1) * s))
      else 0) (∑ σ, φ σ * frobeniusLogSeries σ s) := by
  set F : ℕ × ℕ → ℂ := fun pj => ∑ σ, φ σ * frobeniusPowerTerm (ZeroEstimates.frobeniusShare M) σ s pj with hFDef
  have hF : HasSum F (∑ σ, φ σ * frobeniusLogSeries σ s) :=
    hasSum_sum fun σ _ => (summable_frobeniusPowerTerm σ hs).hasSum.mul_left (φ σ)
  set e : HeightOneSpectrum (𝓞 ℚ) × ℕ → ℕ × ℕ :=
    fun vj => (Ideal.absNorm vj.1.asIdeal, vj.2 + 1) with heDef
  have he : Function.Injective e := by
    rintro ⟨v, j⟩ ⟨w, k⟩ h
    simp only [heDef, Prod.mk.injEq] at h
    exact Prod.ext (abs_norm_injective_rat h.1) (by simpa using h.2)
  have hFZeroOutsideRange : ∀ x ∉ Set.range e, F x = 0 := by
    rintro ⟨p, j⟩ hx
    have hnot : ¬ (p.Prime ∧ 1 ≤ j) := by
      rintro ⟨hp, hj⟩
      obtain ⟨v, hvEq⟩ := exists_rat_prime_absNorm_eq hp
      exact hx ⟨(v, j - 1), Prod.ext hvEq (by simp only [heDef]; omega)⟩
    simp only [hFDef, frobeniusPowerTerm, hnot, if_false, mul_zero, Finset.sum_const_zero]
  have h2 := (he.hasSum_iff hFZeroOutsideRange).mpr hF
  convert h2 using 1
  funext ⟨v, j⟩
  have hp := abs_norm_prime_rat v
  simp only [Function.comp, hFDef, heDef, frobeniusPowerTerm, hp, true_and, le_add_iff_nonneg_left,
    zero_le, if_true]
  push_cast
  simp only [Finset.sum_filter, Finset.mul_sum, Finset.sum_mul, mul_ite, ite_mul, mul_zero,
    zero_mul]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true]
  by_cases hd : ((Ideal.absNorm v.asIdeal : ℕ) : ℤ) ∣ discr M
  · simp [hd, ZeroEstimates.frobeniusShare]
  · rw [if_pos hd, ← sum_frobeniusShare_mul_eq_average φ v hd (j + 1) (by omega), Finset.sum_mul,
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun c _ => ?_
    ring

theorem exists_ramified_correction_factor (hR : galoisCharacterRealization) (H : Subgroup Gal(M/ℚ)) (ψ : H →* ℂˣ) :
    ∃ E : ℂ → ℂ, Differentiable ℂ E ∧ (∀ s : ℂ, 0 < s.re → E s ≠ 0) ∧
      (∃ C : ℝ, ∀ s : ℂ, 0 ≤ s.re → ‖E s‖ ≤ C) ∧
      (∃ c : ℝ, 0 < c ∧ ∀ s : ℂ, 2 ≤ s.re → c ≤ ‖E s‖) ∧
      ∀ s : ℂ, 1 < s.re → HasSum (fun vj : HeightOneSpectrum (𝓞 ℚ) × ℕ =>
        if ((Ideal.absNorm vj.1.asIdeal : ℕ) : ℤ) ∣ discr M then
          averageFrobeniusValue (K := ℚ) (inducedCharacter H ψ) vj.1 (vj.2 + 1) *
            Complex.log (Ideal.absNorm vj.1.asIdeal : ℂ) *
            (Ideal.absNorm vj.1.asIdeal : ℂ) ^ (-(((vj.2 : ℂ) + 1) * s))
        else 0) (deriv E s / E s) := by
  obtain ⟨c, hc, -⟩ := hR (IntermediateField.fixedField H) M (transportedCharacter H ψ)
  have hrc : matchesAtFinitePrimes (transportedCharacter H ψ) c := hc
  set B : Set (HeightOneSpectrum (𝓞 ℚ)) :=
    {v | ((Ideal.absNorm v.asIdeal : ℕ) : ℤ) ∣ discr M} with hBDef
  have hB : B.Finite := finite_rat_primes_dvd_discr M
  set T := (finite_primes_above5 (K := IntermediateField.fixedField H) hB).toFinset with hT
  have hN : ∀ w ∈ T, 2 ≤ Ideal.absNorm w.asIdeal := fun w _ => two_le_place_absNorm w
  have ha : ∀ w ∈ T, ‖c.toFun w.asIdeal‖ ≤ 1 := fun w _ => c.norm_le_one _
  set E₀ := finiteEulerProd T (fun w => Ideal.absNorm w.asIdeal) (fun w => c.toFun w.asIdeal) with hEZero
  refine ⟨E₀, finiteEulerProd_differentiable _ _ _ hN, fun s hs => finiteEulerProd_ne_zero _ _ _ hN ha hs,
    finiteEulerProd_bounded_re_nonneg _ _ _ hN ha, finiteEulerProd_lower_bound_re_ge_two _ _ _ hN ha, fun s hs => ?_⟩
  have h1 := hasSum_logDeriv_finiteEulerProd T (fun w => Ideal.absNorm w.asIdeal)
    (fun w => c.toFun w.asIdeal) hN ha (s := s) (by linarith)
  rw [inducedCharacter_eq_inducedFunction_pullback H ψ]
  convert hasSum_frob_dirichlet_over_rat (fun g => (transportedCharacter H ψ g : ℂ)) B (s := s)
    (t := deriv E₀ s / E₀ s) ?_ using 1
  · funext vj
    by_cases h : ((Ideal.absNorm vj.1.asIdeal : ℕ) : ℤ) ∣ discr M
    · have h' : vj.1 ∈ B := h
      rw [if_pos h, if_pos h']
    · have h' : vj.1 ∉ B := h
      rw [if_neg h, if_neg h']
  have hinj : Function.Injective
      (fun pj2 : T × ℕ => ((pj2.1 : HeightOneSpectrum (𝓞 (IntermediateField.fixedField H))), pj2.2)) := by
    rintro ⟨⟨w, hw⟩, j⟩ ⟨⟨w', hw'⟩, j'⟩ h
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rfl
  refine (hinj.hasSum_iff ?_).mp ?_
  · rintro ⟨w, j⟩ hx
    rw [if_neg]
    intro hw
    exact hx ⟨(⟨w, (Set.Finite.mem_toFinset _).mpr hw⟩, j), rfl⟩
  · convert h1 using 1
    funext ⟨⟨w, hw⟩, j⟩
    have hw' : ∃ v ∈ B, Ideal.comap (algebraMap (𝓞 ℚ) (𝓞 (IntermediateField.fixedField H)))
        w.asIdeal = v.asIdeal := by
      have hw₁ := hw
      rw [hT, Set.Finite.mem_toFinset] at hw₁
      exact hw₁
    simp only [Function.comp]
    rw [if_pos hw', average_frob_eq_hecke_char_pow _ c hrc w (j + 1) (by omega)]

end CharacterMap

open CharacterMap in
theorem frobenius_series_logDeriv_identity (hR : galoisCharacterRealization) (H : Subgroup Gal(M/ℚ)) (ψ : H →* ℂˣ) :
    ∃ E : ℂ → ℂ, Differentiable ℂ E ∧ (∀ s : ℂ, 0 < s.re → E s ≠ 0) ∧
      (∃ C : ℝ, ∀ s : ℂ, 0 ≤ s.re → ‖E s‖ ≤ C) ∧
      (∃ c : ℝ, 0 < c ∧ ∀ s : ℂ, 2 ≤ s.re → c ≤ ‖E s‖) ∧
      ∀ s : ℂ, 1 < s.re → ∑ σ, inducedCharacter H ψ σ * frobeniusLogSeries σ s =
        -deriv (artinLogSeries (inducedCharacter H ψ)) s - deriv E s / E s := by
  obtain ⟨E, hE, hENonneg, hEstimateAux, hELocal, hSpecialized⟩ := exists_ramified_correction_factor hR H ψ
  refine ⟨E, hE, hENonneg, hEstimateAux, hELocal, fun s hs => ?_⟩
  have hsum := (hasSum_unramified_log_terms (inducedCharacter H ψ) hs).add (hSpecialized s hs)
  have hHasSum : HasSum (fun vj : HeightOneSpectrum (𝓞 ℚ) × ℕ =>
      averageFrobeniusValue (K := ℚ) (inducedCharacter H ψ) vj.1 (vj.2 + 1) * Complex.log (Ideal.absNorm vj.1.asIdeal : ℂ) *
        (Ideal.absNorm vj.1.asIdeal : ℂ) ^ (-(((vj.2 : ℂ) + 1) * s)))
      (∑ σ, inducedCharacter H ψ σ * frobeniusLogSeries σ s + deriv E s / E s) := by
    convert hsum using 1
    funext vj
    by_cases h : ((Ideal.absNorm vj.1.asIdeal : ℕ) : ℤ) ∣ discr M <;> simp [h]
  rw [(hasDerivAt_artinLogSeries (inducedCharacter H ψ) hs).deriv, hHasSum.tsum_eq]
  ring

theorem frobeniusLogSeries_conj_invariant (σ τ : Gal(M/ℚ)) (s : ℂ) :
    frobeniusLogSeries (τ * σ * τ⁻¹) s = frobeniusLogSeries σ s := by
  unfold frobeniusLogSeries
  congr 1
  funext pj
  unfold frobeniusPowerTerm
  split_ifs with h
  · congr 3
    refine Finset.sum_bij' (fun c _ => τ⁻¹ * c * τ) (fun c _ => τ * c * τ⁻¹)
      (fun c hc => ?_) (fun c hc => ?_) (fun c _ => by group) (fun c _ => by group)
      (fun c _ => ?_)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
      have hConjPow : (τ⁻¹ * c * τ) ^ pj.2 = τ⁻¹ * c ^ pj.2 * τ := by
        simpa using conj_pow (a := τ⁻¹) (b := c) (i := pj.2)
      rw [hConjPow, hc]
      group
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
      rw [conj_pow, hc]
    · rw [← CharacterMap.frobeniusShare_conj (τ⁻¹ * c * τ) τ]
      congr 1
      group
  · rfl

end ZetaTheory.LocalFactors
