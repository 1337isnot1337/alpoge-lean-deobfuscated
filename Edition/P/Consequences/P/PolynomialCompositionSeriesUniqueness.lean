/- Reading edition
Shows Taylor series commute with polynomial composition and that a polynomial of degree
below μ vanishes when Uᵘ divides its evaluation, yielding uniqueness of a series matching
truncated compositions.
-/

module
public import P.Consequences.A.AdaptedLiftAnalyticReductions

@[expose] public section

namespace ArithmeticResults

open PowerSeries Filter Topology

private theorem coeff_taylorSeries (f : ℂ → ℂ) (n : ℕ) :
    coeff n (taylorSeries2 f) = iteratedDeriv n f 0 / n.factorial := by
  simp [taylorSeries2, coeff_mk]

private theorem taylorSeries_congr {f g : ℂ → ℂ} (h : f =ᶠ[𝓝 0] g) :
    taylorSeries2 f = taylorSeries2 g := by
  ext n
  rw [coeff_taylorSeries, coeff_taylorSeries, h.iteratedDeriv_eq n]

private theorem taylorSeries_add {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) :
    taylorSeries2 (fun s ↦ f s + g s) = taylorSeries2 f + taylorSeries2 g := by
  ext n
  rw [map_add, coeff_taylorSeries, coeff_taylorSeries, coeff_taylorSeries,
    iteratedDeriv_fun_add hf.contDiffAt hg.contDiffAt, add_div]

private theorem taylor_series_sub {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) :
    taylorSeries2 (fun s ↦ f s - g s) = taylorSeries2 f - taylorSeries2 g := by
  ext n
  rw [map_sub, coeff_taylorSeries, coeff_taylorSeries, coeff_taylorSeries,
    iteratedDeriv_fun_sub hf.contDiffAt hg.contDiffAt, sub_div]

private theorem taylorSeries_mul {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) :
    taylorSeries2 (fun s ↦ f s * g s) = taylorSeries2 f * taylorSeries2 g := by
  ext n
  rw [coeff_taylorSeries, iteratedDeriv_fun_mul hf.contDiffAt hg.contDiffAt, coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_div]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [coeff_taylorSeries, coeff_taylorSeries]
  have hi' : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have h : ((n.choose i : ℕ) : ℂ) * (i.factorial : ℂ) * ((n - i).factorial : ℂ) =
      (n.factorial : ℂ) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hi'
  have h1 : (i.factorial : ℂ) ≠ 0 := by exact_mod_cast i.factorial_ne_zero
  have h2 : ((n - i).factorial : ℂ) ≠ 0 := by exact_mod_cast (n - i).factorial_ne_zero
  have h3 : ((n.choose i : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hi').ne'
  rw [← h]
  field_simp

private theorem taylor_series_const (c : ℂ) : taylorSeries2 (fun _ ↦ c) = C c := by
  ext n
  rw [coeff_taylorSeries, iteratedDeriv_const, coeff_C]
  split_ifs with h
  · simp [h]
  · simp

private theorem eventually_zero_of_taylor_series_eq_zero {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0)
    (h : taylorSeries2 f = 0) : f =ᶠ[𝓝 0] 0 := by
  obtain ⟨r, hr, hfr⟩ := hf.exists_ball_analyticOnNhd
  have hd : DifferentiableOn ℂ f (Metric.ball 0 r) := hfr.differentiableOn
  have hz : ∀ n, iteratedDeriv n f 0 = 0 := fun n ↦ by
    have := congrArg (coeff n) h
    rw [coeff_taylorSeries, map_zero, div_eq_zero_iff] at this
    exact this.resolve_right (by exact_mod_cast n.factorial_ne_zero)
  filter_upwards [Metric.ball_mem_nhds 0 hr] with z hz'
  rw [← Complex.taylorSeries_eq_on_ball' hz' hd]
  simp [hz]

private theorem taylor_series_pow {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (n : ℕ) :
    taylorSeries2 (fun s ↦ f s ^ n) = taylorSeries2 f ^ n := by
  induction n with
  | zero => simpa using taylor_series_const 1
  | succ n ih =>
    simp only [pow_succ]
    rw [taylorSeries_mul (by fun_prop) hf, ih]

private theorem taylor_series_id : taylorSeries2 (fun s ↦ s) = X := by
  ext n
  rw [coeff_taylorSeries, iteratedDeriv_fun_id_zero, coeff_X]
  split_ifs with h
  · simp [h]
  · simp


private theorem analytic_and_taylor_polynomial_comp {u : ℂ → ℂ} (hu : AnalyticAt ℂ u 0)
    (Q : Polynomial ℂ) :
    AnalyticAt ℂ (fun t ↦ Q.eval (u t)) 0 ∧
      taylorSeries2 (fun t ↦ Q.eval (u t)) = Polynomial.aeval (taylorSeries2 u) Q := by
  induction Q using Polynomial.induction_on' with
  | add P Q hP hQ =>
    simp only [Polynomial.eval_add, map_add]
    exact ⟨hP.1.add hQ.1, by rw [taylorSeries_add hP.1 hQ.1, hP.2, hQ.2]⟩
  | monomial k a =>
    simp only [Polynomial.eval_monomial, Polynomial.aeval_monomial, PowerSeries.algebraMap_eq]
    have hk : AnalyticAt ℂ (fun t ↦ u t ^ k) 0 := hu.pow k
    refine ⟨analyticAt_const.mul hk, ?_⟩
    rw [taylorSeries_mul (f := fun _ ↦ a) analyticAt_const hk, taylor_series_const,
      taylor_series_pow hu]

private theorem coeff_aeval_X (P : Polynomial ℂ) (n : ℕ) :
    coeff n (Polynomial.aeval (X : ℂ⟦X⟧) P) = P.coeff n := by
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ => rw [map_add, map_add, hP, hQ, Polynomial.coeff_add]
  | monomial k a =>
    rw [Polynomial.aeval_monomial, Polynomial.coeff_monomial, PowerSeries.algebraMap_eq,
      coeff_C_mul_X_pow]
    split_ifs <;> simp_all

private theorem exists_polynomial_remainder_decomp {ψ : ℂ → ℂ} (hψ : AnalyticAt ℂ ψ 0) (μ : ℕ) :
    ∃ (P : Polynomial ℂ) (h : ℂ → ℂ), (∀ n, μ ≤ n → P.coeff n = 0) ∧ AnalyticAt ℂ h 0 ∧
      ∀ w, ψ w = P.eval w + w ^ μ * h w := by
  induction μ with
  | zero => exact ⟨0, ψ, fun n _ ↦ by simp, hψ, fun w ↦ by simp⟩
  | succ μ ih =>
    obtain ⟨P, h, hP, hh, hPsiZero⟩ := ih
    obtain ⟨q, hq⟩ := hh
    refine ⟨P + Polynomial.C (h 0) * Polynomial.X ^ μ, dslope h 0, fun n hn ↦ ?_,
      ⟨_, hq.has_fpower_series_dslope_fslope⟩, fun w ↦ ?_⟩
    · rw [Polynomial.coeff_add, hP n (by omega), Polynomial.coeff_C_mul_X_pow]
      simp [show n ≠ μ by omega]
    · have hd := sub_smul_dslope h 0 w
      rw [sub_zero, smul_eq_mul] at hd
      rw [hPsiZero w, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X, pow_succ]
      linear_combination (-(w ^ μ)) * hd

private theorem constantCoeff_aeval_eq_coeff_zero {U : ℂ⟦X⟧} (hU : constantCoeff U = 0) (Q : Polynomial ℂ) :
    constantCoeff (Polynomial.aeval U Q) = Q.coeff 0 := by
  induction Q using Polynomial.induction_on' with
  | add P Q hP hQ => rw [map_add, map_add, hP, hQ, Polynomial.coeff_add]
  | monomial k a =>
    rw [Polynomial.aeval_monomial, map_mul, map_pow, hU, Polynomial.coeff_monomial,
      PowerSeries.algebraMap_eq, constantCoeff_C]
    rcases k with _ | k <;> simp

private theorem polynomial_eq_zero_of_pow_dvd_aeval {U : ℂ⟦X⟧} (hU : U ≠ 0) (hConstZero5 : constantCoeff U = 0)
    {D : Polynomial ℂ} {μ : ℕ} (hD : ∀ n, μ ≤ n → D.coeff n = 0)
    (hdvd : U ^ μ ∣ Polynomial.aeval U D) : D = 0 := by
  by_contra hNonzero
  set k := D.natTrailingDegree
  have hk : D.coeff k ≠ 0 := by
    rw [← Polynomial.trailingCoeff]
    exact mt Polynomial.trailingCoeff_eq_zero.mp hNonzero
  have hkLtMu : k < μ := by
    by_contra h
    exact hk (hD k (by omega))
  obtain ⟨D', hD'⟩ : Polynomial.X ^ k ∣ D := Polynomial.X_pow_dvd_iff.mpr fun d hd ↦
    Polynomial.coeff_eq_zero_of_lt_natTrailingDegree hd
  have h0 : D'.coeff 0 ≠ 0 := by
    have := Polynomial.coeff_X_pow_mul D' k 0
    rw [zero_add, ← hD'] at this
    rwa [← this]
  obtain ⟨w, hw⟩ := hdvd
  rw [hD', map_mul, map_pow, Polynomial.aeval_X,
    show μ = k + (μ - k) by omega, pow_add, mul_assoc] at hw
  have hw' := mul_left_cancel₀ (pow_ne_zero k hU) hw
  have := congrArg constantCoeff hw'
  rw [constantCoeff_aeval_eq_coeff_zero hConstZero5, map_mul, map_pow, hConstZero5, zero_pow (by omega), zero_mul] at this
  exact h0 this

theorem inversion_series_unique : SeriesCompositionUniqueness := by
  intro j₀ F G ψ φ hF hG hψ hPsiAux hGAux hPsiCompat2 hφ
  set u : ℂ → ℂ := fun t ↦ G t - j₀ with huDef
  have hu : AnalyticAt ℂ u 0 := hG.sub analyticAt_const
  have hU : taylorSeries2 u = taylorSeries2 G - C j₀ := by
    rw [huDef, taylor_series_sub hG analyticAt_const, taylor_series_const]
  have hConstZero5 : constantCoeff (taylorSeries2 u) = 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_taylorSeries]
    simp [huDef, hPsiAux]
  have hUne : taylorSeries2 u ≠ 0 := by
    intro h
    have hz := eventually_zero_of_taylor_series_eq_zero hu h
    obtain ⟨t, ht, ht'⟩ := ((hz.filter_mono nhdsWithin_le_nhds).and hGAux).exists
    exact ht' (sub_eq_zero.mp ht)
  have hu0 : u 0 = 0 := by simp [huDef, hPsiAux]
  have key : ∀ μ, trunc μ (taylorSeries2 ψ) = trunc μ φ := by
    intro μ
    obtain ⟨P, h, hP, hh, hPsiZero⟩ := exists_polynomial_remainder_decomp hψ μ
    have hCompAnalytic : AnalyticAt ℂ (fun t ↦ h (u t)) 0 := by
      rw [← hu0] at hh
      exact hh.comp hu
    have hTaylorCompP := analytic_and_taylor_polynomial_comp hu P
    have hTaylorIdP := analytic_and_taylor_polynomial_comp (u := fun s ↦ s) analyticAt_id P
    have hAnalyticId := analytic_and_taylor_polynomial_comp (u := fun s ↦ s) analyticAt_id
      (Polynomial.X ^ μ)
    simp only [Polynomial.eval_pow, Polynomial.eval_X, map_pow, Polynomial.aeval_X,
      taylor_series_id] at hAnalyticId
    rw [taylor_series_id] at hTaylorIdP
    have hPowAnalytic : AnalyticAt ℂ (fun t ↦ u t ^ μ) 0 := hu.pow μ
    have hTaylorTruncEq : trunc μ (taylorSeries2 ψ) = P := by
      have hs : taylorSeries2 ψ = Polynomial.aeval (X : ℂ⟦X⟧) P + X ^ μ * taylorSeries2 h := by
        have hPsiExpansion : ψ = fun w ↦ P.eval w + w ^ μ * h w := funext hPsiZero
        rw [hPsiExpansion, taylorSeries_add (f := fun w ↦ P.eval w) (g := fun w ↦ w ^ μ * h w) hTaylorIdP.1
          (hAnalyticId.1.mul hh), taylorSeries_mul (f := fun w ↦ w ^ μ) hAnalyticId.1 hh, hTaylorIdP.2,
          hAnalyticId.2]
      ext n
      rw [coeff_trunc, hs]
      split_ifs with hn
      · rw [map_add, coeff_aeval_X, coeff_X_pow_mul']
        simp [show ¬ μ ≤ n by omega]
      · exact (hP n (by omega)).symm
    have hcomp : taylorSeries2 F - C j₀ - Polynomial.aeval (taylorSeries2 u) P =
        taylorSeries2 u ^ μ * taylorSeries2 (fun t ↦ h (u t)) := by
      have hFEventuallyEq : F =ᶠ[𝓝 0] fun t ↦ j₀ + (P.eval (u t) + u t ^ μ * h (u t)) := by
        filter_upwards [hPsiCompat2] with t ht
        rw [ht, hPsiZero]
      have hTaylorCompPow := analytic_and_taylor_polynomial_comp hu (Polynomial.X ^ μ)
      simp only [Polynomial.eval_pow, Polynomial.eval_X, map_pow, Polynomial.aeval_X] at hTaylorCompPow
      rw [taylorSeries_congr hFEventuallyEq,
        taylorSeries_add (f := fun _ ↦ j₀) (g := fun t ↦ P.eval (u t) + u t ^ μ * h (u t))
          analyticAt_const (hTaylorCompP.1.add (hPowAnalytic.mul hCompAnalytic)),
        taylorSeries_add (f := fun t ↦ P.eval (u t)) (g := fun t ↦ u t ^ μ * h (u t)) hTaylorCompP.1
          (hPowAnalytic.mul hCompAnalytic),
        taylorSeries_mul (f := fun t ↦ u t ^ μ) hPowAnalytic hCompAnalytic, taylor_series_const,
        hTaylorCompP.2, hTaylorCompPow.2]
      ring
    obtain ⟨g, hg⟩ := hφ μ
    rw [← hU] at hg
    have hD : taylorSeries2 u ^ μ ∣
        Polynomial.aeval (taylorSeries2 u) (trunc μ (taylorSeries2 ψ) - trunc μ φ) := by
      refine ⟨g - taylorSeries2 (fun t ↦ h (u t)), ?_⟩
      rw [hTaylorTruncEq, map_sub, mul_sub, ← hg, ← hcomp]
      ring
    have hz := polynomial_eq_zero_of_pow_dvd_aeval hUne hConstZero5 (D := trunc μ (taylorSeries2 ψ) - trunc μ φ)
      (μ := μ) (fun n hn ↦ by
        rw [Polynomial.coeff_sub, coeff_trunc, coeff_trunc]
        simp [show ¬ n < μ by omega]) hD
    exact sub_eq_zero.mp hz
  ext n
  have hn := congrArg (fun P : Polynomial ℂ ↦ P.coeff n) (key (n + 1))
  simp only [coeff_trunc, Nat.lt_add_one, ↓reduceIte] at hn
  exact hn.symm

end ArithmeticResults
