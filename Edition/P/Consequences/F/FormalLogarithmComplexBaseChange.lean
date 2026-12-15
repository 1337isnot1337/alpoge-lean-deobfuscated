/- Reading edition
Shows that formal logarithm equations survive coefficient maps and uses coefficient growth
bounds to establish convergence of the associated complex series near zero.
-/

module
public import P.Consequences.F.FormalWeierstrassLogsAndFrobeniusCriteria

public section

namespace ArithmeticResults

open PowerSeries

section Map

variable {A B : Type} [CommRing A] [CommRing B] (f : A →+* B)

private lemma constant_coeff_map (φ : A⟦X⟧) :
    constantCoeff (map f φ) = f (constantCoeff φ) := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply]

private lemma derivative_map2 (φ : A⟦X⟧) :
    derivative (map f φ) = map f (derivative φ) := by
  ext n
  simp [coeff_derivative, coeff_map]

private lemma formal_point_map2 (W : WeierstrassCurve A) {P : A⟦X⟧ × A⟦X⟧}
    (h : IsFormalWeierstrassPoint W P) : IsFormalWeierstrassPoint (W.map f) (map f P.1, map f P.2) := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨by simp [constant_coeff_map, h1], by simp [constant_coeff_map, h2], ?_⟩
  have := congrArg (map f) h3
  simpa [map_C] using this

private lemma map_formal_point_series (W : WeierstrassCurve A) (P : A⟦X⟧ × A⟦X⟧) :
    map f (formalDifferentialDenominator W P) = formalDifferentialDenominator (W.map f) (map f P.1, map f P.2) := by
  have h2 : map f (2 : A⟦X⟧) = 2 := map_ofNat _ 2
  have h3 : map f (3 : A⟦X⟧) = 3 := map_ofNat _ 3
  simp [formalDifferentialDenominator, map_C, h2, h3]

private lemma formal_log_equation_map (W : WeierstrassCurve A) {P : A⟦X⟧ × A⟦X⟧} {φ : A⟦X⟧}
    (h : IsFormalPointLog W P φ) : IsFormalPointLog (W.map f) (map f P.1, map f P.2) (map f φ) := by
  obtain ⟨h1, h2⟩ := h
  refine ⟨by rw [constant_coeff_map, h1, map_zero], ?_⟩
  have := congrArg (map f) h2
  rw [map_mul, ← derivative_map2, ← derivative_map2, map_formal_point_series] at this
  exact this

end Map

private lemma map_int_rat_complex (ψ : ℤ⟦X⟧) :
    map (Rat.castHom ℂ) (map (Int.castRingHom ℚ) ψ) = map (Int.castRingHom ℂ) ψ := by
  ext n
  simp [coeff_map]

private lemma norm_coeff_div_index_le {a : ℕ → ℤ} (ha : satisfiesDivisorSqrtBound a) (n : ℕ) :
    ‖(a n : ℂ) / n‖ ≤ n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn' : (0 : ℝ) < n := by linarith
  rw [norm_div, Complex.norm_natCast, div_le_iff₀ hn']
  have hcard : (n.divisors.card : ℝ) ≤ n := by exact_mod_cast Nat.card_divisors_le_self n
  have hSqrtLe : √(n : ℝ) ≤ n := (Real.sqrt_le_left hn'.le).2 (by nlinarith)
  calc ‖(a n : ℂ)‖ = |(a n : ℝ)| := Complex.norm_intCast (a n)
    _ ≤ n.divisors.card * √(n : ℝ) := ha n
    _ ≤ n * n := mul_le_mul hcard hSqrtLe (Real.sqrt_nonneg _) hn'.le

private lemma eventually_has_sum_log_series {a : ℕ → ℤ} (ha : satisfiesDivisorSqrtBound a) :
    ∀ᶠ q in nhds (0 : ℂ), HasSum (fun n : ℕ ↦ coeff n (map (Rat.castHom ℂ)
      (PowerSeries.mk fun n ↦ (a n : ℚ) / n)) * q ^ n) (eichlerQSeries a q) := by
  filter_upwards [Metric.ball_mem_nhds (0 : ℂ) one_pos] with q hq
  have hq' : ‖(‖q‖ : ℝ)‖ < 1 := by simpa using hq
  have hs : Summable (fun n : ℕ ↦ (a n : ℂ) / n * q ^ n) :=
    Summable.of_norm_bounded (g := fun n : ℕ ↦ (n : ℝ) ^ 1 * ‖q‖ ^ n)
      (summable_pow_mul_geometric_of_norm_lt_one 1 hq') fun n ↦ by
        rw [norm_mul, norm_pow, pow_one]
        exact mul_le_mul_of_nonneg_right (norm_coeff_div_index_le ha n) (by positivity)
  have hc : (fun n : ℕ ↦ coeff n (map (Rat.castHom ℂ)
      (PowerSeries.mk fun n ↦ (a n : ℚ) / n)) * q ^ n) = fun n ↦ (a n : ℂ) / n * q ^ n := by
    ext n
    simp [coeff_map]
  rw [hc, eichlerQSeries]
  exact hs.hasSum

theorem formal_log_series_of_modular_data : FormalLogAndAnalyticAssembly := by
  intro hFormalLog hIntegralScale hHeightAux23 hSpec9 hUniqueness hModular W L a hW15 hL ha
  have hPhiNonneg : constantCoeff (PowerSeries.mk fun n ↦ (a n : ℚ) / n) = 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_mk]
    simp
  obtain ⟨P, hP, hLogPrimeLe⟩ := hFormalLog W _ hPhiNonneg (hIntegralScale W a ha)
  have hPc := formal_point_map2 (Int.castRingHom ℂ) W hP
  have hLogComplex := formal_log_equation_map (Rat.castHom ℂ) _ hLogPrimeLe
  rw [WeierstrassCurve.map_map, map_int_rat_complex, map_int_rat_complex,
    show (Rat.castHom ℂ).comp (Int.castRingHom ℚ) = Int.castRingHom ℂ from
      RingHom.ext_int _ _] at hLogComplex
  obtain ⟨Q, hQ, hLogTheta, hHasSum2⟩ :=
    hHeightAux23 _ L hL _ (eichlerQSeries a) hLogComplex.1 (eventually_has_sum_log_series (hModular W a ha))
  have hTriangle := ((hSpec9 ℂ _).2 Q _ _ _ hQ hPc hLogTheta hLogComplex)
  have hQLower : Q.1 = map (Int.castRingHom ℂ) P.1 := by
    ext n
    exact ((hTriangle (n + 1)).1.mpr fun _ _ ↦ rfl) n (Nat.lt_succ_self n)
  have hQ' : IsFormalWeierstrassPoint (W.map (Int.castRingHom ℂ)) (map (Int.castRingHom ℂ) P.1, Q.2) := by
    rw [← hQLower]
    exact hQ
  have hQBound : Q.2 = map (Int.castRingHom ℂ) P.2 :=
    (hUniqueness ℂ _ _ hPc.1).unique hQ' hPc
  refine ⟨fun n ↦ coeff n P.2, ?_⟩
  filter_upwards [hHasSum2] with q hq
  rw [hQBound] at hq
  simpa [coeff_map] using hq

end ArithmeticResults
