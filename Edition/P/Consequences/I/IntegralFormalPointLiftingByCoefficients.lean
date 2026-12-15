/- Reading edition
Constructs an integral formal point for a rational series satisfying local denominator
conditions by successively correcting coefficients and proving that earlier coefficients
stabilize.
-/

module
public import P.Consequences.F.FormalWeierstrassLogsAndFrobeniusCriteria

namespace ArithmeticResults

open StatementData PowerSeries WeierstrassCurve

private lemma formal_point_map {A B : Type} [CommRing A] [CommRing B] (f : A →+* B)
    {W : WeierstrassCurve A} {P : A⟦X⟧ × A⟦X⟧} (hP : IsFormalWeierstrassPoint W P) :
    IsFormalWeierstrassPoint (W.map f) (P.1.map f, P.2.map f) := by
  obtain ⟨h1, h2, h3⟩ := hP
  refine ⟨?_, ?_, ?_⟩
  · rw [← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply, h1,
      map_zero]
  · rw [← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply, h2,
      map_zero]
  · have h := congrArg (PowerSeries.map f) h3
    simp only [map_add, map_mul, map_pow, PowerSeries.map_C] at h
    simpa using h

private lemma exists_formal_point_with_series (hU : FormalSecondCoordinateUnique) (hT : FormalLogUniquenessAndCoefficients)
    (W : WeierstrassCurve ℤ) {t : ℤ⟦X⟧} (ht : constantCoeff t = 0) :
    ∃ P ψ, P.1 = t ∧ IsIntegralPointWithRationalLog W P ψ := by
  obtain ⟨w, hw, -⟩ := hU ℤ W t ht
  obtain ⟨ψ, hψ, -⟩ := (hT ℚ (W.map (Int.castRingHom ℚ))).1 _ (formal_point_map _ hw)
  exact ⟨(t, w), ψ, rfl, hw, hψ⟩

private lemma formal_series_coeff_comparison (hT : FormalLogUniquenessAndCoefficients) {W : WeierstrassCurve ℤ}
    {P Q : ℤ⟦X⟧ × ℤ⟦X⟧} {φ ψ : ℚ⟦X⟧} (hP : IsIntegralPointWithRationalLog W P φ) (hQ : IsIntegralPointWithRationalLog W Q ψ)
    {n : ℕ} (h : ∀ j < n, coeff j P.1 = coeff j Q.1) :
    (∀ j < n, coeff j φ = coeff j ψ) ∧
      ((coeff n P.1 - coeff n Q.1 : ℤ) : ℚ) = coeff n φ - coeff n ψ := by
  have h' : ∀ j < n, coeff j (P.1.map (Int.castRingHom ℚ)) =
      coeff j (Q.1.map (Int.castRingHom ℚ)) := by
    intro j hj
    rw [coeff_map, coeff_map, h j hj]
  obtain ⟨h1, h2⟩ := (hT ℚ (W.map (Int.castRingHom ℚ))).2 _ _ φ ψ
    (formal_point_map _ hP.1) (formal_point_map _ hQ.1) hP.2 hQ.2 n
  refine ⟨h1.1 h', ?_⟩
  rw [← h2 h', coeff_map, coeff_map]
  push_cast
  rfl

private noncomputable def localCoeffCorrection (W : WeierstrassCurve ℤ) (χ : ℚ⟦X⟧) (p n : ℕ) : ℚ :=
  (p * coeff n χ - (if p ∣ n then primeTrace W p * coeff (n / p) χ else 0) +
    (if p ^ 2 ∣ n then goodReductionIndicator W p * coeff (n / p ^ 2) χ else 0)) / p

private lemma coeff_sub_integral_of_local_conditions {W : WeierstrassCurve ℤ} {φ ψ : ℚ⟦X⟧} (hφ : SatisfiesLogCoefficientCongruences W φ)
    (hψ : SatisfiesLogCoefficientCongruences W ψ) (hPhiConst2 : constantCoeff φ = 0) (hPsiConst3 : constantCoeff ψ = 0) {n : ℕ}
    (h : ∀ j < n, coeff j φ = coeff j ψ) : ∃ c : ℤ, coeff n φ - coeff n ψ = c := by
  have hCoeffEq : ∀ k : ℕ, 1 < k → coeff (n / k) φ = coeff (n / k) ψ := by
    intro k hk
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [Nat.zero_div, coeff_zero_eq_constantCoeff_apply, coeff_zero_eq_constantCoeff_apply,
        hPhiConst2, hPsiConst3]
    · exact h _ (Nat.div_lt_self hn hk)
  have hden : ∀ p : ℕ, p.Prime → ¬ p ∣ (coeff n φ - coeff n ψ).den := by
    intro p hp hpd
    have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
    have e : localCoeffCorrection W φ p n - localCoeffCorrection W ψ p n = coeff n φ - coeff n ψ := by
      unfold localCoeffCorrection
      rw [hCoeffEq p hp.one_lt, hCoeffEq (p ^ 2) (Nat.one_lt_pow two_ne_zero hp.one_lt)]
      field_simp
      ring
    have hdvd := Rat.sub_den_dvd (localCoeffCorrection W φ p n) (localCoeffCorrection W ψ p n)
    rw [e] at hdvd
    rcases (Nat.Prime.dvd_mul hp).1 (hpd.trans hdvd) with h1 | h1
    · exact hφ p n hp h1
    · exact hψ p n hp h1
  have hDenOne : (coeff n φ - coeff n ψ).den = 1 := by
    by_contra hNonzero
    obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hNonzero
    exact hden p hp hpd
  exact ⟨_, (Rat.coe_int_num_of_den_eq_one hDenOne).symm⟩

private def IsFormalSeriesApprox (W : WeierstrassCurve ℤ) (φ : ℚ⟦X⟧) (n : ℕ) (t : ℤ⟦X⟧) : Prop :=
  constantCoeff t = 0 ∧ ∃ P ψ, P.1 = t ∧ IsIntegralPointWithRationalLog W P ψ ∧ ∀ j < n, coeff j ψ = coeff j φ

private lemma exists_formal_series_approx_succ (hU : FormalSecondCoordinateUnique) (hT : FormalLogUniquenessAndCoefficients)
    (hL : IntegralPointLogCongruences) {W : WeierstrassCurve ℤ} {φ : ℚ⟦X⟧} (hPhiConst2 : constantCoeff φ = 0)
    (hφ : SatisfiesLogCoefficientCongruences W φ) {n : ℕ} {t : ℤ⟦X⟧} (ht : IsFormalSeriesApprox W φ n t) :
    ∃ t', IsFormalSeriesApprox W φ (n + 1) t' ∧ ∀ j < n, coeff j t' = coeff j t := by
  obtain ⟨baseCurve, P, ψ, rfl, hP, hQSpec44⟩ := ht
  obtain ⟨c, hc⟩ :=
    coeff_sub_integral_of_local_conditions hφ (hL W P ψ hP) hPhiConst2 hP.2.1 (fun j hj => (hQSpec44 j hj).symm)
  have hcoeff : ∀ j, coeff j (P.1 + C c * X ^ n) = coeff j P.1 + if j = n then c else 0 := by
    intro j
    rw [map_add, coeff_C_mul_X_pow]
  have hConstCoeffZero : constantCoeff (P.1 + C c * X ^ n) = 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply, hcoeff, coeff_zero_eq_constantCoeff_apply, baseCurve]
    split_ifs with h0
    · subst h0
      have hc0 : (c : ℚ) = 0 := by
        rw [← hc, coeff_zero_eq_constantCoeff_apply, coeff_zero_eq_constantCoeff_apply, hPhiConst2,
          hP.2.1, sub_zero]
      rw [zero_add]
      exact_mod_cast hc0
    · rfl
  obtain ⟨Q, χ, hQEq18, hQ⟩ := exists_formal_point_with_series hU hT W hConstCoeffZero
  have hCoeffEq56 : ∀ j < n, coeff j Q.1 = coeff j P.1 := by
    intro j hj
    rw [hQEq18, hcoeff, ite_eq_right hj.ne, add_zero]
  obtain ⟨h1, h2⟩ := formal_series_coeff_comparison hT hQ hP hCoeffEq56
  refine ⟨_, ⟨hConstCoeffZero, Q, χ, hQEq18, hQ, ?_⟩, fun j hj => by rw [hcoeff, ite_eq_right hj.ne, add_zero]⟩
  intro j hj
  rcases Nat.lt_add_one_iff_lt_or_eq.1 hj with hj | rfl
  · rw [h1 j hj, hQSpec44 j hj]
  · rw [hQEq18, hcoeff, ite_eq_left rfl] at h2
    push_cast at h2
    linarith

private lemma exists_compatible_formal_series_approx (hU : FormalSecondCoordinateUnique) (hT : FormalLogUniquenessAndCoefficients)
    (hL : IntegralPointLogCongruences) {W : WeierstrassCurve ℤ} {φ : ℚ⟦X⟧} (hPhiConst2 : constantCoeff φ = 0)
    (hφ : SatisfiesLogCoefficientCongruences W φ) : ∃ s : ℕ → ℤ⟦X⟧, (∀ n, IsFormalSeriesApprox W φ n (s n)) ∧
      ∀ n, ∀ j < n, coeff j (s (n + 1)) = coeff j (s n) := by
  have base : IsFormalSeriesApprox W φ 0 0 := by
    obtain ⟨P, ψ, hP1, hP⟩ := exists_formal_point_with_series hU hT W (t := 0) (map_zero _)
    exact ⟨map_zero _, P, ψ, hP1, hP, fun j hj => absurd hj (Nat.not_lt_zero j)⟩
  choose! g hg hg' using fun n (t : ℤ⟦X⟧) (ht : IsFormalSeriesApprox W φ n t) =>
    exists_formal_series_approx_succ hU hT hL hPhiConst2 hφ ht
  have hs : ∀ n, IsFormalSeriesApprox W φ n (Nat.rec (motive := fun _ => ℤ⟦X⟧) 0 g n) := by
    intro n
    induction n with
    | zero => exact base
    | succ n ih => exact hg n _ ih
  exact ⟨fun n => Nat.rec (motive := fun _ => ℤ⟦X⟧) 0 g n, hs, fun n => hg' n _ (hs n)⟩

public theorem formal_point_lift_of_local_conditions : FormalLogReconstructionCriterion := by
  intro hU hT hL W φ hPhiConst2 hφ
  obtain ⟨s, hs, hss⟩ := exists_compatible_formal_series_approx hU hT hL hPhiConst2 hφ
  have hstab : ∀ j m, j < m → coeff j (s m) = coeff j (s (j + 1)) := by
    intro j m hm
    induction m with
    | zero => exact absurd hm (Nat.not_lt_zero j)
    | succ m ih =>
      rcases Nat.lt_add_one_iff_lt_or_eq.1 hm with h | h
      · rw [hss m j h, ih h]
      · rw [h]
  have hShiftConstCoeff : constantCoeff (PowerSeries.mk fun j => coeff j (s (j + 1))) = 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_mk, coeff_zero_eq_constantCoeff_apply]
    exact (hs 1).1
  obtain ⟨P, ψ, hP1, hP⟩ := exists_formal_point_with_series hU hT W hShiftConstCoeff
  have hψ : ψ = φ := by
    ext n
    obtain ⟨-, Q, χ, hQEq18, hQ, hQSpec44⟩ := hs (n + 1)
    have hCoeffEq56 : ∀ j < n + 1, coeff j P.1 = coeff j Q.1 := by
      intro j hj
      rw [hP1, hQEq18, coeff_mk, hstab j (n + 1) hj]
    rw [(formal_series_coeff_comparison hT hP hQ hCoeffEq56).1 n (Nat.lt_add_one n), hQSpec44 n (Nat.lt_add_one n)]
  exact ⟨P, hψ ▸ hP⟩

end ArithmeticResults
