/- Reading edition
Combines expansions of Eisenstein series, the inverse discriminant and torsion Weierstrass
values to express first Fricke coefficient differences through differences of roots of
unity.
-/

module
public import P.Consequences.M.MatrixAgreementAndModularLifting
public import P.Consequences.L.LatticeInvariantsAsEisensteinPart2
public import P.Consequences.F.FrickeAndKroneckerPropertyStatements
public import P.Consequences.Q.QPowerSeriesExpansionAlgebraPart2
public import P.Consequences.A.AnalyticityAndUniquenessOfQSeriesPart2
public import P.Consequences.I.IntegralEisensteinSeriesExpansionsPart2
public import P.Consequences.I.InverseDiscriminantIntegralQSeriesPart2
public import P.Consequences.T.TorsionWeierstrassPSeriesExpansion

@[expose] public section


namespace ArithmeticResults.Modular2

open UpperHalfPlane Complex Real
open scoped MatrixGroups Manifold

private noncomputable def dilatedDivisorSumSeries (k p : ℕ) (c : ℤ) : PowerSeries ℤ :=
  PowerSeries.mk fun m =>
    if m = 0 then 1 else if p ∣ m then c * (ArithmeticFunction.sigma (k - 1) (m / p) : ℤ) else 0

private lemma q_param_pow_eq_exp (p : ℕ) (hp : 0 < p) (τ : ℍ) :
    Function.Periodic.qParam p τ ^ p = cexp (2 * π * Complex.I * τ) := by
  rw [Function.Periodic.qParam, ← Complex.exp_nat_mul]
  congr 1
  have : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  push_cast
  field_simp

private lemma eisenstein_divisor_series_expansion {k : ℕ} (hk : 3 ≤ k) (hEven7 : Even k) (c : ℤ)
    (hc : -(2 * k / bernoulli k : ℂ) = c) (p : ℕ) (hp : 0 < p) :
    hasShiftedQExpansion p 0 (fun τ => ModularForm.E hk τ)
      (PowerSeries.map (Int.castRingHom ℂ) (dilatedDivisorSumSeries k p c)) := by
  intro τ
  set T := Function.Periodic.qParam p τ
  set q := cexp (2 * π * Complex.I * τ)
  have hs := EisensteinSeries.summable_sigma_mul_cexp_pow (by omega : 1 ≤ k) τ
  have hEisensteinExpansion : ModularForm.E hk τ =
      1 + c * ∑' n : ℕ, (ArithmeticFunction.sigma (k - 1) n : ℂ) * q ^ n := by
    rw [EisensteinSeries.q_expansion_bernoulli hk hEven7 τ]
    simp_rw [zpow_natCast]
    rw [tsum_pnat_eq_tsum_succ (f := fun n => (ArithmeticFunction.sigma (k - 1) n : ℂ) * q ^ n),
      hs.tsum_eq_zero_add, ← hc]
    simp only [ArithmeticFunction.map_zero, Nat.cast_zero, zero_mul, zero_add]
    ring
  have hsum : HasSum (fun n : ℕ => (if n = 0 then (1 : ℂ) else 0) +
      c * ((ArithmeticFunction.sigma (k - 1) n : ℂ) * q ^ n)) (ModularForm.E hk τ) := by
    rw [hEisensteinExpansion]
    exact (hasSum_ite_eq 0 (1 : ℂ)).add (hs.hasSum.mul_left _)
  have hinj : Function.Injective (fun n : ℕ => p * n) := fun a b h => by
    simpa [hp.ne'] using h
  have hcoeff (m : ℕ) :
      PowerSeries.coeff m (PowerSeries.map (Int.castRingHom ℂ) (dilatedDivisorSumSeries k p c)) =
        if m = 0 then 1
        else if p ∣ m then c * (ArithmeticFunction.sigma (k - 1) (m / p) : ℂ) else 0 := by
    simp only [dilatedDivisorSumSeries, PowerSeries.coeff_map, PowerSeries.coeff_mk]
    split_ifs <;> simp
  simp only [pow_zero, one_mul]
  rw [← (hinj).hasSum_iff]
  · convert hsum using 1
    funext n
    simp only [Function.comp_apply, hcoeff, pow_mul, T, q_param_pow_eq_exp p hp τ]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · have h1 : p * n ≠ 0 := by positivity
      have h2 : n ≠ 0 := hn.ne'
      simp [h1, h2, Nat.mul_div_cancel_left n hp, q, mul_assoc]
  · intro m hm
    rw [hcoeff]
    have h0 : m ≠ 0 := fun h => hm ⟨0, by simp [h]⟩
    have hd : ¬ p ∣ m := fun ⟨n, hn⟩ => hm ⟨n, hn.symm⟩
    simp [h0, hd]

private lemma divisor_series_constant_coeff (k p : ℕ) (c : ℤ) :
    PowerSeries.constantCoeff (dilatedDivisorSumSeries k p c) = 1 := by
  simp [dilatedDivisorSumSeries]

private lemma exists_inv_delta_e4_e6_series (p : ℕ) (hp : 0 < p) :
    ∃ A : PowerSeries ℂ, PowerSeries.constantCoeff A = 1 ∧
      hasShiftedQExpansion p p (fun τ => (ModularForm.discriminant τ)⁻¹ * ModularForm.E₄ τ *
        ModularForm.E₆ τ) A := by
  have hBernoulliFour : bernoulli 4 = -1 / 30 := by decide +kernel
  have hBernoulliSix : bernoulli 6 = 1 / 42 := by decide +kernel
  have h₄ : hasShiftedQExpansion p 0 (fun τ => ModularForm.E₄ τ)
      (PowerSeries.map (Int.castRingHom ℂ) (dilatedDivisorSumSeries 4 p 240)) :=
    eisenstein_divisor_series_expansion (by norm_num) ⟨2, rfl⟩ 240 (by rw [hBernoulliFour]; norm_num) p hp
  have h₆ : hasShiftedQExpansion p 0 (fun τ => ModularForm.E₆ τ)
      (PowerSeries.map (Int.castRingHom ℂ) (dilatedDivisorSumSeries 6 p (-504))) :=
    eisenstein_divisor_series_expansion (by norm_num) ⟨3, rfl⟩ (-504) (by rw [hBernoulliSix]; norm_num) p hp
  obtain ⟨d, hdProp, hd⟩ := inv_discriminant_integral_qSeries p hp
  refine ⟨_, ?_, (hd.mul hp h₄).mul hp h₆⟩
  rw [map_mul, map_mul, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
    ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
    ← PowerSeries.coeff_zero_eq_constantCoeff_apply]
  simp only [PowerSeries.coeff_map, PowerSeries.coeff_zero_eq_constantCoeff_apply, hdProp,
    divisor_series_constant_coeff, map_one, mul_one]

private lemma neg_one_val_add_one (p : ℕ) [Fact (1 < p)] : (-1 : ZMod p).val + 1 = p := by
  have : Fact (1 < p) := ⟨(level_bounds_of_one_lt p).one_lt⟩
  rw [ZMod.neg_val, ZMod.val_one]
  simp only [one_ne_zero, ↓reduceIte]
  have := (level_bounds_of_one_lt p).one_lt
  omega

private lemma wp_series_neg_one_coeff_zero (p : ℕ) [Fact (1 < p)] (s : ZMod p) :
    PowerSeries.coeff 0 (torsionVectorSeries p ![s, -1]) = 1 / 12 := by
  have h := neg_one_val_add_one p
  have ha : (-1 : ZMod p).val ≠ 0 := by
    have := (level_bounds_of_one_lt p).two_le
    omega
  simp [torsionVectorSeries, torsionCoordinateSeries, ha]

private lemma wp_series_neg_one_coeff_one (p : ℕ) [Fact (1 < p)] (hp : 3 ≤ p) (s : ZMod p) :
    PowerSeries.coeff 1 (torsionVectorSeries p ![s, -1]) = rootOfUnity p ^ s.val := by
  have h := neg_one_val_add_one p
  have h1 : ¬ (-1 : ZMod p).val ∣ 1 := fun hd => by
    have := Nat.le_of_dvd one_pos hd
    omega
  have h2 : p = 1 + (-1 : ZMod p).val := by omega
  have h3 : p + (-1 : ZMod p).val ≠ 1 := by omega
  have h4 : p ≠ 1 := by omega
  simp only [torsionVectorSeries, torsionCoordinateSeries, PowerSeries.coeff_mk]
  simpa [h1, h3, h4] using fun h' => absurd h2 h'

private lemma scaled_fricke_zero_series (p : ℕ) [Fact (1 < p)] (v : Fin 2 → ZMod p) (hWitness : v ≠ 0)
    (A : PowerSeries ℂ) (hA : hasShiftedQExpansion p p (fun τ => (ModularForm.discriminant τ)⁻¹ *
      ModularForm.E₄ τ * ModularForm.E₆ τ) A) :
    hasShiftedQExpansion p p (fun τ => (frickeScale 0 p : ℂ) * frickeFunction 0 p v τ)
      (-(PowerSeries.C (12 * (p : ℂ)) * (A * torsionVectorSeries p v))) := by
  have hp : 0 < p := (level_bounds_of_one_lt p).pos
  have hπ : -(4 * (π : ℂ) ^ 2) ≠ 0 := by simp [pi_ne_zero]
  have hSmulEq := (torsionWeierstrassP_series_expansion p v hWitness).const_mul2 (-(12 * (p : ℂ) * (-(4 * (π : ℂ) ^ 2))⁻¹))
  rw [← mul_assoc, ← map_mul, neg_mul, inv_mul_cancel_right₀ hπ, map_neg, neg_mul] at hSmulEq
  have h := hA.mul hp hSmulEq
  rw [add_zero, mul_neg, mul_left_comm] at h
  intro τ
  convert h τ using 2
  have hΔ := ModularForm.discriminant_ne_zero τ
  simp only [frickeScale, frickeFunction, latticeC4_eq_E4, latticeC6_eq_E6, latticeDisc_eq_discriminant]
  push_cast
  norm_num
  field_simp
  ring

theorem fricke_first_coeff_difference : frickeFirstCoeffDifference := by
  intro p _ hp3
  have hp : 0 < p := (level_bounds_of_one_lt p).pos
  obtain ⟨A, hASpec, hA⟩ := exists_inv_delta_e4_e6_series p hp
  have hWitness : ∀ t : ZMod p, (![t, -1] : Fin 2 → ZMod p) ≠ 0 := fun t h => by
    have := congrFun h 1
    simp at this
  have key : ∀ (t : ZMod p) (β : ℕ → ℂ),
      HasShiftedQExpansion p p (fun τ => frickeScale 0 p * frickeFunction 0 p ![t, -1] τ) β →
      β 0 = -p ∧ β 1 = -(12 * p * rootOfUnity p ^ t.val) - PowerSeries.coeff 1 A * p := by
    intro t β hβ
    have hq : hasShiftedQExpansion p p (fun τ => (frickeScale 0 p : ℂ) * frickeFunction 0 p ![t, -1] τ)
        (PowerSeries.mk β) := fun τ => by simpa only [PowerSeries.coeff_mk] using hβ.2 τ
    have e := hasShiftedQExpansion.unique2 hp hq (scaled_fricke_zero_series p _ (hWitness t) A hA)
    have c₀ := congrArg (PowerSeries.coeff 0) e
    have c₁ := congrArg (PowerSeries.coeff 1) e
    have hACoeffZero : PowerSeries.coeff 0 A = 1 := by
      rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, hASpec]
    simp only [PowerSeries.coeff_mk, map_neg, PowerSeries.coeff_C_mul] at c₀ c₁
    rw [PowerSeries.coeff_mul, Finset.Nat.antidiagonal_zero, Finset.sum_singleton] at c₀
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_succ (n := 0),
      Finset.Nat.antidiagonal_zero, Finset.sum_singleton] at c₁
    constructor
    · rw [c₀, hACoeffZero, wp_series_neg_one_coeff_zero]
      ring
    · rw [c₁]
      simp only [zero_add, hACoeffZero, wp_series_neg_one_coeff_zero, wp_series_neg_one_coeff_one p hp3]
      ring
  refine ⟨-12 * p, by have := (level_bounds_of_one_lt p).ne_zero; omega, ⟨-1, by ring⟩, ?_⟩
  intro s s' β β' hβ hβ'
  obtain ⟨h0, h1⟩ := key s β hβ
  obtain ⟨hAtZero, hAtSucc⟩ := key s' β' hβ'
  refine ⟨h0.trans hAtZero.symm, ?_⟩
  rw [h1, hAtSucc]
  push_cast
  ring

end ArithmeticResults.Modular2
