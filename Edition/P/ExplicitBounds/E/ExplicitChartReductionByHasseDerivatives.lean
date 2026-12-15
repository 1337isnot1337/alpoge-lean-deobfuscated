/- Reading edition
Constructs a chart with defining polynomial X using Hasse derivatives and a common
denominator, then verifies the required evaluation identities and nonvanishing conditions.
-/

import P.ExplicitBounds.W.WittFiltrationAndChartReductionStatements

noncomputable section

namespace ArithBounds.WittChartReduction

open AuxiliaryTheory Polynomial

section Algebra

variable {S : Type} [CommRing S]

private theorem cancel_common_unit_factors2 {d w b t β b' : S} {K : ℕ}
    (hD : IsUnit (d * w ^ K * b * t)) (h : d * w ^ K * b * t * β = w ^ K * b * t * b') :
    d * β = b' :=
  hD.mul_left_cancel (by linear_combination d * h)

private theorem clear_derivative_power_for_coord {d w b t u Z c P : S} {K j : ℕ} (hjLeK : j ≤ K)
    (hD : IsUnit (d * w ^ K * b * t)) (hu : u * w = 1)
    (h : d * w ^ K * b * t * Z = w ^ (K - j) * b * t * c * P) : d * Z = c * P * u ^ j := by
  have hK : w ^ (K - j) * w ^ j = w ^ K := pow_sub_mul_pow w hjLeK
  have hq : (u * w) ^ j = 1 := by rw [hu, one_pow]
  exact hD.mul_left_cancel (by
    linear_combination d * h - (d * b * t * c * P * w ^ (K - j)) * hq +
      (d * b * t * c * P * u ^ j) * hK)

private theorem clear_derivative_power_for_beta {d w b' b t u Z c P : S} {K j : ℕ} (hjLeK : j ≤ K)
    (hD : IsUnit (d * w ^ K * (b' * b) * t)) (hu : u * w = 1)
    (h : d * w ^ K * (b' * b) * t * Z = d * w ^ (K - j) * b' * t * c * P) :
    b * Z = c * P * u ^ j := by
  have hK : w ^ (K - j) * w ^ j = w ^ K := pow_sub_mul_pow w hjLeK
  have hq : (u * w) ^ j = 1 := by rw [hu, one_pow]
  exact hD.mul_left_cancel (by
    linear_combination b * h - (d * b' * b * t * c * P * w ^ (K - j)) * hq +
      (d * b' * b * t * c * P * u ^ j) * hK)

private theorem cancel_to_inverse_power2 {d w b t u Z g : S} {K e : ℕ} (heLeK : e ≤ K)
    (hD : IsUnit (d * w ^ K * b * t)) (hu : u * w = 1)
    (h : d * w ^ K * b * t * Z = d * w ^ (K - e) * b * t * g) : Z = g * u ^ e := by
  have hK : w ^ (K - e) * w ^ e = w ^ K := pow_sub_mul_pow w heLeK
  have hq : (u * w) ^ e = 1 := by rw [hu, one_pow]
  exact hD.mul_left_cancel (by
    linear_combination h - (d * b * t * g * w ^ (K - e)) * hq + (d * b * t * g * u ^ e) * hK)

private theorem recover_inverse_of_scaled_factor {d w b t u Z : S} {K N m : ℕ}
    (hD : IsUnit (d * w ^ K * b * t)) (hu : u * w = 1)
    (h : d * w ^ K * b * t * Z = d * w ^ K * b * (w ^ N) ^ m) : t * (u ^ N) ^ m * Z = 1 := by
  have hq : ((u * w) ^ N) ^ m = 1 := by rw [hu, one_pow, one_pow]
  exact hD.mul_left_cancel (by
    linear_combination (t * (u ^ N) ^ m) * h + (d * w ^ K * b * t) * hq)

private theorem split_last_inverse_factor {a c u : S} {e : ℕ} (he : 0 < e) :
    a * c ^ (e - 1) * u ^ e = a * (c * u) ^ (e - 1) * u := by
  obtain ⟨k, rfl⟩ : ∃ k, e = k + 1 := ⟨e - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  ring

private theorem extend_inverse_power {g w u : S} {e j N : ℕ} (hu : u * w = 1)
    (hN : e + j = N) : g * u ^ e = g * w ^ j * u ^ N := by
  subst hN
  have hq : (u * w) ^ j = 1 := by rw [hu, one_pow]
  linear_combination (-(g * u ^ e)) * hq

private theorem reverse_sum_mul_inverse_pow (a : ℕ → S) (w s : S) (m : ℕ) (hs : s * w = 1) :
    (∑ k ∈ Finset.range (m + 1), a k * w ^ (m - k)) * s ^ m =
      ∑ k ∈ Finset.range (m + 1), a k * s ^ k := by
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun k hk => ?_
  have h1 : s ^ (m - k) * s ^ k = s ^ m := pow_sub_mul_pow s (Finset.mem_range_succ_iff.mp hk)
  have h2 : (s * w) ^ (m - k) = 1 := by rw [hs, one_pow]
  linear_combination (-(a k * w ^ (m - k))) * h1 + (a k * s ^ k) * h2

end Algebra

variable {γ σ ν : Type}

def extendChartVariables (γ σ ν : Type) :
    MvPolynomial (γ ⊕ (σ ⊕ ν)) ℤ →+* MvPolynomial (γ ⊕ (σ ⊕ Option ν)) ℤ :=
  (MvPolynomial.rename (Sum.map id (Sum.map id some))).toRingHom

def substituteChartVariable (a : (MvPolynomial (γ ⊕ (σ ⊕ ν)) ℤ)[X]) :
    MvPolynomial (γ ⊕ (σ ⊕ Option ν)) ℤ :=
  a.eval₂ (extendChartVariables γ σ ν) (MvPolynomial.X (.inr (.inr none)))

private theorem chart_eval_comp_extend {S : Type} [CommRing S] (c : γ → S)
    (x : σ ⊕ Option ν → S) :
    (evalParamsAndVars c x).comp (extendChartVariables γ σ ν) = evalParamsAndVars c (x ∘ Sum.map id some) :=
  MvPolynomial.ringHom_ext (fun r => by simp [evalParamsAndVars, extendChartVariables])
    (fun i => by rcases i with g | l <;> simp [evalParamsAndVars, extendChartVariables])

private theorem eval_substituteChartVariable {S : Type} [CommRing S] (c : γ → S)
    (x : σ ⊕ Option ν → S) (a : (MvPolynomial (γ ⊕ (σ ⊕ ν)) ℤ)[X]) :
    evalParamsAndVars c x (substituteChartVariable a) =
      (a.map (evalParamsAndVars c (x ∘ Sum.map id some))).eval (x (.inr none)) := by
  rw [substituteChartVariable, hom_eval₂, chart_eval_comp_extend, eval_map]
  simp [evalParamsAndVars]

private theorem eval_extendChartVariables {S : Type} [CommRing S] (c : γ → S)
    (x : σ ⊕ Option ν → S) (q : MvPolynomial (γ ⊕ (σ ⊕ ν)) ℤ) :
    evalParamsAndVars c x (extendChartVariables γ σ ν q) = evalParamsAndVars c (x ∘ Sum.map id some) q :=
  RingHom.congr_fun (chart_eval_comp_extend c x) q

variable {ζ φ : Type} (𝒜 : MonicEquationData γ (σ ⊕ ν) ζ φ) (M : ℕ)
  (τ : MvPolynomial (Fin 𝒜.W.natDegree) ℤ)

def chartDerivative : MvPolynomial (γ ⊕ (σ ⊕ Option ν)) ℤ := substituteChartVariable (derivative 𝒜.W)

def derivativeExponent : ℕ := 𝒜.W.natDegree + M + 1

def transformedCoeffNumerator (j : Fin 𝒜.W.natDegree) : MvPolynomial (γ ⊕ (σ ⊕ Option ν)) ℤ :=
  (-1) ^ (𝒜.W.natDegree - j) * substituteChartVariable (hasseDeriv (𝒜.W.natDegree - j) 𝒜.W) *
    substituteChartVariable 𝒜.W ^ (𝒜.W.natDegree - j - 1)

def scaledPowerSumPolynomial : (MvPolynomial (γ ⊕ (σ ⊕ Option ν)) ℤ)[X] :=
  MvPolynomial.aeval (fun j => C (transformedCoeffNumerator 𝒜 j * chartDerivative 𝒜 ^ (j : ℕ)) * X) τ

def clearedPowerSum : MvPolynomial (γ ⊕ (σ ⊕ Option ν)) ℤ :=
  ∑ k ∈ Finset.range ((scaledPowerSumPolynomial 𝒜 τ).natDegree + 1),
    (scaledPowerSumPolynomial 𝒜 τ).coeff k *
      (chartDerivative 𝒜 ^ 𝒜.W.natDegree) ^ ((scaledPowerSumPolynomial 𝒜 τ).natDegree - k)

private theorem eval_clearedPowerSum {S : Type} [CommRing S] (c : γ → S)
    (x : σ ⊕ Option ν → S) {u : S} (hu : u * evalParamsAndVars c x (chartDerivative 𝒜) = 1) :
    evalParamsAndVars c x (clearedPowerSum 𝒜 τ) * (u ^ 𝒜.W.natDegree) ^ (scaledPowerSumPolynomial 𝒜 τ).natDegree =
      MvPolynomial.aeval
          (fun j => evalParamsAndVars c x (transformedCoeffNumerator 𝒜 j * chartDerivative 𝒜 ^ (j : ℕ)) *
        u ^ 𝒜.W.natDegree) τ := by
  have hs : u ^ 𝒜.W.natDegree * evalParamsAndVars c x (chartDerivative 𝒜) ^ 𝒜.W.natDegree = 1 := by
    rw [← mul_pow, hu, one_pow]
  rw [clearedPowerSum, map_sum, Finset.sum_mul]
  simp only [map_mul, map_pow]
  rw [← Finset.sum_mul, reverse_sum_mul_inverse_pow _ _ _ _ hs, ← eval₂_eq_sum_range,
    scaledPowerSumPolynomial, ← coe_eval₂RingHom, MvPolynomial.map_aeval]
  congr 1
  ext <;> simp [eval₂_pow]

variable [Fintype φ] [DecidableEq φ]

def chartBetaProduct : MvPolynomial (γ ⊕ (σ ⊕ Option ν)) ℤ := ∏ f, substituteChartVariable (𝒜.β f)

def reducedDenominator : MvPolynomial (γ ⊕ (σ ⊕ Option ν)) ℤ :=
  extendChartVariables γ σ ν 𝒜.D * chartDerivative 𝒜 ^ derivativeExponent 𝒜 M * chartBetaProduct 𝒜 * clearedPowerSum 𝒜 τ

def reducedNumerator (f : φ) :
    ReducedChartIndex 𝒜.W.natDegree M ζ → MvPolynomial (γ ⊕ (σ ⊕ Option ν)) ℤ
  | .inl j => extendChartVariables γ σ ν 𝒜.D * chartDerivative 𝒜 ^ (derivativeExponent 𝒜 M - (𝒜.W.natDegree - j)) *
      chartBetaProduct 𝒜 * clearedPowerSum 𝒜 τ * transformedCoeffNumerator 𝒜 j
  | .inr (.inl (some i, j)) => chartDerivative 𝒜 ^ (derivativeExponent 𝒜 M - j) * chartBetaProduct 𝒜 *
      clearedPowerSum 𝒜 τ * substituteChartVariable (hasseDeriv j (𝒜.z f i)) * (-substituteChartVariable 𝒜.W) ^ (j : ℕ)
  | .inr (.inl (none, j)) => extendChartVariables γ σ ν 𝒜.D * chartDerivative 𝒜 ^ (derivativeExponent 𝒜 M - j) *
      (∏ g ∈ Finset.univ.erase f, substituteChartVariable (𝒜.β g)) * clearedPowerSum 𝒜 τ *
      substituteChartVariable (hasseDeriv j (𝒜.β f)) * (-substituteChartVariable 𝒜.W) ^ (j : ℕ)
  | .inr (.inr ()) => extendChartVariables γ σ ν 𝒜.D * chartDerivative 𝒜 ^ derivativeExponent 𝒜 M *
      chartBetaProduct 𝒜 * (chartDerivative 𝒜 ^ 𝒜.W.natDegree) ^ (scaledPowerSumPolynomial 𝒜 τ).natDegree

def reducedChart : MonicEquationData γ (σ ⊕ Option ν) (ReducedChartIndex 𝒜.W.natDegree M ζ) φ where
  D := reducedDenominator 𝒜 M τ
  W := X
  z f w := C (reducedNumerator 𝒜 M τ f w)
  β f := C (chartDerivative 𝒜 ^ derivativeExponent 𝒜 M * chartBetaProduct 𝒜 * clearedPowerSum 𝒜 τ *
    substituteChartVariable (𝒜.β f))
  monic := monic_X

theorem reducedChart_spec : ChartReduction 𝒜 M τ (reducedChart 𝒜 M τ) where
  trivial := rfl
  values := by
    intro S _ c x hD
    dsimp only
    have hD' : IsUnit (evalParamsAndVars c x (reducedDenominator 𝒜 M τ)) := hD
    simp only [reducedDenominator, map_mul, map_pow] at hD'
    have hLeftProdUnit := isUnit_of_mul_isUnit_left hD'
    have hLeftUnit := isUnit_of_mul_isUnit_left hLeftProdUnit
    have hb := isUnit_of_mul_isUnit_right hLeftProdUnit
    have hw := (isUnit_pow_iff (by unfold derivativeExponent; omega : derivativeExponent 𝒜 M ≠ 0)).mp
      (isUnit_of_mul_isUnit_right hLeftUnit)
    obtain ⟨u, hu⟩ := hw.exists_left_inv
    have hEvalMap (a) : (a.map (evalParamsAndVars c (x ∘ Sum.map id some))).eval (x (.inr none)) =
        evalParamsAndVars c x (substituteChartVariable a) := (eval_substituteChartVariable c x a).symm
    have hχ (q) :
        evalParamsAndVars c (x ∘ Sum.map id some) q = evalParamsAndVars c x (extendChartVariables γ σ ν q) :=
      (eval_extendChartVariables c x q).symm
    refine ⟨u, by rw [derivative_map, hEvalMap]; exact hu, by
      rw [hχ]; exact isUnit_of_mul_isUnit_left hLeftUnit, fun f => ?_⟩
    have hsplit : evalParamsAndVars c x (chartBetaProduct 𝒜) =
        evalParamsAndVars c x (∏ g ∈ Finset.univ.erase f, substituteChartVariable (𝒜.β g)) *
          evalParamsAndVars c x (substituteChartVariable (𝒜.β f)) := by
      rw [chartBetaProduct, ← Finset.prod_erase_mul _ _ (Finset.mem_univ f), map_mul]
    have hbf : IsUnit (evalParamsAndVars c x (substituteChartVariable (𝒜.β f))) :=
      isUnit_of_mul_isUnit_right (hsplit ▸ hb)
    refine ⟨by rw [hEvalMap]; exact hbf, fun β hβ => ?_, fun Z hZ => ?_⟩
    · have h : evalParamsAndVars c x (reducedDenominator 𝒜 M τ) * β = evalParamsAndVars c x
          (chartDerivative 𝒜 ^ derivativeExponent 𝒜 M * chartBetaProduct 𝒜 * clearedPowerSum 𝒜 τ *
            substituteChartVariable (𝒜.β f)) := hβ.trans (eval₂_C _ _)
      simp only [reducedDenominator, map_mul, map_pow] at h
      rw [hχ, hEvalMap]
      exact cancel_common_unit_factors2 hD' h
    have h (w) : evalParamsAndVars c x (reducedDenominator 𝒜 M τ) * Z w =
        evalParamsAndVars c x (reducedNumerator 𝒜 M τ f w) := (hZ w).trans (eval₂_C _ _)
    have hY (j : Fin 𝒜.W.natDegree) :
        Z (.inl j) = evalParamsAndVars c x (transformedCoeffNumerator 𝒜 j) * u ^ (𝒜.W.natDegree - j) := by
      have hj := h (.inl j)
      simp only [reducedNumerator, reducedDenominator, map_mul, map_pow] at hj
      exact cancel_to_inverse_power2 (by unfold derivativeExponent; omega) hD' hu hj
    refine ⟨fun j => ?_, fun i j => ?_, fun j => ?_, ?_⟩
    · rw [hY j]
      simp only [hasseDeriv_map, hEvalMap, transformedCoeffNumerator, map_mul, map_pow, map_neg, map_one]
      exact split_last_inverse_factor (by omega)
    · have hj := h (.inr (.inl (some i, j)))
      simp only [reducedNumerator, reducedDenominator, map_mul, map_pow, map_neg] at hj
      simp only [hasseDeriv_map, hEvalMap, hχ]
      rw [← neg_mul, mul_pow, ← mul_assoc]
      exact clear_derivative_power_for_coord (by unfold derivativeExponent; omega) hD' hu hj
    · have hj := h (.inr (.inl (none, j)))
      simp only [reducedNumerator, reducedDenominator, map_mul, map_pow, map_neg] at hj
      rw [hsplit] at hj hD'
      simp only [hasseDeriv_map, hEvalMap]
      rw [← neg_mul, mul_pow, ← mul_assoc]
      exact clear_derivative_power_for_beta (by unfold derivativeExponent; omega) hD' hu hj
    · have hj := h (.inr (.inr ()))
      simp only [reducedNumerator, reducedDenominator, map_mul, map_pow] at hj
      have hτ : MvPolynomial.aeval (fun j => Z (.inl j)) τ =
          evalParamsAndVars c x (clearedPowerSum 𝒜 τ) *
            (u ^ 𝒜.W.natDegree) ^ (scaledPowerSumPolynomial 𝒜 τ).natDegree := by
        rw [eval_clearedPowerSum 𝒜 τ c x hu]
        refine congrArg (MvPolynomial.aeval · τ) (funext fun j => ?_)
        rw [hY j, map_mul, map_pow]
        exact extend_inverse_power hu (by omega)
      rw [hτ]
      exact recover_inverse_of_scaled_factor hD' hu hj
  ne_zero := by
    intro F _ c x
    dsimp only
    intro hD0 hW hW' hβ hτ
    change evalParamsAndVars c x (reducedDenominator 𝒜 M τ) ≠ 0
    have hw : evalParamsAndVars c x (chartDerivative 𝒜) ≠ 0 := by
      rwa [chartDerivative, eval_substituteChartVariable, ← derivative_map]
    have hEvalWZero : evalParamsAndVars c x (substituteChartVariable 𝒜.W) = 0 := by rwa [eval_substituteChartVariable]
    set u := (evalParamsAndVars c x (chartDerivative 𝒜))⁻¹
    have hu : u * evalParamsAndVars c x (chartDerivative 𝒜) = 1 := inv_mul_cancel₀ hw
    have hY (j : Fin 𝒜.W.natDegree) :
        evalParamsAndVars c x (transformedCoeffNumerator 𝒜 j * chartDerivative 𝒜 ^ (j : ℕ)) * u ^ 𝒜.W.natDegree =
          if (j : ℕ) + 1 = 𝒜.W.natDegree then -1 else 0 := by
      have hJLt := j.isLt
      split_ifs with hj
      · have h1 : 𝒜.W.natDegree - (j : ℕ) = 1 := by omega
        have hp : u ^ 𝒜.W.natDegree = u ^ (j : ℕ) * u := by rw [← pow_succ, hj]
        have hq : (u * evalParamsAndVars c x (chartDerivative          𝒜)) ^ ((j : ℕ) + 1) = 1 := by
          rw [hu, one_pow]
        have hd : substituteChartVariable (derivative 𝒜.W) = chartDerivative 𝒜 := rfl
        simp only [transformedCoeffNumerator, h1, Nat.sub_self,        pow_zero, pow_one, hasseDeriv_one, hd, map_mul,
          map_pow, map_neg, map_one, mul_one]
        linear_combination
          (-(evalParamsAndVars c x (chartDerivative 𝒜) * evalParamsAndVars       c x (chartDerivative 𝒜) ^ (j : ℕ))) *
              hp - hq
      · have h1 : 𝒜.W.natDegree - (j : ℕ) - 1 ≠ 0 := by omega
        simp only [transformedCoeffNumerator, map_mul, map_pow, hEvalWZero,   zero_pow h1, mul_zero, zero_mul]
    have ht : evalParamsAndVars c x (clearedPowerSum 𝒜 τ) ≠ 0 := by
      intro h0
      have h2 := eval_clearedPowerSum 𝒜 τ c x hu
      simp only [h0, zero_mul, hY] at h2
      exact hτ h2.symm
    have hb : evalParamsAndVars c x (chartBetaProduct 𝒜) ≠ 0 := by
      rw [chartBetaProduct, map_prod]
      exact Finset.prod_ne_zero_iff.mpr fun f _ => by rw [eval_substituteChartVariable]; exact hβ f
    have hd : evalParamsAndVars c x (extendChartVariables γ σ ν 𝒜.D) ≠ 0 := by
      rwa [eval_extendChartVariables]
    simp only [reducedDenominator, map_mul, map_pow]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero hd (pow_ne_zero _ hw)) hb) ht

theorem exists_chart_reduction {γ σ ν ζ φ : Type} [Finite φ] (𝒜 : MonicEquationData γ (σ ⊕ ν) ζ φ) (M : ℕ)
    (τ : MvPolynomial (Fin 𝒜.W.natDegree) ℤ) : ∃ ℬ, ChartReduction 𝒜 M τ ℬ := by
  classical
  have := Fintype.ofFinite φ
  exact ⟨reducedChart 𝒜 M τ, reducedChart_spec 𝒜 M τ⟩

end ArithBounds.WittChartReduction
