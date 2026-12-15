/- Reading edition
Develops a cubic-quadratic resultant identity and formal power series derivative rules to
prove that a differential relation on power series points of a Weierstrass curve is
additive along collinear triples.
-/

module

public import P.Consequences.F.FormalWeierstrassLogsAndFrobeniusCriteria

@[expose] public section

namespace ArithmeticResults

open PowerSeries

private def cubicQuadraticResultant {R : Type*} [CommRing R] (q₀ q₁ q₂ u₀ u₁ uTwo5 : R) : R :=
  (u₀ - q₂ * u₁ + (q₂ ^ 2 - q₁) * uTwo5) * ((u₀ - q₁ * uTwo5) * u₀ - u₁ * (-q₀ * uTwo5)) -
    (u₁ - q₂ * uTwo5) * ((-q₁ * u₁ + (q₁ * q₂ - q₀) * uTwo5) * u₀ - u₁ * (-q₀ * u₁ + q₀ * q₂ * uTwo5)) +
    uTwo5 * ((-q₁ * u₁ + (q₁ * q₂ - q₀) * uTwo5) * (-q₀ * uTwo5) -
      (u₀ - q₁ * uTwo5) * (-q₀ * u₁ + q₀ * q₂ * uTwo5))

private theorem map_cubicQuadraticResultant {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (q₀ q₁ q₂ u₀ u₁ uTwo5 : R) :
    f (cubicQuadraticResultant q₀ q₁ q₂ u₀ u₁ uTwo5) =
      cubicQuadraticResultant (f q₀) (f q₁) (f q₂) (f u₀) (f u₁) (f uTwo5) := by
  simp only [cubicQuadraticResultant, map_add, map_sub, map_mul, map_neg, map_pow]

private theorem cubicQuadraticResultant_zero {R : Type*} [CommRing R] (u₀ u₁ uTwo5 : R) :
    cubicQuadraticResultant 0 0 0 u₀ u₁ uTwo5 = u₀ ^ 3 := by
  simp only [cubicQuadraticResultant]; ring

private theorem resultant_mul_collinear_sum_eq_zero {R : Type*} [CommRing R]
    (t₁ t₂ t₃ d₁ d₂ d₃ c l' n' u₀ u₁ uTwo5 : R)
    (h₂ : c * (d₁ + d₂ + d₃) - uTwo5 * l' * (t₁ + t₂ + t₃) - (uTwo5 * n' + u₁ * l') = 0)
    (h₁ : -c * (d₁ * (t₂ + t₃) + d₂ * (t₁ + t₃) + d₃ * (t₁ + t₂)) +
      uTwo5 * l' * (t₁ * t₂ + t₁ * t₃ + t₂ * t₃) - (u₁ * n' + u₀ * l') = 0)
    (h₀ : c * (d₁ * t₂ * t₃ + d₂ * t₁ * t₃ + d₃ * t₁ * t₂) - uTwo5 * l' * (t₁ * t₂ * t₃) -
      u₀ * n' = 0) :
    cubicQuadraticResultant (-(t₁ * t₂ * t₃)) (t₁ * t₂ + t₁ * t₃ + t₂ * t₃) (-(t₁ + t₂ + t₃)) u₀ u₁ uTwo5 *
      (c * (d₁ * (u₀ + u₁ * t₂ + uTwo5 * t₂ ^ 2) * (u₀ + u₁ * t₃ + uTwo5 * t₃ ^ 2) +
        d₂ * (u₀ + u₁ * t₁ + uTwo5 * t₁ ^ 2) * (u₀ + u₁ * t₃ + uTwo5 * t₃ ^ 2) +
        d₃ * (u₀ + u₁ * t₁ + uTwo5 * t₁ ^ 2) * (u₀ + u₁ * t₂ + uTwo5 * t₂ ^ 2))) = 0 := by
  set q₂ := -(t₁ + t₂ + t₃) with hq₂
  set q₁ := t₁ * t₂ + t₁ * t₃ + t₂ * t₃ with hq₁
  set q₀ := -(t₁ * t₂ * t₃) with hq₀
  set res := (u₀ + u₁ * t₁ + uTwo5 * t₁ ^ 2) * (u₀ + u₁ * t₂ + uTwo5 * t₂ ^ 2) *
    (u₀ + u₁ * t₃ + uTwo5 * t₃ ^ 2) with hres
  simp only [cubicQuadraticResultant]
  linear_combination
    (res * ((u₀ - q₁ * uTwo5) * u₀ - u₁ * (-q₀ * uTwo5))) * h₂ +
    (res * -((u₁ - q₂ * uTwo5) * u₀ - uTwo5 * (-q₀ * uTwo5))) * h₁ +
    (res * ((u₁ - q₂ * uTwo5) * u₁ - uTwo5 * (u₀ - q₁ * uTwo5))) * h₀

private theorem derivative_mul_powerSeries {A : Type} [CommRing A] (f g : A⟦X⟧) :
    derivative (f * g) = derivative f * g + f * derivative g := by
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]; ring

private theorem derivative_sq_powerSeries {A : Type} [CommRing A] (f : A⟦X⟧) :
    derivative (f ^ 2) = 2 * f * derivative f := by
  rw [derivative_pow]; norm_num

private theorem derivative_cube_powerSeries {A : Type} [CommRing A] (f : A⟦X⟧) :
    derivative (f ^ 3) = 3 * f ^ 2 * derivative f := by
  rw [derivative_pow]; norm_num

private theorem derivative_two_powerSeries {A : Type} [CommRing A] : derivative (2 : A⟦X⟧) = 0 := by
  have h : (2 : A⟦X⟧) = ((2 : ℕ) : A⟦X⟧) := by norm_num
  rw [h, Derivation.map_natCast]

private theorem derivative_three_powerSeries {A : Type} [CommRing A] : derivative (3 : A⟦X⟧) = 0 := by
  have h : (3 : A⟦X⟧) = ((3 : ℕ) : A⟦X⟧) := by norm_num
  rw [h, Derivation.map_natCast]

theorem collinear_formal_diff_neg_add : FormalChordLogRelation := by
  intro A _ W P Q S φ ψ hP hQ hS hcol hφ hψ
  obtain ⟨l, n, hLineCond, hPl, hQl, hSl, hV₂, hV₁, hVThree⟩ := hcol
  refine ⟨by simp [hφ.1, hψ.1], ?_⟩
  have hnConstZero : constantCoeff n = 0 := by
    have h := congrArg constantCoeff hPl
    simpa [hP.2.1, hP.1, hLineCond] using h.symm
  obtain ⟨u₀, hu0Def⟩ : ∃ u : A⟦X⟧, u = 1 - 2 * C W.a₃ * n - 3 * C W.a₆ * n ^ 2 := ⟨_, rfl⟩
  obtain ⟨u₁, hu₁⟩ : ∃ u : A⟦X⟧,
      u = -C W.a₁ - 2 * C W.a₃ * l - 2 * C W.a₄ * n - 6 * C W.a₆ * l * n := ⟨_, rfl⟩
  obtain ⟨uTwo5, hu₂⟩ : ∃ u : A⟦X⟧, u = -C W.a₂ - 2 * C W.a₄ * l - 3 * C W.a₆ * l ^ 2 := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ u : A⟦X⟧, u = 1 + C W.a₂ * l + C W.a₄ * l ^ 2 + C W.a₆ * l ^ 3 := ⟨_, rfl⟩
  have hU : ∀ R : A⟦X⟧ × A⟦X⟧, R.2 = l * R.1 + n →
      formalDifferentialDenominator W R = u₀ + u₁ * R.1 + uTwo5 * R.1 ^ 2 := by
    intro R hR
    rw [formalDifferentialDenominator, hR, hu0Def, hu₁, hu₂]; ring
  have hunit : ∀ R : A⟦X⟧ × A⟦X⟧, IsFormalWeierstrassPoint W R → IsUnit (formalDifferentialDenominator W R) := by
    intro R hR
    rw [isUnit_iff_constantCoeff]
    simp [formalDifferentialDenominator, hR.1, hR.2.1]
  have hcu : IsUnit c := by
    rw [isUnit_iff_constantCoeff, hc]
    simp [hLineCond]
  have hUnitExpr : IsUnit (cubicQuadraticResultant (-(P.1 * Q.1 * S.1)) (P.1 * Q.1 + P.1 * S.1 + Q.1 * S.1)
      (-(P.1 + Q.1 + S.1)) u₀ u₁ uTwo5) := by
    rw [isUnit_iff_constantCoeff, map_cubicQuadraticResultant]
    simp [hP.1, hQ.1, hS.1, hu0Def, hnConstZero, cubicQuadraticResultant_zero]
  have hDerivVTwo := congrArg (fun f => derivative f) hV₂
  have hDerivVOne := congrArg (fun f => derivative f) hV₁
  have hDerivEq10 := congrArg (fun f => derivative f) hVThree
  simp only [derivative_mul_powerSeries, derivative_sq_powerSeries, derivative_cube_powerSeries, map_add, map_sub, map_neg,
    derivative_C, derivative_two_powerSeries, derivative_three_powerSeries, derivative_one] at hDerivVTwo hDerivVOne hDerivEq10
  have h₂ : c * (derivative P.1 + derivative Q.1 + derivative S.1) -
      uTwo5 * derivative l * (P.1 + Q.1 + S.1) - (uTwo5 * derivative n + u₁ * derivative l) = 0 := by
    rw [hc, hu₁, hu₂]; linear_combination hDerivVTwo
  have h₁ : -c * (derivative P.1 * (Q.1 + S.1) + derivative Q.1 * (P.1 + S.1) +
      derivative S.1 * (P.1 + Q.1)) + uTwo5 * derivative l * (P.1 * Q.1 + P.1 * S.1 + Q.1 * S.1) -
      (u₁ * derivative n + u₀ * derivative l) = 0 := by
    rw [hc, hu0Def, hu₁, hu₂]; linear_combination hDerivVOne
  have h₀ : c * (derivative P.1 * Q.1 * S.1 + derivative Q.1 * P.1 * S.1 +
      derivative S.1 * P.1 * Q.1) - uTwo5 * derivative l * (P.1 * Q.1 * S.1) -
      u₀ * derivative n = 0 := by
    rw [hc, hu0Def, hu₂]; linear_combination hDerivEq10
  have hsum := resultant_mul_collinear_sum_eq_zero P.1 Q.1 S.1 (derivative P.1) (derivative Q.1)
    (derivative S.1) c (derivative l) (derivative n) u₀ u₁ uTwo5 h₂ h₁ h₀
  rw [hUnitExpr.mul_right_eq_zero, hcu.mul_right_eq_zero] at hsum
  have e₁ := hφ.2
  have e₂ := hψ.2
  rw [hU P hPl] at e₁
  rw [hU Q hQl] at e₂
  have hUnitP := hunit P hP
  have hUnitQ := hunit Q hQ
  rw [hU P hPl] at hUnitP
  rw [hU Q hQl] at hUnitQ
  rw [hU S hSl]
  apply (hUnitP.mul hUnitQ).mul_left_cancel
  rw [map_sub, map_neg]
  linear_combination -((u₀ + u₁ * Q.1 + uTwo5 * Q.1 ^ 2) * (u₀ + u₁ * S.1 + uTwo5 * S.1 ^ 2)) * e₁ -
    ((u₀ + u₁ * P.1 + uTwo5 * P.1 ^ 2) * (u₀ + u₁ * S.1 + uTwo5 * S.1 ^ 2)) * e₂ - hsum

end ArithmeticResults
