/- Reading edition
Transfers growth bounds from t to a square root S and combines three splitting identities
to express two bounded elements as affine functions of t².
-/

import P.Arithmetic.C.CharTwoValuedFieldGrowth

namespace ArithmeticCore.GaussNorm
open ArithmeticCore.ValuationComplexes

namespace CharTwoValuedField
variable {κ : Type} [Field κ] {G : CharTwoValuedField κ} {t S x : κ} {k : ℕ}

theorem max_one_sq_eq_sq_max_one (a : Γ) : max 1 (a ^ 2) = max 1 a ^ 2 := by
  rcases le_total a 1 with h | h
  · rw [max_eq_left h, max_eq_left (pow_le_one' h 2), one_pow]
  · rw [max_eq_right h, max_eq_right (one_le_pow_of_one_le' h 2)]

theorem growth_iff_double_of_sq_eq (hS : S ^ 2 = t) : G.H t k x ↔ G.H S (2 * k) x := by
  have e : ∀ d, max 1 (G.v d t) ^ k = max 1 (G.v d S) ^ (2 * k) := fun d => by
    rw [← hS, map_pow, max_one_sq_eq_sq_max_one, pow_mul]
  exact ⟨fun h d => by rw [← e d]; exact h d, fun h d => by rw [e d]; exact h d⟩

theorem sqrt_not_mem_constants (ht : t ∉ G.C) (hS : S ^ 2 = t) : S ∉ G.C := fun h => ht (by rw [← hS]; exact G.C.pow_mem h 2)

theorem split_square_over_sqrt_parameter (ht : t ∉ G.C) (hS : S ^ 2 = t) {g α β : κ} (hα : G.H t 1 α) (hβ : G.H t 1 β)
    (e : g ^ 2 = t ^ 3 * α + β) :
    ∃ ν ν', G.H S 1 ν ∧ G.H S 1 ν' ∧ α = ν ^ 2 ∧ β = ν' ^ 2 ∧ g = S ^ 3 * ν + ν' :=
  split (sqrt_not_mem_constants ht hS) ((growth_iff_double_of_sq_eq hS).1 hα) ((growth_iff_double_of_sq_eq hS).1 hβ) (by rw [e, ← hS]; ring)

theorem exists_linear_decomposition_over_sqrt (ht : t ∉ G.C) (hS : S ^ 2 = t) {q m y y' : κ} (hq : G.H t 2 q) (hm : m ∈ G.C)
    (hy : G.H t 3 y) (hy' : G.H t 3 y') (e : (q + m * t) ^ 4 * t = t ^ 7 * y + y') :
    ∃ ν ν', G.H S 1 ν ∧ G.H S 1 ν' ∧ q = m * t + S ^ 3 * ν + ν' := by
  have hg : G.H t 2 (q + m * t) := (hq.add ((H.constant_mem hm).mul H.encoding_of_combined_input)).mono (by norm_num)
  obtain ⟨α, β, hα, hβ, -, -, e1⟩ := exists_square_decomposition_of_fourth_pow ht hg hy hy' e
  obtain ⟨ν, ν', h1, h2, -, -, e2⟩ := split_square_over_sqrt_parameter ht hS hα hβ e1
  exact ⟨ν, ν', h1, h2, by linear_combination e2 - m * t * G.two⟩

theorem hStep17 (hS : S ^ 2 = t) {q₁ q₂ m1 secondConst a1 hLeOne18 a2 hOneLeNorm4 thirdConst Y yPrime4 : κ} (h1 : G.H S 1 a1) (hOnePrime : G.H S 1 hLeOne18)
    (h2 : G.H S 1 a2) (h2' : G.H S 1 hOneLeNorm4) (c1 : m1 ∈ G.C) (c2 : secondConst ∈ G.C) (hThirdConst : thirdConst ∈ G.C)
    (hY : G.H t 3 Y) (hY' : G.H t 3 yPrime4)
    (e1 : q₁ = m1 * S ^ 2 + S ^ 3 * a1 + hLeOne18) (e2 : q₂ = secondConst * S ^ 2 + S ^ 3 * a2 + hOneLeNorm4)
    (e : t * (thirdConst * t ^ 4 + t ^ 2 * q₁ + t ^ 4 * q₂ + t ^ 4 * q₁ ^ 2 + q₂ ^ 2) = t ^ 7 * Y + yPrime4) :
    ∃ n1 ∈ G.C, ∃ nu_two2 ∈ G.C, thirdConst * S ^ 4 + m1 * S ^ 2 + S ^ 3 * a1 + hLeOne18 + secondConst * S ^ 6 + S ^ 7 * a2 + S ^ 4 * hOneLeNorm4 +
      S ^ 4 * hLeOne18 ^ 2 + S ^ 2 * a2 ^ 2 = n1 * S ^ 8 + nu_two2 := by
  have hYH6 : G.H S 6 Y := (growth_iff_double_of_sq_eq hS).1 hY
  have hSix7 : G.H S 6 yPrime4 := (growth_iff_double_of_sq_eq hS).1 hY'
  subst hS e1 e2
  obtain ⟨P, hP⟩ : ∃ P, P = thirdConst * S ^ 4 + m1 * S ^ 2 + S ^ 3 * a1 + hLeOne18 + secondConst * S ^ 6 + S ^ 7 * a2 + S ^ 4 * hOneLeNorm4 +
      S ^ 4 * hLeOne18 ^ 2 + S ^ 2 * a2 ^ 2 := ⟨_, rfl⟩
  obtain ⟨U, hU⟩ : ∃ U, U = Y + m1 ^ 2 + S ^ 2 * a1 ^ 2 := ⟨_, rfl⟩
  obtain ⟨V, hV⟩ : ∃ V, V = yPrime4 + secondConst ^ 2 * S ^ 6 + S ^ 2 * hOneLeNorm4 ^ 2 := ⟨_, rfl⟩
  have hPH8 : G.H S 8 P := by rw [hP]; hh
  have hUH6 : G.H S 6 U := by rw [hU]; hh
  have hVH6 : G.H S 6 V := by rw [hV]; hh
  have key : S ^ 14 * U = S ^ 6 * P + V := by
    rw [hU, hV, hP]
    linear_combination -e + (S ^ 16 * a1 ^ 2 + S ^ 15 * a1 * m1 + S ^ 14 * m1 ^ 2 + S ^ 13 * a1 * hLeOne18 + S ^ 12 * hLeOne18 * m1 + S ^ 7 * a2 * secondConst + S ^ 5 * a2 * hOneLeNorm4 + S ^ 4 * hOneLeNorm4 * secondConst - yPrime4) * G.two
  have hn1 : U ∈ G.C := (cancel_mul_bound (n := 14) (j := 0) (hAdjoinTop5 14) hUH6 (by hh) key.symm).toC
  have hVEq : V = S ^ 6 * (P + S ^ 8 * U) := by linear_combination -key - S ^ 6 * P * G.two
  have hSumH8 : G.H S 8 (P + S ^ 8 * U) := (hPH8.add ((H.encoding_of_combined_input.pow 8).mul (H.constant_mem hn1))).mono (by norm_num)
  have hn2 : P + S ^ 8 * U ∈ G.C := (cancel_mul_bound (n := 6) (j := 0) (hAdjoinTop5 6) hSumH8 hVH6 hVEq).toC
  exact ⟨U, hn1, P + S ^ 8 * U, hn2, by rw [← hP]; linear_combination -(U * S ^ 8) * G.two⟩

theorem linear_coefficients_of_eighth_pow_relation (ht : S ∉ G.C) {m1 secondConst a1 hLeOne18 a2 hOneLeNorm4 thirdConst n1 nu_two2 : κ} (h1 : G.H S 1 a1) (hOnePrime : G.H S 1 hLeOne18)
    (h2 : G.H S 1 a2) (h2' : G.H S 1 hOneLeNorm4) (c1 : m1 ∈ G.C) (c2 : secondConst ∈ G.C) (hThirdConst : thirdConst ∈ G.C)
    (d1 : n1 ∈ G.C) (d2 : nu_two2 ∈ G.C)
    (e : thirdConst * S ^ 4 + m1 * S ^ 2 + S ^ 3 * a1 + hLeOne18 + secondConst * S ^ 6 + S ^ 7 * a2 + S ^ 4 * hOneLeNorm4 +
      S ^ 4 * hLeOne18 ^ 2 + S ^ 2 * a2 ^ 2 = n1 * S ^ 8 + nu_two2) :
    hLeOne18 = nu_two2 ∧ a2 = n1 * S ∧ m1 = 0 ∧ secondConst = 0 ∧ ∃ j ∈ G.C, a1 = j * S ∧ hOneLeNorm4 = j + thirdConst + n1 ^ 2 + nu_two2 ^ 2 := by
  have two := G.two
  obtain ⟨R, hR⟩ : ∃ R, R = thirdConst * S ^ 2 + m1 + S * a1 + secondConst * S ^ 4 + S ^ 5 * a2 + S ^ 2 * hOneLeNorm4 + S ^ 2 * hLeOne18 ^ 2 +
      a2 ^ 2 + n1 * S ^ 6 := ⟨_, rfl⟩
  have hRH6 : G.H S 6 R := by rw [hR]; hh
  have hSumEq : hLeOne18 + nu_two2 = S ^ 2 * R := by rw [hR]; linear_combination -e + (hLeOne18 - n1 * S ^ 8) * two
  have gb : G.H S 1 (hLeOne18 + nu_two2) := by hh
  have hPath := zero18 ht (hAdjoinTop5 2) hRH6 gb hSumEq (by norm_num)
  have hb1 : hLeOne18 = nu_two2 := by linear_combination hSumEq + S ^ 2 * hPath - nu_two2 * two
  have hExpand : thirdConst * S ^ 2 + m1 + S * a1 + secondConst * S ^ 4 + S ^ 5 * a2 + S ^ 2 * hOneLeNorm4 + S ^ 2 * nu_two2 ^ 2 + a2 ^ 2 +
      n1 * S ^ 6 = 0 := by rw [← hb1, ← hR]; exact hPath
  obtain ⟨g, hg⟩ : ∃ g, g = a2 + n1 * S := ⟨_, rfl⟩
  have hGH1 : G.H S 1 g := by rw [hg]; hh
  have e2 : thirdConst * S ^ 2 + m1 + S * a1 + secondConst * S ^ 4 + S ^ 2 * hOneLeNorm4 + S ^ 2 * nu_two2 ^ 2 + g ^ 2 + n1 ^ 2 * S ^ 2 =
      S ^ 5 * g := by
    rw [hg]; linear_combination hExpand + (a2 * n1 * S + n1 ^ 2 * S ^ 2 - S ^ 5 * a2 - n1 * S ^ 6) * two
  have hFour7 : G.H S 4 (thirdConst * S ^ 2 + m1 + S * a1 + secondConst * S ^ 4 + S ^ 2 * hOneLeNorm4 + S ^ 2 * nu_two2 ^ 2 + g ^ 2 +
      n1 ^ 2 * S ^ 2) := by hh
  have hPath5 := zero18 ht (hAdjoinTop5 5) hGH1 hFour7 e2 (by norm_num)
  have hATwoEq : a2 = n1 * S := by linear_combination -hg + hPath5 - n1 * S * two
  have hSumZero : thirdConst * S ^ 2 + m1 + S * a1 + secondConst * S ^ 4 + S ^ 2 * hOneLeNorm4 + S ^ 2 * nu_two2 ^ 2 + n1 ^ 2 * S ^ 2 = 0 := by
    linear_combination e2 + (S ^ 5 - g) * hPath5
  obtain ⟨X, hX⟩ : ∃ X, X = a1 + secondConst * S ^ 3 + S * (thirdConst + hOneLeNorm4 + nu_two2 ^ 2 + n1 ^ 2) := ⟨_, rfl⟩
  have hXH4 : G.H S 4 X := by rw [hX]; hh
  have hM1Eq : m1 = S * X := by
    rw [hX]; linear_combination hSumZero - (S * a1 + secondConst * S ^ 4 + S ^ 2 * (thirdConst + hOneLeNorm4 + nu_two2 ^ 2 + n1 ^ 2)) * two
  obtain ⟨hm1, hZeroAux⟩ := zero' ht c1 hXH4 hM1Eq
  obtain ⟨Z, hZDef⟩ : ∃ Z, Z = secondConst * S ^ 2 + thirdConst + hOneLeNorm4 + nu_two2 ^ 2 + n1 ^ 2 := ⟨_, rfl⟩
  have hZH2 : G.H S 2 Z := by rw [hZDef]; hh
  have eZ : a1 = S ^ 1 * Z := by
    rw [hZDef]; linear_combination hZeroAux - hX - (secondConst * S ^ 3 + S * (thirdConst + hOneLeNorm4 + nu_two2 ^ 2 + n1 ^ 2)) * two
  have hZMemC : Z ∈ G.C := (cancel_mul_bound (n := 1) (j := 0) (hAdjoinTop5 1) hZH2 h1 eZ).toC
  have hZSumEq : Z + thirdConst + hOneLeNorm4 + nu_two2 ^ 2 + n1 ^ 2 = S ^ 2 * secondConst := by
    linear_combination hZDef + (thirdConst + hOneLeNorm4 + nu_two2 ^ 2 + n1 ^ 2) * two
  have hZSumH1 : G.H S 1 (Z + thirdConst + hOneLeNorm4 + nu_two2 ^ 2 + n1 ^ 2) :=
    ((((H.constant_mem hZMemC).add (H.constant_mem hThirdConst)).add h2').add ((H.constant_mem d2).pow 2) |>.add ((H.constant_mem d1).pow 2)).mono (by norm_num)
  have hTopPath := zero18 ht (hAdjoinTop5 2) (H.constant_mem c2) hZSumH1 hZSumEq (by norm_num)
  exact ⟨hb1, hATwoEq, hm1, hTopPath, Z, hZMemC, by linear_combination eZ,
    by linear_combination -hZDef - S ^ 2 * hTopPath - (thirdConst + n1 ^ 2 + nu_two2 ^ 2) * two⟩

theorem quadratic_pair_of_three_splits (ht : t ∉ G.C) (hS : S ^ 2 = t) {q₁ q₂ m1 secondConst thirdConst y₁ yOnePrime y₂ y₂' Y yPrime4 : κ}
    (hq₁ : G.H t 2 q₁) (hq₂ : G.H t 2 q₂) (c1 : m1 ∈ G.C) (c2 : secondConst ∈ G.C) (hThirdConst : thirdConst ∈ G.C)
    (g₁ : G.H t 3 y₁) (g₁' : G.H t 3 yOnePrime) (g₂ : G.H t 3 y₂) (g₂' : G.H t 3 y₂') (hY : G.H t 3 Y) (hY' : G.H t 3 yPrime4)
    (b₁ : (q₁ + m1 * t) ^ 4 * t = t ^ 7 * y₁ + yOnePrime) (b₂ : (q₂ + secondConst * t) ^ 4 * t = t ^ 7 * y₂ + y₂')
    (e : t * (thirdConst * t ^ 4 + t ^ 2 * q₁ + t ^ 4 * q₂ + t ^ 4 * q₁ ^ 2 + q₂ ^ 2) = t ^ 7 * Y + yPrime4) :
    ∃ j ∈ G.C, ∃ j' ∈ G.C, ∃ n1 ∈ G.C, ∃ nu_two2 ∈ G.C, q₁ = j * t ^ 2 + nu_two2 ∧ q₂ = n1 * t ^ 2 + j' := by
  obtain ⟨a1, hLeOne18, h1, hOnePrime, e1⟩ := exists_linear_decomposition_over_sqrt ht hS hq₁ c1 g₁ g₁' b₁
  obtain ⟨a2, hOneLeNorm4, h2, h2', e2⟩ := exists_linear_decomposition_over_sqrt ht hS hq₂ c2 g₂ g₂' b₂
  rw [← hS] at e1 e2
  obtain ⟨n1, d1, nu_two2, d2, E⟩ := hStep17 hS h1 hOnePrime h2 h2' c1 c2 hThirdConst hY hY' e1 e2 e
  obtain ⟨hb1, hATwoEq, hm1, hTopPath, j, hj, hjProp, hb2⟩ := linear_coefficients_of_eighth_pow_relation (sqrt_not_mem_constants ht hS) h1 hOnePrime h2 h2' c1 c2 hThirdConst d1 d2 E
  refine ⟨j, hj, j + thirdConst + n1 ^ 2 + nu_two2 ^ 2, ?_, n1, d1, nu_two2, d2, ?_, ?_⟩
  · exact G.C.add_mem (G.C.add_mem (G.C.add_mem hj hThirdConst) (G.C.pow_mem d1 2)) (G.C.pow_mem d2 2)
  · rw [e1, ← hS, hm1, hjProp, hb1]; ring
  · rw [e2, ← hS, hTopPath, hATwoEq, hb2]; ring
end CharTwoValuedField

end ArithmeticCore.GaussNorm
