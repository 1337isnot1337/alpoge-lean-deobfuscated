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

theorem hStep17 (hS : S ^ 2 = t) {q₁ q₂ m1 rho_inv_mul_rho a1 b1 a2 b2 normalized Y chosenPoint : κ} (h1 : G.H S 1 a1) (hFirst : G.H S 1 b1)
    (h2 : G.H S 1 a2) (h2' : G.H S 1 b2) (c1 : m1 ∈ G.C) (c2 : rho_inv_mul_rho ∈ G.C) (hCompatR2 : normalized ∈ G.C)
    (hY : G.H t 3 Y) (hY' : G.H t 3 chosenPoint)
    (e1 : q₁ = m1 * S ^ 2 + S ^ 3 * a1 + b1) (e2 : q₂ = rho_inv_mul_rho * S ^ 2 + S ^ 3 * a2 + b2)
    (e : t * (normalized * t ^ 4 + t ^ 2 * q₁ + t ^ 4 * q₂ + t ^ 4 * q₁ ^ 2 + q₂ ^ 2) = t ^ 7 * Y + chosenPoint) :
    ∃ n1 ∈ G.C, ∃ nu_two2 ∈ G.C, normalized * S ^ 4 + m1 * S ^ 2 + S ^ 3 * a1 + b1 + rho_inv_mul_rho * S ^ 6 + S ^ 7 * a2 + S ^ 4 * b2 +
      S ^ 4 * b1 ^ 2 + S ^ 2 * a2 ^ 2 = n1 * S ^ 8 + nu_two2 := by
  have fixCoord : G.H S 6 Y := (growth_iff_double_of_sq_eq hS).1 hY
  have hSix7 : G.H S 6 chosenPoint := (growth_iff_double_of_sq_eq hS).1 hY'
  subst hS e1 e2
  obtain ⟨P, hP⟩ : ∃ P, P = normalized * S ^ 4 + m1 * S ^ 2 + S ^ 3 * a1 + b1 + rho_inv_mul_rho * S ^ 6 + S ^ 7 * a2 + S ^ 4 * b2 +
      S ^ 4 * b1 ^ 2 + S ^ 2 * a2 ^ 2 := ⟨_, rfl⟩
  obtain ⟨U, hU⟩ : ∃ U, U = Y + m1 ^ 2 + S ^ 2 * a1 ^ 2 := ⟨_, rfl⟩
  obtain ⟨V, hV⟩ : ∃ V, V = chosenPoint + rho_inv_mul_rho ^ 2 * S ^ 6 + S ^ 2 * b2 ^ 2 := ⟨_, rfl⟩
  have matrixBlock_conj : G.H S 8 P := by rw [hP]; hh
  have hMemAux3 : G.H S 6 U := by rw [hU]; hh
  have hRangeStable : G.H S 6 V := by rw [hV]; hh
  have key : S ^ 14 * U = S ^ 6 * P + V := by
    rw [hU, hV, hP]
    linear_combination -e + (S ^ 16 * a1 ^ 2 + S ^ 15 * a1 * m1 + S ^ 14 * m1 ^ 2 + S ^ 13 * a1 * b1 + S ^ 12 * b1 * m1 + S ^ 7 * a2 * rho_inv_mul_rho + S ^ 5 * a2 * b2 + S ^ 4 * b2 * rho_inv_mul_rho - chosenPoint) * G.two
  have hn1 : U ∈ G.C := (cancel_mul_bound (n := 14) (j := 0) (hAdjoinTop5 14) hMemAux3 (by hh) key.symm).toC
  have hEq9 : V = S ^ 6 * (P + S ^ 8 * U) := by linear_combination -key - S ^ 6 * P * G.two
  have scaleMat : G.H S 8 (P + S ^ 8 * U) := (matrixBlock_conj.add ((H.encoding_of_combined_input.pow 8).mul (H.constant_mem hn1))).mono (by norm_num)
  have hn2 : P + S ^ 8 * U ∈ G.C := (cancel_mul_bound (n := 6) (j := 0) (hAdjoinTop5 6) scaleMat hRangeStable hEq9).toC
  exact ⟨U, hn1, P + S ^ 8 * U, hn2, by rw [← hP]; linear_combination -(U * S ^ 8) * G.two⟩

theorem linear_coefficients_of_eighth_pow_relation (ht : S ∉ G.C) {m1 rho_inv_mul_rho a1 b1 a2 b2 normalized n1 nu_two2 : κ} (h1 : G.H S 1 a1) (hFirst : G.H S 1 b1)
    (h2 : G.H S 1 a2) (h2' : G.H S 1 b2) (c1 : m1 ∈ G.C) (c2 : rho_inv_mul_rho ∈ G.C) (hCompatR2 : normalized ∈ G.C)
    (d1 : n1 ∈ G.C) (d2 : nu_two2 ∈ G.C)
    (e : normalized * S ^ 4 + m1 * S ^ 2 + S ^ 3 * a1 + b1 + rho_inv_mul_rho * S ^ 6 + S ^ 7 * a2 + S ^ 4 * b2 +
      S ^ 4 * b1 ^ 2 + S ^ 2 * a2 ^ 2 = n1 * S ^ 8 + nu_two2) :
    b1 = nu_two2 ∧ a2 = n1 * S ∧ m1 = 0 ∧ rho_inv_mul_rho = 0 ∧ ∃ j ∈ G.C, a1 = j * S ∧ b2 = j + normalized + n1 ^ 2 + nu_two2 ^ 2 := by
  have two := G.two
  obtain ⟨R, hR⟩ : ∃ R, R = normalized * S ^ 2 + m1 + S * a1 + rho_inv_mul_rho * S ^ 4 + S ^ 5 * a2 + S ^ 2 * b2 + S ^ 2 * b1 ^ 2 +
      a2 ^ 2 + n1 * S ^ 6 := ⟨_, rfl⟩
  have scaleMatReal : G.H S 6 R := by rw [hR]; hh
  have inverseStageScale : b1 + nu_two2 = S ^ 2 * R := by rw [hR]; linear_combination -e + (b1 - n1 * S ^ 8) * two
  have gb : G.H S 1 (b1 + nu_two2) := by hh
  have hRNonneg3 := zero18 ht (hAdjoinTop5 2) scaleMatReal gb inverseStageScale (by norm_num)
  have hb1 : b1 = nu_two2 := by linear_combination inverseStageScale + S ^ 2 * hRNonneg3 - nu_two2 * two
  have pairedWordEquiv : normalized * S ^ 2 + m1 + S * a1 + rho_inv_mul_rho * S ^ 4 + S ^ 5 * a2 + S ^ 2 * b2 + S ^ 2 * nu_two2 ^ 2 + a2 ^ 2 +
      n1 * S ^ 6 = 0 := by rw [← hb1, ← hR]; exact hRNonneg3
  obtain ⟨g, hg⟩ : ∃ g, g = a2 + n1 * S := ⟨_, rfl⟩
  have hOne6 : G.H S 1 g := by rw [hg]; hh
  have e2 : normalized * S ^ 2 + m1 + S * a1 + rho_inv_mul_rho * S ^ 4 + S ^ 2 * b2 + S ^ 2 * nu_two2 ^ 2 + g ^ 2 + n1 ^ 2 * S ^ 2 =
      S ^ 5 * g := by
    rw [hg]; linear_combination pairedWordEquiv + (a2 * n1 * S + n1 ^ 2 * S ^ 2 - S ^ 5 * a2 - n1 * S ^ 6) * two
  have hFour7 : G.H S 4 (normalized * S ^ 2 + m1 + S * a1 + rho_inv_mul_rho * S ^ 4 + S ^ 2 * b2 + S ^ 2 * nu_two2 ^ 2 + g ^ 2 +
      n1 ^ 2 * S ^ 2) := by hh
  have hStepAux5 := zero18 ht (hAdjoinTop5 5) hOne6 hFour7 e2 (by norm_num)
  have haAux6 : a2 = n1 * S := by linear_combination -hg + hStepAux5 - n1 * S * two
  have exists_approx_zero : normalized * S ^ 2 + m1 + S * a1 + rho_inv_mul_rho * S ^ 4 + S ^ 2 * b2 + S ^ 2 * nu_two2 ^ 2 + n1 ^ 2 * S ^ 2 = 0 := by
    linear_combination e2 + (S ^ 5 - g) * hStepAux5
  obtain ⟨X, hX⟩ : ∃ X, X = a1 + rho_inv_mul_rho * S ^ 3 + S * (normalized + b2 + nu_two2 ^ 2 + n1 ^ 2) := ⟨_, rfl⟩
  have hFixX : G.H S 4 X := by rw [hX]; hh
  have e3 : m1 = S * X := by
    rw [hX]; linear_combination exists_approx_zero - (S * a1 + rho_inv_mul_rho * S ^ 4 + S ^ 2 * (normalized + b2 + nu_two2 ^ 2 + n1 ^ 2)) * two
  obtain ⟨hm1, hNonneg7⟩ := zero' ht c1 hFixX e3
  obtain ⟨Z, hZProp2⟩ : ∃ Z, Z = rho_inv_mul_rho * S ^ 2 + normalized + b2 + nu_two2 ^ 2 + n1 ^ 2 := ⟨_, rfl⟩
  have hFixZ : G.H S 2 Z := by rw [hZProp2]; hh
  have eZ : a1 = S ^ 1 * Z := by
    rw [hZProp2]; linear_combination hNonneg7 - hX - (rho_inv_mul_rho * S ^ 3 + S * (normalized + b2 + nu_two2 ^ 2 + n1 ^ 2)) * two
  have hDataZ : Z ∈ G.C := (cancel_mul_bound (n := 1) (j := 0) (hAdjoinTop5 1) hFixZ h1 eZ).toC
  have hWEq4 : Z + normalized + b2 + nu_two2 ^ 2 + n1 ^ 2 = S ^ 2 * rho_inv_mul_rho := by
    linear_combination hZProp2 + (normalized + b2 + nu_two2 ^ 2 + n1 ^ 2) * two
  have gamma3 : G.H S 1 (Z + normalized + b2 + nu_two2 ^ 2 + n1 ^ 2) :=
    ((((H.constant_mem hDataZ).add (H.constant_mem hCompatR2)).add h2').add ((H.constant_mem d2).pow 2) |>.add ((H.constant_mem d1).pow 2)).mono (by norm_num)
  have hHalfBound := zero18 ht (hAdjoinTop5 2) (H.constant_mem c2) gamma3 hWEq4 (by norm_num)
  exact ⟨hb1, haAux6, hm1, hHalfBound, Z, hDataZ, by linear_combination eZ,
    by linear_combination -hZProp2 - S ^ 2 * hHalfBound - (normalized + n1 ^ 2 + nu_two2 ^ 2) * two⟩

theorem quadratic_pair_of_three_splits (ht : t ∉ G.C) (hS : S ^ 2 = t) {q₁ q₂ m1 rho_inv_mul_rho normalized y₁ liftedFamily y₂ y₂' Y chosenPoint : κ}
    (hq₁ : G.H t 2 q₁) (hq₂ : G.H t 2 q₂) (c1 : m1 ∈ G.C) (c2 : rho_inv_mul_rho ∈ G.C) (hCompatR2 : normalized ∈ G.C)
    (g₁ : G.H t 3 y₁) (g₁' : G.H t 3 liftedFamily) (g₂ : G.H t 3 y₂) (g₂' : G.H t 3 y₂') (hY : G.H t 3 Y) (hY' : G.H t 3 chosenPoint)
    (b₁ : (q₁ + m1 * t) ^ 4 * t = t ^ 7 * y₁ + liftedFamily) (b₂ : (q₂ + rho_inv_mul_rho * t) ^ 4 * t = t ^ 7 * y₂ + y₂')
    (e : t * (normalized * t ^ 4 + t ^ 2 * q₁ + t ^ 4 * q₂ + t ^ 4 * q₁ ^ 2 + q₂ ^ 2) = t ^ 7 * Y + chosenPoint) :
    ∃ j ∈ G.C, ∃ j' ∈ G.C, ∃ n1 ∈ G.C, ∃ nu_two2 ∈ G.C, q₁ = j * t ^ 2 + nu_two2 ∧ q₂ = n1 * t ^ 2 + j' := by
  obtain ⟨a1, b1, h1, hFirst, e1⟩ := exists_linear_decomposition_over_sqrt ht hS hq₁ c1 g₁ g₁' b₁
  obtain ⟨a2, b2, h2, h2', e2⟩ := exists_linear_decomposition_over_sqrt ht hS hq₂ c2 g₂ g₂' b₂
  rw [← hS] at e1 e2
  obtain ⟨n1, d1, nu_two2, d2, E⟩ := hStep17 hS h1 hFirst h2 h2' c1 c2 hCompatR2 hY hY' e1 e2 e
  obtain ⟨hb1, haAux6, hm1, hHalfBound, j, hj, hA7, hb2⟩ := linear_coefficients_of_eighth_pow_relation (sqrt_not_mem_constants ht hS) h1 hFirst h2 h2' c1 c2 hCompatR2 d1 d2 E
  refine ⟨j, hj, j + normalized + n1 ^ 2 + nu_two2 ^ 2, ?_, n1, d1, nu_two2, d2, ?_, ?_⟩
  · exact G.C.add_mem (G.C.add_mem (G.C.add_mem hj hCompatR2) (G.C.pow_mem d1 2)) (G.C.pow_mem d2 2)
  · rw [e1, ← hS, hm1, hA7, hb1]; ring
  · rw [e2, ← hS, hHalfBound, haAux6, hb2]; ring
end CharTwoValuedField

end ArithmeticCore.GaussNorm
