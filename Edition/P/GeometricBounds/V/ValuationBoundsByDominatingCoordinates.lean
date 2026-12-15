/- Reading edition
Selects a coordinate whose valuation dominates one and all chart parameters, then combines
multiplicative inequalities to derive two valuation estimates.
-/

import P.Vojta.G.GrowthIterationAndJumpClosure
import P.Vojta.B.BoundedIntegerPolynomialClosure
import P.Arithmetic.D.DegreeBoundFromInvertedCoordinate
import P.Arithmetic.V.ValuativeTracePolynomiality
import P.Arithmetic.I.InvertingIndependentCoordinates
import P.GeometricBounds.D.DivisorialSectionBoundsAndSeparation

noncomputable section

namespace ArithmeticCore.MilnorWood2.Cone

open MvPolynomial Module ArithmeticCore.V ArithmeticCore.V.Vojta CombinedExplicitBoundsForm
open MvPolynomial Module ArithmeticCore.V ArithmeticCore.V.Vojta CombinedExplicitBoundsForm

namespace valuation_bounds_of_coordinate_bounds

theorem pow_mul_le_of_dominating_factor {Γ : Type*} [LinearOrderedCommGroupWithZero Γ] {a b Y V D : Γ} {m e L : ℕ}
    (hY : 1 ≤ Y) (hA : a * (Y * b) ≤ V ^ m) (hD : D ≤ Y ^ e) (heLeL : e ≤ L) :
    a ^ L * (b ^ L * D) ≤ V ^ (m * L) :=
  calc a ^ L * (b ^ L * D) ≤ a ^ L * (b ^ L * Y ^ L) :=
        mul_le_mul' le_rfl (mul_le_mul' le_rfl (hD.trans (pow_le_pow_right' hY heLeL)))
    _ = (a * (Y * b)) ^ L := by rw [mul_pow, mul_pow]; ac_rfl
    _ ≤ (V ^ m) ^ L := pow_le_pow_left' hA L
    _ = V ^ (m * L) := (pow_mul _ _ _).symm

theorem pow_mul_le_of_scaled_bounds {Γ : Type*} [LinearOrderedCommGroupWithZero Γ] {a b Y D p W W' W₀ : Γ}
    {m e n k : ℕ} (hk : k = e + 2 * n * m) (hA : a * (Y * b) ≤ W' ^ m)
    (hD : a * (D * b) ≤ Y ^ e) (h3 : p * W' ≤ W₀) (hx : p ^ (k + 1) * W ≠ 0)
    (h4 : (p ^ (k + 1) * W)⁻¹ ≤ Y ^ (2 * n)) (h5 : p * W ≤ W₀) :
    a ^ (k + 1) * (b ^ (k + 1) * D) ≤ W₀ ^ (m * (k + 1)) := by
  have h1 : 1 ≤ Y ^ (2 * n) * (p ^ (k + 1) * W) := by
    calc (1 : Γ) = (p ^ (k + 1) * W)⁻¹ * (p ^ (k + 1) * W) := (inv_mul_cancel₀ hx).symm
      _ ≤ Y ^ (2 * n) * (p ^ (k + 1) * W) := mul_le_mul' h4 le_rfl
  have hX : 1 ≤ (Y ^ (2 * n) * p ^ k * W₀) ^ m := by
    apply one_le_pow_of_one_le'
    calc (1 : Γ) ≤ Y ^ (2 * n) * (p ^ (k + 1) * W) := h1
      _ = Y ^ (2 * n) * p ^ k * (p * W) := by rw [pow_succ]; ac_rfl
      _ ≤ Y ^ (2 * n) * p ^ k * W₀ := mul_le_mul' le_rfl h5
  have hYPowSplit : Y ^ k = Y ^ e * Y ^ (2 * n * m) := by rw [hk, pow_add]
  have e1 : (Y ^ (2 * n) * p ^ k * W₀) ^ m = Y ^ (2 * n * m) * p ^ (m * k) * W₀ ^ m := by
    rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, mul_comm k m]
  have e2 : (a * (Y * b)) ^ k = a ^ k * Y ^ e * Y ^ (2 * n * m) * b ^ k := by
    rw [mul_pow, mul_pow, hYPowSplit]; ac_rfl
  calc a ^ (k + 1) * (b ^ (k + 1) * D) = (a * b) ^ k * (a * (D * b)) := by
        rw [pow_succ, pow_succ, mul_pow]; ac_rfl
    _ ≤ (a * b) ^ k * Y ^ e := mul_le_mul' le_rfl hD
    _ = (a * b) ^ k * Y ^ e * 1 := (mul_one _).symm
    _ ≤ (a * b) ^ k * Y ^ e * (Y ^ (2 * n) * p ^ k * W₀) ^ m := mul_le_mul' le_rfl hX
    _ = (a * (Y * b)) ^ k * ((p ^ m) ^ k * W₀ ^ m) := by
        rw [e1, e2, ← pow_mul p m k, mul_pow a b]; ac_rfl
    _ ≤ (W' ^ m) ^ k * ((p ^ m) ^ k * W₀ ^ m) := mul_le_mul' (pow_le_pow_left' hA k) le_rfl
    _ = (p * W') ^ (m * k) * W₀ ^ m := by
        rw [← mul_assoc, ← mul_pow, ← mul_pow, ← pow_mul, mul_comm W' p]
    _ ≤ W₀ ^ (m * k) * W₀ ^ m := mul_le_mul' (pow_le_pow_left' h3 _) le_rfl
    _ = W₀ ^ (m * (k + 1)) := by rw [← pow_add, mul_add, mul_one]

theorem exists_dominating_coordinate {n : ℕ} (P : SectionProblem n) (C : Extension5 P.B) (O : ValuationSubring C.Y.K) :
    ∃ i, 1 ≤ O.valuation (C.ι (P.y i)) ∧
      ∀ l, O.valuation (C.Y.τ l) ≤ O.valuation (C.ι (P.y i)) := by
  have : Nonempty (Fin P.N) := by
    obtain ⟨i, _⟩ := P.one
    exact ⟨i⟩
  obtain ⟨i, hi⟩ := Finite.exists_max (fun j => O.valuation (C.ι (P.y j)))
  refine ⟨i, ?_, fun l => ?_⟩
  · obtain ⟨j, hj⟩ := P.one
    have := hi j
    rwa [hj, map_one, map_one] at this
  · obtain ⟨j, hj⟩ := P.basis l
    have := hi j
    rw [hj] at this
    rw [← C.map]
    exact this

end valuation_bounds_of_coordinate_bounds

theorem valuation_bounds_of_coordinate_bounds : PoweredReductionFromVolumeFacts := by
  intro hDL n e P b Δ hb hΔ
  refine ⟨fun C hC O hOMem7 hOAdmissible => ?_, fun C hC O hOMem7 hOAdmissible => ?_⟩
  · obtain ⟨i, hi1, hiSpec2⟩ := valuation_bounds_of_coordinate_bounds.exists_dominating_coordinate P C O
    obtain ⟨u, hu⟩ := (hb i).1 C hC O hOMem7 hOAdmissible
    have hD := (hΔ C hC O hOAdmissible).1 _ hi1 hiSpec2
    refine ⟨u, ?_⟩
    unfold DifferentialField.Le at hu ⊢
    simp only [map_mul, map_pow] at hu hD ⊢
    exact valuation_bounds_of_coordinate_bounds.pow_mul_le_of_dominating_factor hi1 hu hD (by omega)
  · obtain ⟨i, hi1, hiSpec2⟩ := valuation_bounds_of_coordinate_bounds.exists_dominating_coordinate P C O
    have hSubC := P.sub hC
    have hD1 := (hΔ C hSubC O hOAdmissible).1 _ hi1 hiSpec2
    have hDSecond := (hΔ C hSubC O hOAdmissible).2 _ hi1 hiSpec2
    obtain ⟨u, hu, hle | ⟨π, hPiMem17, hPiCond, hPiBound5⟩⟩ := (hb i).2 C hC O hOAdmissible
    · refine ⟨u, hu, ?_⟩
      unfold DifferentialField.Le at hle ⊢
      simp only [map_mul, map_pow] at hle hD1 ⊢
      exact valuation_bounds_of_coordinate_bounds.pow_mul_le_of_dominating_factor hi1 hle hD1 (by omega)
    · have hPiNeZero2 : π ≠ 0 := by
        rintro rfl
        simp at hPiCond
      obtain ⟨u₀, hu0Mem, h0⟩ := (hDL n C.Y O).2.2 π hPiNeZero2 hOMem7 hPiMem17
      obtain ⟨u', hu'⟩ := (hb i).1 C hSubC O hOMem7 hOAdmissible
      refine ⟨u₀, hu0Mem, ?_⟩
      have h3 := h0 u'
      have h5 := h0 u
      have h4 := hPiBound5 _ hi1 hiSpec2
      have hx : O.valuation (π ^ (e + 2 * n * P.m + 1) * placeVolumeSum C.Y.D u) ≠ 0 :=
        (Valuation.ne_zero_iff _).2 hPiCond
      unfold DifferentialField.Le at hu' h3 h5 ⊢
      simp only [map_mul, map_pow, map_inv₀, pow_one] at hu' h3 h5 h4 hx hDSecond ⊢
      exact valuation_bounds_of_coordinate_bounds.pow_mul_le_of_scaled_bounds rfl hu' hDSecond h3 hx h4 h5

end ArithmeticCore.MilnorWood2.Cone
