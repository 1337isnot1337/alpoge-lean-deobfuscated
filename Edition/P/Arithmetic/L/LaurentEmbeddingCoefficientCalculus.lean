/- Reading edition
Computes Laurent coefficients under an embedding sending z to the series variable,
covering powers, shifts by zᵐ, scalars, order factorization, and finite Taylor expansion
with integral remainder.
-/

import P.Arithmetic.F.FrameDerivationAtUniformizer

namespace ArithmeticCore.ValuedFunctionFields.LaurentTruncation.LaurentEmbedding

variable {k F : Type} [Field k] [Field F] [Algebra k F]

theorem uniformizer_ne_zero7 (φ : F →ₐ[k] LaurentSeries k) {z : F}
    (hz : φ z = HahnSeries.single 1 1) : z ≠ 0 := by
  intro h
  have h1 := congrArg (fun s : LaurentSeries k => s.coeff 1) hz
  simp [h] at h1

theorem coeff_zpow_uniformizer2 (φ : F →ₐ[k] LaurentSeries k) {z : F}
    (hz : φ z = HahnSeries.single 1 1) (m i : ℤ) :
    (φ (z ^ m)).coeff i = if i = m then 1 else 0 := by
  rw [map_zpow₀, hz, ← RatFunc.single_zpow, HahnSeries.coeff_single]
  split_ifs <;> rfl

theorem coeff_pow_uniformizer (φ : F →ₐ[k] LaurentSeries k) {z : F}
    (hz : φ z = HahnSeries.single 1 1) (m : ℕ) (i : ℤ) :
    (φ (z ^ m)).coeff i = if i = m then 1 else 0 := by
  rw [← zpow_natCast, coeff_zpow_uniformizer2 φ hz]

theorem coeff_mul_zpow (φ : F →ₐ[k] LaurentSeries k) {z : F}
    (hz : φ z = HahnSeries.single 1 1) (x : F) (m i : ℤ) :
    (φ (x * z ^ m)).coeff i = (φ x).coeff (i - m) := by
  rw [map_mul, map_zpow₀, hz, ← RatFunc.single_zpow, HahnSeries.coeff_mul_single, mul_one]

theorem coeff_zpow_mul (φ : F →ₐ[k] LaurentSeries k) {z : F}
    (hz : φ z = HahnSeries.single 1 1) (x : F) (m i : ℤ) :
    (φ (z ^ m * x)).coeff i = (φ x).coeff (i - m) := by
  rw [mul_comm, coeff_mul_zpow φ hz]

theorem coeff_pow_mul (φ : F →ₐ[k] LaurentSeries k) {z : F}
    (hz : φ z = HahnSeries.single 1 1) (x : F) (m : ℕ) (i : ℤ) :
    (φ (z ^ m * x)).coeff i = (φ x).coeff (i - m) := by
  rw [← zpow_natCast, coeff_zpow_mul φ hz]

theorem coeff_smul2 (φ : F →ₐ[k] LaurentSeries k) (c : k) (y : F) (i : ℤ) :
    (φ (c • y)).coeff i = c * (φ y).coeff i := by
  have h : algebraMap k (LaurentSeries k) c = HahnSeries.single (0 : ℤ) c := by
    rw [LaurentSeries.algebraMap_apply, HahnSeries.C_apply]
  rw [Algebra.smul_def, map_mul, AlgHom.commutes, h, HahnSeries.coeff_single_mul, sub_zero]

variable (P : Place5 k F)

theorem exists_eq_zpow_mul_of_coeff_eq_zero (φ : F →ₐ[k] LaurentSeries k) {z : F}
    (hz : φ z = HahnSeries.single 1 1) (hR : ∀ x : F, x ∈ P.R ↔ ∀ i < 0, (φ x).coeff i = 0)
    {x : F} (n : ℤ) (h : ∀ i < n, (φ x).coeff i = 0) : ∃ r ∈ P.R, x = z ^ n * r := by
  have hPhiZ := uniformizer_ne_zero7 φ hz
  refine ⟨x * z ^ (-n), (hR _).2 fun i hi => ?_, ?_⟩
  · rw [coeff_mul_zpow φ hz]
    exact h _ (by omega)
  · rw [zpow_neg]
    field_simp

theorem coeff_zpow_mul_below (φ : F →ₐ[k] LaurentSeries k) {z : F}
    (hz : φ z = HahnSeries.single 1 1) (hR : ∀ x : F, x ∈ P.R ↔ ∀ i < 0, (φ x).coeff i = 0)
    {r : F} (hr : r ∈ P.R) {n i : ℤ} (hi : i < n) : (φ (z ^ n * r)).coeff i = 0 := by
  rw [coeff_zpow_mul φ hz]
  exact (hR r).1 hr _ (by omega)

theorem exists_taylor_remainder (φ : F →ₐ[k] LaurentSeries k) {z : F}
    (hz : φ z = HahnSeries.single 1 1) (hR : ∀ x : F, x ∈ P.R ↔ ∀ i < 0, (φ x).coeff i = 0)
    {x : F} (hx : x ∈ P.R) (K : ℕ) :
    ∃ r ∈ P.R, x = ∑ j ∈ Finset.range K, (φ x).coeff j • z ^ j + z ^ K * r := by
  obtain ⟨r, hr, he⟩ := exists_eq_zpow_mul_of_coeff_eq_zero P φ hz hR (x := x - ∑ j ∈ Finset.range K,
    (φ x).coeff j • z ^ j) K (fun i hi => by
      rw [map_sub, HahnSeries.coeff_sub, map_sum, HahnSeries.coeff_sum]
      simp only [coeff_smul2, coeff_pow_uniformizer φ hz, mul_ite,
        mul_one, mul_zero]
      by_cases h0 : 0 ≤ i
      · have hmem : i.toNat ∈ Finset.range K := Finset.mem_range.2 (by omega)
        rw [Finset.sum_eq_single_of_mem i.toNat hmem (fun b _ hb => ite_eq_right_iff.2 (fun h => by omega)),
          ite_eq_left_iff.2 (fun h => absurd (by omega) h), Int.toNat_of_nonneg h0, sub_self]
      · rw [(hR x).1 hx i (by omega), Finset.sum_eq_zero (fun b _ => ite_eq_right_iff.2 (fun h => by omega)),
          sub_zero])
  refine ⟨r, hr, ?_⟩
  rw [zpow_natCast] at he
  rw [← he]
  ring

end ArithmeticCore.ValuedFunctionFields.LaurentTruncation.LaurentEmbedding
