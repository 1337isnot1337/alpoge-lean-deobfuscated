/- Reading edition
Characterises valuation units, shows a power of a nonzero algebraic element times a
constant is a unit, and compares real roots to prove a valuation extension statement.
-/

import P.Arithmetic.F.FiniteSumAndChartLemmas

namespace ArithmeticCore.ValuedFunctionFields.GluingAndGenusBound

open Polynomial
open scoped NNReal

theorem val_eq_one_iff {R Γ : Type} [Field R] [LinearOrderedCommGroupWithZero Γ] (u : Valuation R Γ) {x : R}
    (hx : x ≠ 0) : u x = 1 ↔ u x ≤ 1 ∧ u x⁻¹ ≤ 1 := by
  constructor
  · intro h
    simp [map_inv₀, h]
  · rintro ⟨h1, h2⟩
    refine le_antisymm h1 ?_
    calc (1 : Γ) = u x * u x⁻¹ := by rw [← map_mul, mul_inv_cancel₀ hx, map_one]
      _ ≤ u x * 1 := mul_le_mul' le_rfl h2
      _ = u x := mul_one _

theorem exists_pow_scaled_unit {K E Γ : Type} [Field K] [Field E] [Algebra K E] [LinearOrderedCommGroupWithZero Γ]
    (u : Valuation E Γ) {a : E} (ha : a ≠ 0) (halg : IsAlgebraic K a) :
    ∃ n : ℕ, 0 < n ∧ ∃ c : K, c ≠ 0 ∧ u (a ^ n * algebraMap K E c) = 1 := by
  classical
  obtain ⟨p, hp0, hpa⟩ := halg
  rw [aeval_eq_sum_range] at hpa
  let t : ℕ → E := fun j => p.coeff j • a ^ j
  have hs : p.support.Nonempty := support_nonempty.mpr hp0
  obtain ⟨jMax, hj1, hmax⟩ := Finset.exists_max_image p.support (fun j => u (t j)) hs
  have hc1 : p.coeff jMax ≠ 0 := mem_support_iff.mp hj1
  have hTMaxNe : t jMax ≠ 0 := by simp [t, Algebra.smul_def, hc1, ha]
  have hu1 : u (t jMax) ≠ 0 := (Valuation.ne_zero_iff u).mpr hTMaxNe
  by_contra hno
  push_neg at hno
  have hlt : ∀ j ∈ p.support.erase jMax, u (t j) < u (t jMax) := by
    intro j hj
    obtain ⟨hNe, hj⟩ := Finset.mem_erase.mp hj
    have hc : p.coeff j ≠ 0 := mem_support_iff.mp hj
    have hTjNe : t j ≠ 0 := by simp [t, Algebra.smul_def, hc, ha]
    refine lt_of_le_of_ne (hmax j hj) fun heq => ?_
    have hRatio : u (t jMax / t j) = 1 := by rw [map_div₀, heq, div_self hu1]
    rcases lt_or_gt_of_ne hNe with h | h
    · refine hno (jMax - j) (Nat.sub_pos_of_lt h) (p.coeff jMax / p.coeff j) (div_ne_zero hc1 hc) ?_
      rw [← hRatio]
      congr 1
      have : a ^ jMax = a ^ (jMax - j) * a ^ j := by rw [← pow_add, Nat.sub_add_cancel h.le]
      simp only [t, Algebra.smul_def, this, map_div₀]
      field_simp
    · refine hno (j - jMax) (Nat.sub_pos_of_lt h) (p.coeff j / p.coeff jMax) (div_ne_zero hc hc1) ?_
      have hRatioInv : u (t j / t jMax) = 1 := by rw [map_div₀, heq, div_self hu1]
      rw [← hRatioInv]
      congr 1
      have : a ^ j = a ^ (j - jMax) * a ^ jMax := by rw [← pow_add, Nat.sub_add_cancel h.le]
      simp only [t, Algebra.smul_def, this, map_div₀]
      field_simp
  have hsum : ∑ j ∈ p.support, t j = 0 := by
    rw [← hpa]
    refine Finset.sum_subset (supp_subset_range_natDegree_succ) fun j _ hj => ?_
    simp [t, notMem_support_iff.mp hj]
  rw [← Finset.add_sum_erase _ _ hj1] at hsum
  have hSumLt := Valuation.map_sum_lt u hu1 hlt
  have := Valuation.map_add_eq_of_lt_left u hSumLt
  rw [hsum, map_zero] at this
  exact hu1 this.symm

theorem rpow_inv_eq_of_pow_eq {x y : ℝ≥0} {n m : ℕ} (hn : 0 < n) (hm : 0 < m) (h : x ^ m = y ^ n) :
    x ^ ((n : ℝ)⁻¹) = y ^ ((m : ℝ)⁻¹) := by
  have key : ∀ (z : ℝ≥0) (a b : ℕ), 0 < a → 0 < b →
      z ^ ((a : ℝ)⁻¹) = (z ^ b) ^ (((a * b : ℕ) : ℝ)⁻¹) := by
    intro z a b ha hb
    have ha' : (a : ℝ) ≠ 0 := by positivity
    have hb' : (b : ℝ) ≠ 0 := by positivity
    rw [← NNReal.rpow_natCast, ← NNReal.rpow_mul]
    congr 1
    push_cast
    field_simp
  rw [key x n m hn hm, h, key y m n hm hn, mul_comm n m]

theorem valuation_extension_holds : AlgebraicExtensionStep := by
  intro K E _ _ _ _ v
  classical
  obtain ⟨A, hA, hloc⟩ := IsLocalRing.exists_factor_valuationRing
    ((algebraMap K E).comp v.valuationSubring.subtype)
  set u := A.valuation with huDef
  have hle : ∀ k : K, u (algebraMap K E k) ≤ 1 ↔ v k ≤ 1 := by
    intro k
    constructor
    · intro h
      by_contra hWitness
      push_neg at hWitness
      have hKNe : k ≠ 0 := by rintro rfl; simp at hWitness
      have hi : v k⁻¹ ≤ 1 := by rw [map_inv₀]; exact inv_le_one_of_one_le₀ hWitness.le
      let x : v.valuationSubring := ⟨k⁻¹, hi⟩
      have hu : IsUnit (((algebraMap K E).comp v.valuationSubring.subtype).codRestrict A.toSubring hA x) := by
        refine IsUnit.of_mul_eq_one ⟨algebraMap K E k, (A.valuation_le_one_iff _).mp h⟩ ?_
        ext
        change algebraMap K E k⁻¹ * algebraMap K E k = 1
        rw [← map_mul, inv_mul_cancel₀ hKNe, map_one]
      obtain ⟨w, hw⟩ := IsLocalHom.map_nonunit x hu
      have h1 : ((w⁻¹ : (v.valuationSubring)ˣ) : K) * k⁻¹ = 1 := by
        have := congrArg (fun z : v.valuationSubring => (z : K)) w.inv_mul
        simpa [hw, x] using this
      have h2 : ((w⁻¹ : (v.valuationSubring)ˣ) : K) = k := (mul_inv_eq_one₀ hKNe).mp h1
      have h3 : v ((w⁻¹ : (v.valuationSubring)ˣ) : K) ≤ 1 := (w⁻¹ : (v.valuationSubring)ˣ).1.2
      rw [h2] at h3
      exact absurd h3 (not_le.mpr hWitness)
    · intro h
      exact (A.valuation_le_one_iff _).mpr (hA ⟨k, h⟩)
  have heq1 : ∀ k : K, k ≠ 0 → (u (algebraMap K E k) = 1 ↔ v k = 1) := by
    intro k hk
    rw [val_eq_one_iff u ((_root_.map_ne_zero _).mpr hk), val_eq_one_iff v hk, ← map_inv₀, hle, hle]
  have hrep : ∀ a : E, a ≠ 0 → ∀ (n : ℕ) (c : K) (m : ℕ) (c' : K), 0 < n → c ≠ 0 → u (a ^ n * algebraMap K E c) = 1 →
      0 < m → c' ≠ 0 → u (a ^ m * algebraMap K E c') = 1 → (v c)⁻¹ ^ ((n : ℝ)⁻¹) = (v c')⁻¹ ^ ((m : ℝ)⁻¹) := by
    intro a ha n c m c' hn hc h1 hm hc' h2
    apply rpow_inv_eq_of_pow_eq hn hm
    have h3 : u (algebraMap K E (c ^ m / c' ^ n)) = 1 := by
      have : algebraMap K E (c ^ m / c' ^ n) = (a ^ n * algebraMap K E c) ^ m / (a ^ m * algebraMap K E c') ^ n := by
        rw [map_div₀, map_pow, map_pow, mul_pow, mul_pow, ← pow_mul, ← pow_mul, mul_comm m n]
        field_simp
      rw [this, map_div₀, map_pow, map_pow, h1, h2, one_pow, one_pow, div_one]
    rw [heq1 _ (div_ne_zero (pow_ne_zero _ hc) (pow_ne_zero _ hc')), map_div₀, map_pow, map_pow,
      div_eq_one_iff_eq (pow_ne_zero _ ((Valuation.ne_zero_iff v).mpr hc'))] at h3
    rw [inv_pow, inv_pow, h3]
  have hex : ∀ a : E, a ≠ 0 → ∃ n : ℕ, 0 < n ∧ ∃ c : K, c ≠ 0 ∧ u (a ^ n * algebraMap K E c) = 1 :=
    fun a ha => exists_pow_scaled_unit u ha (Algebra.IsAlgebraic.isAlgebraic a)
  choose! N hN C hC hUnitPow5 using hex
  let W : E → ℝ≥0 := fun a => if a = 0 then 0 else (v (C a))⁻¹ ^ ((N a : ℝ)⁻¹)
  have hW : ∀ a, a ≠ 0 → ∀ (m : ℕ) (c' : K), 0 < m → c' ≠ 0 → u (a ^ m * algebraMap K E c') = 1 →
      W a = (v c')⁻¹ ^ ((m : ℝ)⁻¹) := by
    intro a ha m c' hm hc' h
    simp only [W, if_neg ha]
    exact hrep a ha _ _ _ _ (hN a ha) (hC a ha) (hUnitPow5 a ha) hm hc' h
  have hWZero : W 0 = 0 := by simp [W]
  have hWNe : ∀ a, a ≠ 0 → W a ≠ 0 := by
    intro a ha
    simp only [W, if_neg ha]
    have : (v (C a))⁻¹ ≠ 0 := inv_ne_zero ((Valuation.ne_zero_iff v).mpr (hC a ha))
    exact (NNReal.rpow_pos (pos_iff_ne_zero.mpr this)).ne'
  have hmul : ∀ a b, W (a * b) = W a * W b := by
    intro a b
    by_cases ha : a = 0
    · simp [ha, hWZero]
    by_cases hb : b = 0
    · simp [hb, hWZero]
    have hn := hN a ha
    have hm := hN b hb
    have h1 := hUnitPow5 a ha
    have h2 := hUnitPow5 b hb
    have hab : u ((a * b) ^ (N a * N b) * algebraMap K E (C a ^ N b * C b ^ N a)) = 1 := by
      have : (a * b) ^ (N a * N b) * algebraMap K E (C a ^ N b * C b ^ N a) =
          (a ^ N a * algebraMap K E (C a)) ^ N b * (b ^ N b * algebraMap K E (C b)) ^ N a := by
        simp only [map_mul, map_pow, mul_pow, ← pow_mul]
        ring
      rw [this, map_mul, map_pow, map_pow, h1, h2, one_pow, one_pow, mul_one]
    rw [hW (a * b) (mul_ne_zero ha hb) _ _ (Nat.mul_pos hn hm)
      (mul_ne_zero (pow_ne_zero _ (hC a ha)) (pow_ne_zero _ (hC b hb))) hab]
    simp only [W, if_neg ha, if_neg hb]
    rw [map_mul, map_pow, map_pow, mul_inv, NNReal.mul_rpow, ← inv_pow, ← inv_pow]
    congr 1
    · exact (rpow_inv_eq_of_pow_eq hn (Nat.mul_pos hn hm) (by rw [← pow_mul, mul_comm])).symm
    · exact (rpow_inv_eq_of_pow_eq hm (Nat.mul_pos hn hm) (by rw [← pow_mul, mul_comm])).symm
  have hWIff : ∀ x, W x ≤ 1 ↔ u x ≤ 1 := by
    intro x
    by_cases hx : x = 0
    · simp [hx, hWZero]
    have hn := hN x hx
    have h1 := hUnitPow5 x hx
    have hc := hC x hx
    have hvc : v (C x) ≠ 0 := (Valuation.ne_zero_iff v).mpr hc
    rw [← pow_le_one_iff (M := ℝ≥0) (x := W x) hn.ne', ← pow_le_one_iff (x := u x) hn.ne']
    have e1 : W x ^ N x = (v (C x))⁻¹ := by
      simp only [W, if_neg hx]
      exact NNReal.rpow_inv_natCast_pow _ hn.ne'
    have e2 : u x ^ N x = u (algebraMap K E (C x)⁻¹) := by
      rw [map_inv₀, map_inv₀, ← map_pow]
      have hu0 : u (algebraMap K E (C x)) ≠ 0 := (Valuation.ne_zero_iff u).mpr ((_root_.map_ne_zero _).mpr hc)
      rw [map_mul] at h1
      exact eq_inv_of_mul_eq_one_left h1
    rw [e1, e2, hle, map_inv₀]
  refine ⟨{ toFun := W, map_zero' := hWZero, map_one' := ?_, map_mul' := hmul, map_add_le_max' := ?_ }, ?_⟩
  · rw [hW 1 one_ne_zero 1 1 one_pos one_ne_zero (by simp)]
    simp
  · intro a b
    by_cases ha : a = 0
    · simp [ha]
    by_cases hb : b = 0
    · simp [hb]
    rcases le_total (W b) (W a) with h | h
    · have hq : W (b / a) ≤ 1 := by
        have e : W b = W (b / a) * W a := by rw [← hmul, div_mul_cancel₀ _ ha]
        rw [e] at h
        have hpos : 0 < W a := pos_iff_ne_zero.mpr (hWNe a ha)
        exact (mul_le_iff_le_one_left hpos).mp h
      have h1 : W (1 + b / a) ≤ 1 := by
        rw [hWIff] at hq ⊢
        exact (u.map_add _ _).trans (max_le (by simp) hq)
      have e : a + b = a * (1 + b / a) := by field_simp
      rw [e, hmul]
      calc W a * W (1 + b / a) ≤ W a * 1 := by gcongr
        _ ≤ max (W a) (W b) := by rw [mul_one]; exact le_max_left _ _
    · have hq : W (a / b) ≤ 1 := by
        have e : W a = W (a / b) * W b := by rw [← hmul, div_mul_cancel₀ _ hb]
        rw [e] at h
        have hpos : 0 < W b := pos_iff_ne_zero.mpr (hWNe b hb)
        exact (mul_le_iff_le_one_left hpos).mp h
      have h1 : W (1 + a / b) ≤ 1 := by
        rw [hWIff] at hq ⊢
        exact (u.map_add _ _).trans (max_le (by simp) hq)
      have e : a + b = b * (1 + a / b) := by field_simp; ring
      rw [e, hmul]
      calc W b * W (1 + a / b) ≤ W b * 1 := by gcongr
        _ ≤ max (W a) (W b) := by rw [mul_one]; exact le_max_right _ _
  · intro k
    show W (algebraMap K E k) = v k
    by_cases hk : k = 0
    · simp [hk, hWZero]
    rw [hW _ ((_root_.map_ne_zero _).mpr hk) 1 k⁻¹ one_pos (inv_ne_zero hk) (by
      rw [pow_one, ← map_mul, mul_inv_cancel₀ hk, map_one, map_one])]
    simp

end ArithmeticCore.ValuedFunctionFields.GluingAndGenusBound
