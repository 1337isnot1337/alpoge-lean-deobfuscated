/- Reading edition
Combines height estimates and valuation support for axⁿ + byⁿ = 1 with assumed arithmetic
bounds to derive an explicit exponent threshold.
-/

module
public import P.Consequences.E.EffectiveFermatOverNumberFields

public section

namespace ArithmeticResults

open StatementData NumberField IsDedekindDomain Module Height Real

section EffectiveMixedShimuraModelForm

variable {F : Type} [Field F] [NumberField F]

private lemma finrank_pos_real : (0 : ℝ) < finrank ℚ F := by
  exact_mod_cast Module.finrank_pos

private lemma ht_nonneg (z : F) : 0 ≤ ht z :=
  div_nonneg (zero_le_logHeight₁ z) (Nat.cast_nonneg _)

private lemma logHeight_eq_finrank_mul_ht (z : F) : logHeight₁ z = finrank ℚ F * ht z := by
  unfold ht
  field_simp [(finrank_pos_real (F := F)).ne']

private lemma ht_pow (z : F) (n : ℕ) : ht (z ^ n) = n * ht z := by
  unfold ht
  rw [logHeight₁_pow, mul_div_assoc]

private lemma ht_inv (z : F) : ht z⁻¹ = ht z := by
  unfold ht
  rw [logHeight₁_inv]

private lemma ht_mul_le (z w : F) : ht (z * w) ≤ ht z + ht w := by
  unfold ht
  rw [← add_div]
  gcongr
  exact logHeight₁_mul_le z w

private lemma ht_sub_le2 (z w : F) : ht (z - w) ≤ log 2 + ht z + ht w := by
  have hD := finrank_pos_real (F := F)
  have h := logHeight₁_sub_le z w
  rw [totalWeight_eq_finrank] at h
  unfold ht
  rw [show log 2 + logHeight₁ z / finrank ℚ F + logHeight₁ w / finrank ℚ F =
      (finrank ℚ F * log 2 + logHeight₁ z + logHeight₁ w) / finrank ℚ F by
    field_simp]
  gcongr

private lemma mul_ht_le_ht_coeff_add_ht_term {a x : F} (ha : a ≠ 0) (n : ℕ) :
    n * ht x ≤ ht a + ht (a * x ^ n) := by
  have hx : x ^ n = a⁻¹ * (a * x ^ n) := by field_simp
  have h := ht_mul_le a⁻¹ (a * x ^ n)
  rw [← hx, ht_pow, ht_inv] at h
  exact h

private lemma mul_ht_y_le_of_fermat_equation {a b x y : F} (hb : b ≠ 0) {n : ℕ}
    (heq : a * x ^ n + b * y ^ n = 1) :
    n * ht y ≤ log 2 + ht b + ht (a * x ^ n) := by
  have hy : y ^ n = b⁻¹ * (1 - a * x ^ n) := by
    rw [← heq]
    field_simp
    ring
  have h₁ := ht_mul_le b⁻¹ (1 - a * x ^ n)
  have h₂ := ht_sub_le2 (1 : F) (a * x ^ n)
  have h₃ : ht (1 : F) = 0 := by
    unfold ht
    rw [logHeight₁_one, zero_div]
  rw [← hy, ht_pow, ht_inv] at h₁
  linarith

private lemma exists_nonunit_of_fermat_support [DecidableEq F] {a b x y : F} {n : ℕ}
    (heq : a * x ^ n + b * y ^ n = 1) (v : HeightOneSpectrum (𝓞 F))
    (hWitness : v.valuation F (a * x ^ n) ≠ 1 ∨ v.valuation F (a * x ^ n - 1) ≠ 1) :
    ∃ z ∈ ({a, b, x, y} : Finset F), v.valuation F z ≠ 1 := by
  by_contra hcon
  push Not at hcon
  have h₁ : a * x ^ n - 1 = -(b * y ^ n) := by linear_combination heq
  simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq] at hcon
  obtain ⟨hva, hvb, hvx, hvy⟩ := hcon
  rcases hWitness with hWitness | hWitness
  · exact hWitness (by rw [map_mul, map_pow, hva, hvx, one_pow, one_mul])
  · exact hWitness (by rw [h₁, Valuation.map_neg, map_mul, map_pow, hvb, hvy, one_pow, one_mul])

omit [Field F] [NumberField F] in
private lemma sum_insert_le_of_nonneg [DecidableEq F] {f : F → ℝ} (hf : ∀ z, 0 ≤ f z)
    (a : F) (s : Finset F) : ∑ z ∈ insert a s, f z ≤ f a + ∑ z ∈ s, f z := by
  by_cases h : a ∈ s
  · rw [Finset.insert_eq_of_mem h]
    linarith [hf a]
  · rw [Finset.sum_insert h]

private lemma sum_four_heights_le [DecidableEq F] (a b x y : F) :
    ∑ z ∈ ({a, b, x, y} : Finset F), ht z ≤ ht a + ht b + ht x + ht y := by
  calc ∑ z ∈ ({a, b, x, y} : Finset F), ht z
      ≤ ht a + ∑ z ∈ ({b, x, y} : Finset F), ht z := sum_insert_le_of_nonneg ht_nonneg _ _
    _ ≤ ht a + (ht b + ∑ z ∈ ({x, y} : Finset F), ht z) := by
        gcongr
        exact sum_insert_le_of_nonneg ht_nonneg _ _
    _ ≤ ht a + (ht b + (ht x + ht y)) := by
        gcongr
        exact (sum_insert_le_of_nonneg ht_nonneg _ _).trans_eq (by rw [Finset.sum_singleton])
    _ = ht a + ht b + ht x + ht y := by ring

end EffectiveMixedShimuraModelForm

private lemma large_exponent_height_contradiction {n K c s h : ℝ} (hc : 0 < c) (hK : 0 ≤ K) (hs : 0 ≤ s)
    (hh : c ≤ h) (hn : (K / c + K + 1) * (1 + s) ≤ n) (hb : n * h ≤ K * (1 + s + h)) :
    False := by
  have hq : K / c * c = K := div_mul_cancel₀ K hc.ne'
  have hqPos2 : 0 ≤ K / c := div_nonneg hK hc.le
  have h₁ : K / c * (1 + s) + 1 ≤ n - K := by linarith [mul_nonneg hK hs]
  have h₂ : (K / c * (1 + s) + 1) * c ≤ (n - K) * h :=
    mul_le_mul h₁ hh hc.le (by linarith [mul_nonneg hqPos2 hs])
  have h₃ : (K / c * (1 + s) + 1) * c = K * (1 + s) + c := by
    rw [add_mul, mul_comm (K / c) (1 + s), mul_assoc, hq]
    ring
  linarith

private lemma cast_degree_bound_sum (A : ℕ → ℕ → ℕ) (C : ℕ → ℕ) (d : ℕ) :
    (summedConst A C d : ℝ) = ∑ e ∈ Finset.range (d + 1), ((A e 0 : ℝ) + C e) := by
  unfold summedConst
  push_cast
  rfl

private lemma cast_quadratic_height_bound (A : ℕ → ℕ → ℕ) (C : ℕ → ℕ) (d : ℕ) :
    (fermatScale A C d : ℝ) =
      2 * (5 + summedConst A C d + summedConst A C d * summedConst A C d * d) := by
  unfold fermatScale
  push_cast
  ring

private lemma cast_firstAuxConst (A : ℕ → ℕ → ℕ) (C g : ℕ → ℕ) (d : ℕ) :
    (fermatExponentConst A C g d : ℝ) =
      (fermatScale A C d : ℝ) / (1 / (g d : ℝ)) + fermatScale A C d + 1 := by
  unfold fermatExponentConst
  push_cast
  rw [one_div, div_inv_eq_mul]

theorem fermat_exponent_bound_of_estimates : GeneratedFermatFromInputs := by
  intro A C g hg hS hDiscr3 hLAux3 hA d
  classical
  set c : ℝ := 1 / (g d : ℝ) with hcDef
  have hc : 0 < c := by
    rw [hcDef]
    have : (0 : ℝ) < g d := by exact_mod_cast hg d
    positivity
  set M : ℝ := (summedConst A C d : ℝ) with hM
  have hMBound : 0 ≤ M := Nat.cast_nonneg _
  set K : ℝ := (fermatScale A C d : ℝ) with hK
  have hK0 : 0 ≤ K := Nat.cast_nonneg _
  have hKM : K = 2 * (5 + M + M * M * d) := cast_quadratic_height_bound A C d
  intro F _ _ hd a b x y hgen ha hb n hn heq
  rw [cast_firstAuxConst] at hn
  by_contra hcon
  rw [not_or] at hcon
  obtain ⟨hxy, hfin⟩ := hcon
  have hx0 : x ≠ 0 := left_ne_zero_of_mul hxy
  have hy0 : y ≠ 0 := right_ne_zero_of_mul hxy
  set e := finrank ℚ F with he
  have hD : (0 : ℝ) < e := finrank_pos_real
  have hD1 : (1 : ℝ) ≤ e := by exact_mod_cast Module.finrank_pos (R := ℚ) (M := F)
  have hDStep : (e : ℝ) ≤ d := by exact_mod_cast hd
  have hmem : e ∈ Finset.range (d + 1) := Finset.mem_range.mpr (by omega)
  have hSingle : (A e 0 : ℝ) + C e ≤ M := by
    rw [hM, cast_degree_bound_sum]
    exact Finset.single_le_sum (f := fun e' ↦ (A e' 0 : ℝ) + C e')
      (fun e' _ ↦ by positivity) hmem
  have hMAux8 : (A e 0 : ℝ) ≤ M := by linarith [(Nat.cast_nonneg (C e) : (0 : ℝ) ≤ C e)]
  have hcSpec2 : (C e : ℝ) ≤ M := by linarith [(Nat.cast_nonneg (A e 0) : (0 : ℝ) ≤ A e 0)]
  have hUpperBound10 := ht_nonneg a
  have hBoundAux5 := ht_nonneg b
  have hhx := ht_nonneg x
  have hhy := ht_nonneg y
  set hsum := ht a + ht b + ht x + ht y with hHSumDef
  have hSum : 0 ≤ hsum := by positivity
  set t := a * x ^ n with htDef
  have hPos12 : t ≠ 0 := mul_ne_zero ha (pow_ne_zero _ hx0)
  have htLower : t ≠ 1 := by
    intro h₁
    have : b * y ^ n = 0 := by linear_combination heq - h₁
    exact mul_ne_zero hb (pow_ne_zero _ hy0) this
  have hRadicalLe2 : logarithmicRadical2 t ≤ 2 * hsum := by
    have h₁ := hS F {a, b, x, y} t
      (fun z hz ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with h | h | h | h <;> rw [h] <;> assumption)
      hPos12 htLower (fun v hWitness ↦ exists_nonunit_of_fermat_support heq v hWitness)
    linarith [sum_four_heights_le a b x y]
  have hdisc : log |(discr F : ℝ)| ≤ M * (d * (1 + hsum)) := by
    have hIndexJ : (1 : ℝ) ≤ 1 + e * hsum := le_add_of_nonneg_right (mul_nonneg hD.le hSum)
    have h₁ := hDiscr3 e F rfl {a, b, x, y} (1 + e * hsum) hIndexJ
      (fun z hz ↦ by
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
        rw [logHeight_eq_finrank_mul_ht]
        have hz' : ht z ≤ hsum := by
          rcases hz with h | h | h | h <;> rw [h] <;> linarith
        have := mul_le_mul_of_nonneg_left hz' hD.le
        linarith) hgen
    have h₂ : (C e : ℝ) * (1 + e * hsum) ≤ M * (1 + e * hsum) :=
      mul_le_mul_of_nonneg_right hcSpec2 (by linarith)
    have h₃ : 1 + e * hsum ≤ d * (1 + hsum) := by
      have := mul_le_mul_of_nonneg_right hDStep hSum
      linarith
    have h₄ := mul_le_mul_of_nonneg_left h₃ hMBound
    linarith
  have hDiscrNeZero : 0 ≤ log |(discr F : ℝ)| := by
    apply Real.log_nonneg
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  have hat : ht t ≤ 4 * hsum + M + M * M * d * (1 + hsum) := by
    have h₁ := hA e 0 F rfl t hPos12 htLower
    rw [Nat.cast_zero, zero_add, div_one] at h₁
    have h₂ : (A e 0 : ℝ) * (1 + log |(discr F : ℝ)|) ≤ M * (1 + M * (d * (1 + hsum))) := by
      gcongr
    linarith
  have hLogTwo : log 2 ≤ 1 := Real.log_two_lt_d9.le.trans (by norm_num)
  have hnx := mul_ht_le_ht_coeff_add_ht_term ha n (x := x)
  have hny := mul_ht_y_le_of_fermat_equation hb heq
  have hMSumNonneg : 0 ≤ M * hsum := mul_nonneg hMBound hSum
  have hMMDNonneg : 0 ≤ M * M * d := by positivity
  have hK2 : K / 2 * (1 + hsum) =
      5 + 5 * hsum + M + M * hsum + M * M * d + M * M * d * hsum := by
    rw [hKM]
    ring
  have hbx : (n : ℝ) * ht x ≤ K / 2 * (1 + hsum) := by linarith
  have hby : (n : ℝ) * ht y ≤ K / 2 * (1 + hsum) := by linarith
  set h := max (ht x) (ht y) with hh
  have hch : c ≤ h := by
    rcases not_and_or.mp hfin with hfx | hfy
    · exact (hLAux3 d F hd x hx0 hfx).trans (le_max_left _ _)
    · exact (hLAux3 d F hd y hy0 hfy).trans (le_max_right _ _)
  have hbound : (n : ℝ) * h ≤ K * (1 + (ht a + ht b) + h) := by
    have hnNonneg : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have hxh : ht x ≤ h := le_max_left _ _
    have hyh : ht y ≤ h := le_max_right _ _
    have hmax : (n : ℝ) * h = max ((n : ℝ) * ht x) ((n : ℝ) * ht y) := by
      rw [hh, mul_max_of_nonneg _ _ hnNonneg]
    have hKx := mul_le_mul_of_nonneg_left hxh hK0
    have hyAux9 := mul_le_mul_of_nonneg_left hyh hK0
    have hProdNonneg16 := mul_nonneg hK0 (add_nonneg hUpperBound10 hBoundAux5)
    rw [hmax]
    apply max_le <;> linarith
  refine large_exponent_height_contradiction hc hK0 (add_nonneg hUpperBound10 hBoundAux5) hch ?_ hbound
  calc (K / c + K + 1) * (1 + (ht a + ht b)) = (K / c + K + 1) * (1 + ht a + ht b) := by ring
    _ ≤ n := hn

end ArithmeticResults
