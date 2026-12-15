/- Reading edition
Bounds the height of a root of a nonzero integer polynomial by the logarithm of the sum of
absolute coefficients using local estimates on the scaled root.
-/

module
public import P.Consequences.A.AuxiliaryPolynomialHeightCriteria

@[expose] public section

namespace ArithmeticResults

open StatementData Height Height.AdmissibleAbsValues Real Module Polynomial

variable {L : Type} [Field L]

private theorem leading_term_eq_neg_sum_of_root {f : ℤ[X]} {x : L} (hx : aeval x f = 0) :
    (f.leadingCoeff : L) * x ^ f.natDegree =
      -∑ i ∈ Finset.range f.natDegree, (f.coeff i : L) * x ^ i := by
  rw [aeval_eq_sum_range, Finset.sum_range_succ] at hx
  simp only [zsmul_eq_mul, coeff_natDegree] at hx
  linear_combination hx

private theorem natDegree_pos_of_aeval_eq_zero [CharZero L] {f : ℤ[X]} {x : L} (hf : f ≠ 0)
    (hx : aeval x f = 0) : 0 < f.natDegree := by
  by_contra h
  have h0 : f.natDegree = 0 := by omega
  have hc : f.coeff 0 ≠ 0 := by
    rw [← h0, coeff_natDegree]
    exact leadingCoeff_ne_zero.mpr hf
  rw [eq_C_of_natDegree_eq_zero h0, aeval_C, algebraMap_int_eq, eq_intCast,
    Int.cast_eq_zero] at hx
  exact hc hx

private theorem intCast_le_abs (v : AbsoluteValue L ℝ) (z : ℤ) : v (z : L) ≤ |(z : ℝ)| := by
  obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg z
  · simpa using v.apply_nat_le_self m
  · simpa using v.apply_nat_le_self m

private theorem abs_leading_mul_root_le_coeff_sum (v : AbsoluteValue L ℝ) {f : ℤ[X]} {x : L}
    (hn : 0 < f.natDegree) (hx : aeval x f = 0) :
    v ((f.leadingCoeff : L) * x) ≤ ∑ i ∈ Finset.range (f.natDegree + 1), |(f.coeff i : ℝ)| := by
  have hT : 0 ≤ ∑ i ∈ Finset.range f.natDegree, |(f.coeff i : ℝ)| :=
    Finset.sum_nonneg fun i _ ↦ abs_nonneg _
  have ha := intCast_le_abs v f.leadingCoeff
  rw [Finset.sum_range_succ, coeff_natDegree, map_mul]
  rcases le_or_gt (v x) 1 with h1 | h1
  · nlinarith [v.nonneg (f.leadingCoeff : L), v.nonneg x]
  · have hx1 : 0 < v x := by linarith
    have key : v (f.leadingCoeff : L) * v x ^ f.natDegree ≤
        (∑ i ∈ Finset.range f.natDegree, |(f.coeff i : ℝ)|) * v x ^ (f.natDegree - 1) := by
      rw [← map_pow, ← map_mul, leading_term_eq_neg_sum_of_root hx, map_neg_eq_map, Finset.sum_mul]
      refine (v.sum_le _ _).trans (Finset.sum_le_sum fun i hi ↦ ?_)
      rw [map_mul, map_pow]
      have hi' : i ≤ f.natDegree - 1 := by
        rw [Finset.mem_range] at hi
        omega
      exact mul_le_mul (intCast_le_abs v _) (pow_le_pow_right₀ h1.le hi')
        (pow_nonneg (v.nonneg _) _) (abs_nonneg _)
    have hPowSplit17 : v x ^ f.natDegree = v x * v x ^ (f.natDegree - 1) := by
      rw [← pow_succ']
      congr 1
      omega
    rw [hPowSplit17, ← mul_assoc] at key
    have := le_of_mul_le_mul_right key (pow_pos hx1 _)
    linarith [abs_nonneg ((f.leadingCoeff : ℤ) : ℝ)]

private theorem nonarch_leading_mul_root_le_one {v : AbsoluteValue L ℝ} (hWitness : IsNonarchimedean v)
    {f : ℤ[X]} {x : L} (hn : 0 < f.natDegree) (hx : aeval x f = 0) :
    v ((f.leadingCoeff : L) * x) ≤ 1 := by
  have hint (z : ℤ) : v (z : L) ≤ 1 :=
    hWitness.apply_intCast_le_one (map_zero_le v 1) (map_one v) (map_neg_eq_map v)
  rw [map_mul]
  rcases le_or_gt (v x) 1 with h1 | h1
  · nlinarith [hint f.leadingCoeff, v.nonneg (f.leadingCoeff : L), v.nonneg x]
  · have hx1 : 0 < v x := by linarith
    have hNonzero : (Finset.range f.natDegree).Nonempty := Finset.nonempty_range_iff.mpr hn.ne'
    have key : v (f.leadingCoeff : L) * v x ^ f.natDegree ≤ 1 * v x ^ (f.natDegree - 1) := by
      rw [← map_pow, ← map_mul, leading_term_eq_neg_sum_of_root hx, map_neg_eq_map]
      refine (hWitness.apply_sum_le_sup hNonzero).trans (Finset.sup'_le hNonzero _ fun i hi ↦ ?_)
      rw [map_mul, map_pow]
      have hi' : i ≤ f.natDegree - 1 := by
        rw [Finset.mem_range] at hi
        omega
      exact mul_le_mul (hint _) (pow_le_pow_right₀ h1.le hi') (pow_nonneg (v.nonneg _) _)
        zero_le_one
    have hPowSplit17 : v x ^ f.natDegree = v x * v x ^ (f.natDegree - 1) := by
      rw [← pow_succ']
      congr 1
      omega
    rw [hPowSplit17, ← mul_assoc] at key
    exact le_of_mul_le_mul_right key (pow_pos hx1 _)

theorem root_height_le_log_coeff_sum : HeightBoundOfPolynomialRoot := by
  intro L _ _ f x hf hx
  have hn := natDegree_pos_of_aeval_eq_zero hf hx
  rw [Finset.sum_subset supp_subset_range_natDegree_succ fun i _ hi ↦ by
    rw [notMem_support_iff.mp hi, Int.cast_zero, abs_zero]]
  set S := ∑ i ∈ Finset.range (f.natDegree + 1), |(f.coeff i : ℝ)| with hS
  have hlead : |(f.leadingCoeff : ℝ)| ≤ S := by
    rw [hS, Finset.sum_range_succ, coeff_natDegree]
    linarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.range f.natDegree) ↦
      abs_nonneg ((f.coeff i : ℤ) : ℝ)]
  have hS1 : 1 ≤ S :=
    le_trans (by exact_mod_cast Int.one_le_abs (leadingCoeff_ne_zero.mpr hf)) hlead
  have ha : (f.leadingCoeff : L) ≠ 0 := Int.cast_ne_zero.mpr (leadingCoeff_ne_zero.mpr hf)
  have hNonzero : ![(f.leadingCoeff : L) * x, (f.leadingCoeff : L)] ≠ 0 := fun h ↦
    ha (by simpa using congrFun h 1)
  have heq : mulHeight₁ x = mulHeight ![(f.leadingCoeff : L) * x, (f.leadingCoeff : L)] := by
    rw [← mulHeight₁_div_eq_mulHeight, mul_div_cancel_left₀ x ha]
  have hArchProductLe : (archAbsVal.map fun v ↦
      ⨆ i, v (![(f.leadingCoeff : L) * x, (f.leadingCoeff : L)] i)).prod ≤
      S ^ totalWeight L := by
    refine (Multiset.prod_map_le_prod_map₀ _ (fun _ ↦ S)
      (fun v _ ↦ Real.iSup_nonneg fun i ↦ v.nonneg _)
      fun v _ ↦ ciSup_le (Fin.forall_fin_two.mpr ⟨?_, ?_⟩)).trans_eq ?_
    rotate_right
    · rw [Multiset.map_const', Multiset.prod_replicate, totalWeight]
    · simpa using abs_leading_mul_root_le_coeff_sum v hn hx
    · simpa using (intCast_le_abs v f.leadingCoeff).trans hlead
  have hnon : ∏ᶠ v : nonarchAbsVal (K := L),
      ⨆ i, v.val (![(f.leadingCoeff : L) * x, (f.leadingCoeff : L)] i) ≤ 1 := by
    by_cases H : (fun v : nonarchAbsVal (K := L) ↦
        ⨆ i, v.val (![(f.leadingCoeff : L) * x, (f.leadingCoeff : L)] i)).HasFiniteMulSupport
    · calc _ ≤ ∏ᶠ _ : nonarchAbsVal (K := L), (1 : ℝ) :=
            finprod_le_finprod₀ H (fun v ↦ Real.iSup_nonneg fun i ↦ v.val.nonneg _) (by fun_prop)
              fun v ↦ ciSup_le (Fin.forall_fin_two.mpr ⟨?_, ?_⟩)
        _ = 1 := finprod_one
      · simpa using nonarch_leading_mul_root_le_one (isNonarchimedean v.val v.2) hn hx
      · have h1 : v.val (f.leadingCoeff : L) ≤ 1 :=
          (isNonarchimedean v.val v.2).apply_intCast_le_one (map_zero_le v.val 1) (map_one v.val)
            (map_neg_eq_map v.val)
        simpa using h1
    · rw [finprod_of_not_hasFiniteMulSupport H]
  have hM : mulHeight₁ x ≤ S ^ finrank ℚ L := by
    rw [heq, Height.mulHeight_eq hNonzero, ← NumberField.totalWeight_eq_finrank]
    calc _ ≤ S ^ totalWeight L * 1 :=
          mul_le_mul hArchProductLe hnon (finprod_nonneg fun v ↦ Real.iSup_nonneg fun i ↦ v.val.nonneg _)
            (by positivity)
      _ = _ := mul_one _
  have hd : (0 : ℝ) < finrank ℚ L := by exact_mod_cast Module.finrank_pos
  rw [StatementData.ht, div_le_iff₀ hd, logHeight₁_eq_log_mulHeight₁]
  calc log (mulHeight₁ x) ≤ log (S ^ finrank ℚ L) := log_le_log (mulHeight₁_pos x) hM
    _ = log S * finrank ℚ L := by rw [Real.log_pow, mul_comm]

end ArithmeticResults
