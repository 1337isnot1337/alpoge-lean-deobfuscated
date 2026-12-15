/- Reading edition
Clears denominators of a bivariate polynomial over a number field while explicitly
bounding the multiplier and the logarithmic houses of the resulting integral coefficients.
-/

import P.Arithmetic.S.ShiftedReciprocalMonicModel

noncomputable section
namespace ArithmeticCore.PlaneModel2
open NumberField Polynomial IntermediateField Module D

variable {K : Type} [Field K] [NumberField K]

private lemma log_max_one_house_le_log_height_one (c : K) :
    Real.log (max 1 (house c)) ≤ Height.logHeight₁ c := by
  obtain ⟨φ, -, hφ⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun φ : K →+* ℂ ↦ ‖φ c‖₊)
  have hHouseEq : house c = InfinitePlace.mk φ c := by
    rw [house_eq_sup', hφ, InfinitePlace.apply, coe_nnnorm]
  set w := InfinitePlace.mk φ
  have hw : 0 ≤ w c := by rw [hHouseEq.symm]; exact house_nonneg c
  rw [hHouseEq, ← Real.posLog_eq_log_max_one hw, NumberField.logHeight₁_eq]
  have h₁ : Real.posLog (w c) ≤ w.mult * Real.posLog (w c) :=
    le_mul_of_one_le_left Real.posLog_nonneg InfinitePlace.one_le_mult
  have h₂ : (w.mult : ℝ) * Real.posLog (w c) ≤ ∑ v : InfinitePlace K, v.mult * Real.posLog (v c) :=
    Finset.single_le_sum (f := fun v : InfinitePlace K ↦ (v.mult : ℝ) * Real.posLog (v c))
      (fun v _ ↦ mul_nonneg (Nat.cast_nonneg _) Real.posLog_nonneg) (Finset.mem_univ w)
  have h₃ : 0 ≤ ∑ᶠ v : FinitePlace K, Real.posLog (v c) := finsum_nonneg fun _ ↦ Real.posLog_nonneg
  linarith

private lemma log_height_one_eq_finrank_mul_ht3 (c : K) :
    Height.logHeight₁ c = finrank ℚ K * StatementData.ht c := by
  have hd : (0 : ℝ) < finrank ℚ K := Nat.cast_pos.mpr finrank_pos
  rw [StatementData.ht, mul_div_cancel₀ _ hd.ne']

private lemma support_card_le_sq_of_total_degree_le2 {R : Type*} [CommSemiring R] (G : MvPolynomial (Fin 2) R) {δ : ℕ}
    (hδ : G.totalDegree ≤ δ) : G.support.card ≤ (δ + 1) ^ 2 := by
  have hle : ∀ toExponent2 ∈ G.support, toExponent2 0 ≤ δ ∧ toExponent2 1 ≤ δ := by
    intro toExponent2 hmo
    have h := (MvPolynomial.le_totalDegree hmo).trans hδ
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_two] at h
    omega
  calc G.support.card ≤ (Finset.range (δ + 1) ×ˢ Finset.range (δ + 1)).card := by
        refine Finset.card_le_card_of_injOn (fun toExponent2 ↦ (toExponent2 0, toExponent2 1)) ?_ ?_
        · intro toExponent2 hmo
          have := hle toExponent2 hmo
          simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_range]
          omega
        · intro a _ b _ hab
          simp only [Prod.mk.injEq] at hab
          ext i
          fin_cases i
          exacts [hab.1, hab.2]
    _ = (δ + 1) ^ 2 := by simp [sq]

theorem exists_bounded_integral_multiple2 (G : MvPolynomial (Fin 2) K) (δ : ℕ) (H : ℝ) (hδ : G.totalDegree ≤ δ)
    (hH : ∀ m, StatementData.ht (G.coeff m) ≤ H) :
    ∃ (m : ℕ) (G₀ : MvPolynomial (Fin 2) (𝓞 K)), 0 < m ∧ G₀.map (algebraMap (𝓞 K) K) = (m : K) • G ∧
      Real.log m ≤ finrank ℚ K * (δ + 1) ^ 2 * H ∧
      ∀ toExponent2, Real.log (max 1 (house ((G₀.coeff toExponent2 : 𝓞 K) : K))) ≤ 2 * finrank ℚ K * (δ + 1) ^ 2 * (H + 1) := by
  choose n hDenNeZero4 hnle hScaledIntegral using fun c : K ↦ NumberField.exists_nat_le_mulHeight₁ c
  have hd : (0 : ℝ) ≤ finrank ℚ K := Nat.cast_nonneg _
  have hHNonneg : 0 ≤ H := (div_nonneg (Height.zero_le_logHeight₁ _) hd).trans (hH 0)
  have hCoeffHeight : ∀ toExponent2, Height.logHeight₁ (G.coeff toExponent2) ≤ finrank ℚ K * H := fun toExponent2 ↦ by
    rw [log_height_one_eq_finrank_mul_ht3]; exact mul_le_mul_of_nonneg_left (hH toExponent2) hd
  have hLogLeHeight : ∀ c : K, Real.log (n c) ≤ Height.logHeight₁ c := fun c ↦
    Real.log_le_log (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (hDenNeZero4 c))) (hnle c)
  set m := ∏ toExponent2 ∈ G.support, n (G.coeff toExponent2) with hm
  have hm0 : 0 < m := Finset.prod_pos fun toExponent2 _ ↦ Nat.pos_of_ne_zero (hDenNeZero4 _)
  have hint : ∀ toExponent2, IsIntegral ℤ ((m : K) * G.coeff toExponent2) := by
    intro toExponent2
    by_cases hmo : toExponent2 ∈ G.support
    · rw [hm, ← Finset.mul_prod_erase _ _ hmo, Nat.cast_mul, mul_comm ((n (G.coeff toExponent2) : ℕ) : K), mul_assoc]
      exact (isIntegral_natCast _).mul (hScaledIntegral _)
    · rw [MvPolynomial.notMem_support_iff.mp hmo, mul_zero]; exact isIntegral_zero
  let a : (Fin 2 →₀ ℕ) → 𝓞 K := fun toExponent2 ↦ ⟨(m : K) * G.coeff toExponent2, hint toExponent2⟩
  have ha : ∀ toExponent2, ((a toExponent2 : 𝓞 K) : K) = m * G.coeff toExponent2 := fun _ ↦ rfl
  clear_value a
  let G₀ : MvPolynomial (Fin 2) (𝓞 K) := ∑ toExponent2 ∈ G.support, MvPolynomial.monomial toExponent2 (a toExponent2)
  have hG₀ : ∀ toExponent2, ((G₀.coeff toExponent2 : 𝓞 K) : K) = m * G.coeff toExponent2 := by
    intro toExponent2
    rw [MvPolynomial.coeff_sum]
    by_cases hmo : toExponent2 ∈ G.support
    · rw [Finset.sum_eq_single_of_mem toExponent2 hmo fun b _ hb ↦ by simp [MvPolynomial.coeff_monomial, hb]]
      simp [MvPolynomial.coeff_monomial, ha]
    · rw [Finset.sum_eq_zero fun b hb ↦ by
          simp [MvPolynomial.coeff_monomial, ne_of_mem_of_not_mem hb hmo],
        MvPolynomial.notMem_support_iff.mp hmo, mul_zero]
      rfl
  have hLogMLe : Real.log m ≤ finrank ℚ K * (δ + 1) ^ 2 * H :=
    calc Real.log m = ∑ toExponent2 ∈ G.support, Real.log (n (G.coeff toExponent2)) := by
          rw [hm, Nat.cast_prod, Real.log_prod]
          exact fun toExponent2 _ ↦ Nat.cast_ne_zero.mpr (hDenNeZero4 _)
      _ ≤ ∑ monomialIdx ∈ G.support, finrank ℚ K * H :=
          Finset.sum_le_sum fun toExponent2 _ ↦ (hLogLeHeight _).trans (hCoeffHeight toExponent2)
      _ = G.support.card * (finrank ℚ K * H) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((δ + 1) ^ 2 : ℕ) * (finrank ℚ K * H) :=
          mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (support_card_le_sq_of_total_degree_le2 G hδ)) (mul_nonneg hd hHNonneg)
      _ = finrank ℚ K * (δ + 1) ^ 2 * H := by push_cast; ring
  refine ⟨m, G₀, hm0, ?_, hLogMLe, fun toExponent2 ↦ ?_⟩
  · ext toExponent2
    rw [MvPolynomial.coeff_map, MvPolynomial.coeff_smul, smul_eq_mul]
    exact hG₀ toExponent2
  · have hm1 : (1 : ℝ) ≤ m := Nat.one_le_cast.mpr hm0
    have hh := house_nonneg (G.coeff toExponent2)
    have hmax : max 1 ((m : ℝ) * house (G.coeff toExponent2)) ≤ m * max 1 (house (G.coeff toExponent2)) :=
      max_le (by nlinarith [le_max_left 1 (house (G.coeff toExponent2))])
        (mul_le_mul_of_nonneg_left (le_max_right _ _) (by linarith))
    have hLogMaxLe : Real.log (max 1 ((m : ℝ) * house (G.coeff toExponent2))) ≤
        Real.log m + Real.log (max 1 (house (G.coeff toExponent2))) := by
      rw [← Real.log_mul (by linarith) (by positivity)]
      exact Real.log_le_log (by positivity) hmax
    have hc := (log_max_one_house_le_log_height_one (G.coeff toExponent2)).trans (hCoeffHeight toExponent2)
    have hδ1 : (1 : ℝ) ≤ (δ + 1) ^ 2 := one_le_pow₀ (by linarith [(Nat.cast_nonneg δ : (0 : ℝ) ≤ δ)])
    have hFinrankLe : finrank ℚ K * H ≤ finrank ℚ K * (δ + 1) ^ 2 * H := by
      nlinarith [mul_nonneg hd hHNonneg]
    rw [hG₀, house_nat_mul]
    nlinarith [mul_nonneg (mul_nonneg hd (by positivity : (0 : ℝ) ≤ (δ + 1) ^ 2)) zero_le_one]

end ArithmeticCore.PlaneModel2
