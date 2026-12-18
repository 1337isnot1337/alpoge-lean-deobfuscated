/- Reading edition
Builds universal integer polynomials in monic coefficients for Newton power sums
and weighted power sums. The weighted sum represents the loss weight, which is the
root times the derivative at that root. It bounds total degree and the sum of
absolute coefficients, then absorbs those bounds after a forward step.
Warning: RootDerivativePowerSumBound names the loss weight bound. The extra root
factor means it is not a bare derivative power sum.
-/

module
public import P.Vojta.W.WittIdentityAndHeightTransferHypotheses

@[expose] public section

noncomputable section
namespace ArithmeticCore.V.FourPointHypotheses
open Polynomial ArithmeticCore.V.Vojta ArithmeticCore.V.Vojta.TransferCertificate ArithmeticCore.V.PeriodRepresentation

section norm
variable {σ : Type}

private def coeffNorm (P : MvPolynomial σ ℤ) : ℕ := ∑ a ∈ P.support, (P.coeff a).natAbs

private theorem coeff_norm_add_le (P Q : MvPolynomial σ ℤ) :
    coeffNorm (P + Q) ≤ coeffNorm P + coeffNorm Q := by
  classical
  have hP : coeffNorm P = ∑ a ∈ P.support ∪ Q.support, (P.coeff a).natAbs :=
    Finset.sum_subset Finset.subset_union_left fun a _ ha => by
      simp [MvPolynomial.notMem_support_iff.mp ha]
  have hQ : coeffNorm Q = ∑ a ∈ P.support ∪ Q.support, (Q.coeff a).natAbs :=
    Finset.sum_subset Finset.subset_union_right fun a _ ha => by
      simp [MvPolynomial.notMem_support_iff.mp ha]
  calc coeffNorm (P + Q) = ∑ a ∈ P.support ∪ Q.support, ((P + Q).coeff a).natAbs :=
        Finset.sum_subset MvPolynomial.support_add fun a _ ha => by
          rw [MvPolynomial.notMem_support_iff.mp ha, Int.natAbs_zero]
    _ ≤ ∑ a ∈ P.support ∪ Q.support, ((P.coeff a).natAbs + (Q.coeff a).natAbs) :=
        Finset.sum_le_sum fun a _ => by simpa using Int.natAbs_add_le (P.coeff a) (Q.coeff a)
    _ = coeffNorm P + coeffNorm Q := by rw [Finset.sum_add_distrib, hP, hQ]

private theorem coeff_norm_sum_le {ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) :
    coeffNorm (∑ i ∈ s, f i) ≤ ∑ i ∈ s, coeffNorm (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [coeffNorm]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (coeff_norm_add_le _ _).trans (Nat.add_le_add_left ih _)

private theorem coeff_norm_monomial (d : σ →₀ ℕ) (r : ℤ) :
    coeffNorm (MvPolynomial.monomial d r) = r.natAbs := by
  classical
  by_cases h : r = 0 <;> simp [coeffNorm, MvPolynomial.support_monomial, h]

private theorem coeff_norm_C (r : ℤ) :
    coeffNorm (MvPolynomial.C r : MvPolynomial σ ℤ) = r.natAbs := by
  rw [MvPolynomial.C_apply, coeff_norm_monomial]

private theorem coeff_norm_one : coeffNorm (1 : MvPolynomial σ ℤ) = 1 := by
  rw [← MvPolynomial.C_1, coeff_norm_C]
  rfl

private theorem coeff_norm_nat_cast (n : ℕ) : coeffNorm (n : MvPolynomial σ ℤ) = n := by
  rw [← map_natCast (MvPolynomial.C : ℤ →+* MvPolynomial σ ℤ), coeff_norm_C, Int.natAbs_natCast]

private theorem coeff_norm_neg (P : MvPolynomial σ ℤ) : coeffNorm (-P) = coeffNorm P := by
  simp [coeffNorm, MvPolynomial.support_neg]

private theorem coeff_norm_mul_le (P Q : MvPolynomial σ ℤ) :
    coeffNorm (P * Q) ≤ coeffNorm P * coeffNorm Q := by
  have h : P * Q = ∑ a ∈ P.support, ∑ b ∈ Q.support,
      MvPolynomial.monomial (a + b) (P.coeff a * Q.coeff b) := by
    conv_lhs => rw [P.as_sum, Q.as_sum]
    rw [Finset.sum_mul_sum]
    simp_rw [MvPolynomial.monomial_mul_monomial]
  rw [h]
  refine (coeff_norm_sum_le _ _).trans ?_
  refine (Finset.sum_le_sum fun a _ => coeff_norm_sum_le _ _).trans_eq ?_
  simp only [coeff_norm_monomial, Int.natAbs_mul]
  rw [coeffNorm, coeffNorm, Finset.sum_mul_sum]

private theorem coeff_norm_prod_le {ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) :
    coeffNorm (∏ i ∈ s, f i) ≤ ∏ i ∈ s, coeffNorm (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.prod_empty, coeff_norm_one]
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    exact (coeff_norm_mul_le _ _).trans (Nat.mul_le_mul_left _ ih)

end norm

section PowerSumPolynomials
variable (N : ℕ)

private def monicCoeff (j : ℕ) : MvPolynomial (Fin N) ℤ :=
  if h : j < N then MvPolynomial.X ⟨j, h⟩ else if j = N then 1 else 0

private def revMonicCoeff (j : ℕ) : MvPolynomial (Fin N) ℤ := if j ≤ N then monicCoeff N (N - j) else 0

private def powerSumPoly : ℕ → MvPolynomial (Fin N) ℤ
  | 0 => N
  | m + 1 => -((m + 1 : ℕ) : MvPolynomial (Fin N) ℤ) * revMonicCoeff N (m + 1) -
      ∑ i ∈ Finset.range m, revMonicCoeff N (i + 1) * powerSumPoly (m - i)

private def weightedPowerSumPoly (E : ℕ) : MvPolynomial (Fin N) ℤ :=
  ∑ f : Fin E → Fin (N + 1),
    (∏ t, (((f t : ℕ) + 1 : ℕ) : MvPolynomial (Fin N) ℤ) * monicCoeff N (f t + 1)) *
      powerSumPoly N (∑ t, ((f t : ℕ) + 1))

end PowerSumPolynomials

section evaluation
open ArithmeticCore.V.PeriodRepresentation
variable {S : Type} [CommRing S] {N : ℕ} (ε : Fin N → S)

private theorem coeff_prod_X_sub_C_eq_esymm {k : ℕ} (hk : k ≤ N) :
    (∏ i, (X - C (ε i))).coeff k =
      (-1) ^ (N - k) * (Finset.univ.val.map ε).esymm (N - k) := by
  have h : ∏ i, (X - C (ε i)) = ((Finset.univ.val.map ε).map fun t => X - C t).prod := by
    rw [Multiset.map_map]
    rfl
  rw [h, Multiset.prod_X_sub_C_coeff _ (by simpa using hk)]
  simp

private theorem nat_degree_prod_X_sub_C_le : (∏ i, (X - C (ε i))).natDegree ≤ N :=
  (natDegree_prod_le _ _).trans <|
    (Finset.sum_le_sum fun i _ => natDegree_X_sub_C_le (ε i)).trans (by simp)

private theorem aeval_monic_coeff_eq_prod_coeff (j : ℕ) :
    MvPolynomial.aeval (fun l : Fin N => (∏ i, (X - C (ε i))).coeff l) (monicCoeff N j) =
      (∏ i, (X - C (ε i))).coeff j := by
  unfold monicCoeff
  split_ifs with h h'
  · simp
  · subst h'
    rw [coeff_prod_X_sub_C_eq_esymm ε le_rfl]
    simp
  · rw [map_zero, coeff_eq_zero_of_natDegree_lt
      ((nat_degree_prod_X_sub_C_le ε).trans_lt (by omega))]

private theorem esymm_eq_zero_of_card_lt {j : ℕ} (hj : N < j) : (Finset.univ.val.map ε).esymm j = 0 := by
  rw [Multiset.esymm, Multiset.powersetCard_eq_empty _ (by simpa using hj)]
  simp

private theorem aeval_reversed_monic_coeff (j : ℕ) :
    MvPolynomial.aeval (fun l : Fin N => (∏ i, (X - C (ε i))).coeff l) (revMonicCoeff N j) =
      (-1) ^ j * (Finset.univ.val.map ε).esymm j := by
  unfold revMonicCoeff
  split_ifs with h
  · rw [aeval_monic_coeff_eq_prod_coeff, coeff_prod_X_sub_C_eq_esymm ε (Nat.sub_le N j), Nat.sub_sub_self h]
  · rw [map_zero, esymm_eq_zero_of_card_lt ε (by omega), mul_zero]

private theorem sum_antidiagonal_interior_eq_sum_range {M : Type} [AddCommMonoid M] (m : ℕ) (F : ℕ × ℕ → M) :
    ∑ a ∈ Finset.HasAntidiagonal.antidiagonal (m + 1) with a.1 ∈ Set.Ioo 0 (m + 1), F a =
      ∑ i ∈ Finset.range m, F (i + 1, m - i) := by
  rw [Finset.sum_filter, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ,
    Finset.sum_range_succ']
  simp only [Set.mem_Ioo, lt_self_iff_false, false_and, and_false, ite_false, add_zero]
  refine Finset.sum_congr rfl fun i hi => ?_
  simp [Finset.mem_range.mp hi]

private theorem power_sum_succ_eq_esymm_recursion (m : ℕ) :
    ∑ i, ε i ^ (m + 1) =
      -((m + 1 : ℕ) : S) * ((-1) ^ (m + 1) * (Finset.univ.val.map ε).esymm (m + 1)) -
        ∑ i ∈ Finset.range m,
          (-1) ^ (i + 1) * (Finset.univ.val.map ε).esymm (i + 1) * ∑ l, ε l ^ (m - i) := by
  have h := congrArg (MvPolynomial.aeval ε)
    (MvPolynomial.psum_eq_mul_esymm_sub_sum (Fin N) ℤ (m + 1) m.succ_pos)
  rw [sum_antidiagonal_interior_eq_sum_range] at h
  simp only [MvPolynomial.psum, map_sub, map_mul, map_sum, map_pow, map_neg, map_one, map_natCast,
    MvPolynomial.aeval_X, MvPolynomial.aeval_esymm_eq_multiset_esymm] at h
  rw [h]
  ring

private theorem aeval_power_sum_poly (k : ℕ) :
    MvPolynomial.aeval (fun l : Fin N => (∏ i, (X - C (ε i))).coeff l) (powerSumPoly N k) =
      ∑ i, ε i ^ k := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    cases k with
    | zero => simp [powerSumPoly]
    | succ m =>
      rw [powerSumPoly, power_sum_succ_eq_esymm_recursion ε m]
      simp only [map_sub, map_mul, map_neg, map_natCast, map_sum, aeval_reversed_monic_coeff]
      congr 1
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [ih (m - i) (by omega)]

private theorem loss_weight_eq_sum_coeff_mul_pow (j : Fin N) :
    lossWeight ε j = ∑ n : Fin (N + 1), (((n : ℕ) + 1 : ℕ) : S) *
      (∏ i, (X - C (ε i))).coeff ((n : ℕ) + 1) * ε j ^ ((n : ℕ) + 1) := by
  have hd : (derivative (∏ i, (X - C (ε i)))).natDegree < N + 1 :=
    (natDegree_derivative_le _).trans_lt (by have := nat_degree_prod_X_sub_C_le ε; omega)
  rw [lossWeight, eval_eq_sum_range' hd, Finset.sum_mul, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [coeff_derivative]
  push_cast
  ring

private theorem loss_weight_power_sum_poly_represents (E : ℕ) : RepresentsLossWeightPowerSum E (weightedPowerSumPoly N E) := by
  intro S _ ε
  simp only [weightedPowerSumPoly, map_sum, map_mul, map_prod, map_natCast, aeval_monic_coeff_eq_prod_coeff,
    aeval_power_sum_poly, loss_weight_eq_sum_coeff_mul_pow, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Fin.prod_const E, Fintype.prod_sum]
  refine Finset.sum_congr rfl fun f _ => ?_
  simp only [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]

end evaluation

section bounds2
variable (N : ℕ)

private theorem total_degree_nat_cast (n : ℕ) : (n : MvPolynomial (Fin N) ℤ).totalDegree = 0 := by
  rw [← map_natCast (MvPolynomial.C : ℤ →+* MvPolynomial (Fin N) ℤ), MvPolynomial.totalDegree_C]

private theorem total_degree_monic_coeff_le_one (j : ℕ) : (monicCoeff N j).totalDegree ≤ 1 := by
  unfold monicCoeff
  split_ifs
  · exact (MvPolynomial.totalDegree_X _).le
  · simp
  · simp

private theorem coeff_norm_monic_coeff_le_one (j : ℕ) : coeffNorm (monicCoeff N j) ≤ 1 := by
  unfold monicCoeff
  split_ifs
  · rw [MvPolynomial.X, coeff_norm_monomial]
    rfl
  · rw [coeff_norm_one]
  · simp [coeffNorm]

private theorem total_degree_rev_monic_coeff_le_one (j : ℕ) : (revMonicCoeff N j).totalDegree ≤ 1 := by
  unfold revMonicCoeff
  split_ifs
  · exact total_degree_monic_coeff_le_one N _
  · simp

private theorem coeff_norm_rev_monic_coeff_le_one (j : ℕ) : coeffNorm (revMonicCoeff N j) ≤ 1 := by
  unfold revMonicCoeff
  split_ifs
  · exact coeff_norm_monic_coeff_le_one N _
  · simp [coeffNorm]

private theorem total_degree_newton_power_sum_le (k : ℕ) : (powerSumPoly N k).totalDegree ≤ k := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    cases k with
    | zero => simp [powerSumPoly, total_degree_nat_cast]
    | succ m =>
      rw [powerSumPoly]
      refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ ?_)
      · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
        rw [MvPolynomial.totalDegree_neg, total_degree_nat_cast]
        have := total_degree_rev_monic_coeff_le_one N (m + 1)
        omega
      · refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun i hi => ?_)
        refine (MvPolynomial.totalDegree_mul _ _).trans ?_
        have h1 := total_degree_rev_monic_coeff_le_one N (i + 1)
        have h2 := ih (m - i) (by omega)
        omega

private theorem coeff_norm_power_sum_poly_le (k : ℕ) :
    coeffNorm (powerSumPoly N k) ≤ (N + 1) * (k + 1).factorial := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    cases k with
    | zero => simp [powerSumPoly, coeff_norm_nat_cast]
    | succ m =>
      have hsum : coeffNorm (∑ i ∈ Finset.range m, revMonicCoeff N (i + 1) * powerSumPoly N (m - i)) ≤
          m * ((N + 1) * (m + 1).factorial) := by
        refine (coeff_norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _
          ((N + 1) * (m + 1).factorial) fun i hi => ?_).trans (by simp))
        refine (coeff_norm_mul_le _ _).trans ?_
        calc coeffNorm (revMonicCoeff N (i + 1)) * coeffNorm (powerSumPoly N (m - i))
            ≤ 1 * ((N + 1) * (m - i + 1).factorial) :=
              Nat.mul_le_mul (coeff_norm_rev_monic_coeff_le_one N _) (ih _ (by omega))
          _ ≤ (N + 1) * (m + 1).factorial := by
              rw [one_mul]
              exact Nat.mul_le_mul_left _ (Nat.factorial_le (by omega))
      have hNegMulBound :
          coeffNorm (-((m + 1 : ℕ) : MvPolynomial (Fin N) ℤ) * revMonicCoeff N (m + 1)) ≤ m + 1 := by
        refine (coeff_norm_mul_le _ _).trans ?_
        rw [coeff_norm_neg, coeff_norm_nat_cast]
        simpa using Nat.mul_le_mul_left (m + 1) (coeff_norm_rev_monic_coeff_le_one N (m + 1))
      rw [powerSumPoly, sub_eq_add_neg]
      refine (coeff_norm_add_le _ _).trans ?_
      rw [coeff_norm_neg, Nat.factorial_succ (m + 1)]
      have hf := Nat.self_le_factorial (m + 1)
      generalize (m + 1).factorial = F at hf hsum ⊢
      nlinarith

private theorem universal_derivative_coeff_prod_bounds {E : ℕ} (f : Fin E → Fin (N + 1)) :
    (∏ t, (((f t : ℕ) + 1 : ℕ) : MvPolynomial (Fin N) ℤ) * monicCoeff N (f t + 1)).totalDegree ≤ E ∧
      coeffNorm (∏ t, (((f t : ℕ) + 1 : ℕ) : MvPolynomial (Fin N) ℤ) * monicCoeff N (f t + 1)) ≤
        (N + 1) ^ E ∧ ∑ t, ((f t : ℕ) + 1) ≤ E * (N + 1) := by
  refine ⟨(MvPolynomial.totalDegree_finsetProd _ _).trans ?_,
    (coeff_norm_prod_le _ _).trans ?_, (Finset.sum_le_card_nsmul _ _ (N + 1) fun t _ => ?_).trans ?_⟩
  · refine (Finset.sum_le_card_nsmul _ _ 1 fun t _ => ?_).trans (by simp)
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [total_degree_nat_cast, zero_add]
    exact total_degree_monic_coeff_le_one N _
  · refine (Finset.prod_le_pow_card _ _ (N + 1) fun t _ => ?_).trans (by simp)
    refine (coeff_norm_mul_le _ _).trans ?_
    rw [coeff_norm_nat_cast]
    have := (f t).isLt
    have := coeff_norm_monic_coeff_le_one N ((f t : ℕ) + 1)
    nlinarith
  · exact Nat.succ_le_of_lt (f t).isLt
  · simp

private theorem total_degree_weighted_power_sum_poly_le (E : ℕ) :
    (weightedPowerSumPoly N E).totalDegree ≤ E + E * (N + 1) := by
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun f _ => ?_)
  obtain ⟨h1, -, h3⟩ := universal_derivative_coeff_prod_bounds N f
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  have := total_degree_newton_power_sum_le N (∑ t, ((f t : ℕ) + 1))
  omega

private theorem coeff_norm_weighted_power_sum_poly_le (E : ℕ) :
    coeffNorm (weightedPowerSumPoly N E) ≤
      (N + 1) ^ E * ((N + 1) ^ E * ((N + 1) * (E * (N + 1) + 1).factorial)) := by
  refine (coeff_norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _
    ((N + 1) ^ E * ((N + 1) * (E * (N + 1) + 1).factorial)) fun f _ => ?_).trans (by simp))
  obtain ⟨-, h2, h3⟩ := universal_derivative_coeff_prod_bounds N f
  refine (coeff_norm_mul_le _ _).trans (Nat.mul_le_mul h2 ?_)
  exact (coeff_norm_power_sum_poly_le N _).trans
    (Nat.mul_le_mul_left _ (Nat.factorial_le (Nat.succ_le_succ h3)))

private theorem power_sum_degree_and_coeff_bounds (N E : ℕ) :
    E + E * (N + 1) ≤ (N + E + 2) ^ 5 ∧
      (N + 1) ^ E * ((N + 1) ^ E * ((N + 1) * (E * (N + 1) + 1).factorial)) ≤
        2 ^ (N + E + 2) ^ 5 := by
  have hN : N + 1 ≤ N + E + 2 := by omega
  have hE : E + 1 ≤ N + E + 2 := by omega
  have hA : (N + 1) * E ≤ (N + E + 2) * (N + E + 2) := Nat.mul_le_mul hN (by omega)
  have hK : E * (N + 1) + 1 ≤ (N + E + 2) * (N + E + 2) := by nlinarith
  have hSquareLeFourth : (E * (N + 1) + 1) * (E * (N + 1) + 1) ≤
      (N + E + 2) * (N + E + 2) * ((N + E + 2) * (N + E + 2)) := Nat.mul_le_mul hK hK
  generalize hc : N + E + 2 = c at hN hE hA hK hSquareLeFourth ⊢
  have hTwoLeC : 2 ≤ c := by omega
  have hFourLeCSq : 2 * 2 ≤ c * c := Nat.mul_le_mul hTwoLeC hTwoLeC
  have hcc : 2 * c ≤ c * c := Nat.mul_le_mul_right c hTwoLeC
  have hFourCSqLeFourth : 4 * (c * c) ≤ c * c * (c * c) := Nat.mul_le_mul_right (c * c) hFourLeCSq
  have h4 : 2 * (c * c) + c ≤ c * c * (c * c) := by linarith
  have h5 : c * c * (c * c) * 2 ≤ c ^ 5 := by
    have : c ^ 5 = c * c * (c * c) * c := by ring
    rw [this]
    exact Nat.mul_le_mul_left _ hTwoLeC
  refine ⟨by nlinarith, ?_⟩
  have h2 : ∀ n : ℕ, n ≤ 2 ^ n := fun n => Nat.lt_two_pow_self.le
  calc _ ≤ (2 ^ (N + 1)) ^ E * ((2 ^ (N + 1)) ^ E *
        (2 ^ (N + 1) * (2 ^ (E * (N + 1) + 1)) ^ (E * (N + 1) + 1))) := by
        gcongr
        · exact h2 _
        · exact h2 _
        · exact h2 _
        · exact (Nat.factorial_le_pow _).trans (Nat.pow_le_pow_left (h2 _) _)
    _ = 2 ^ ((N + 1) * E + ((N + 1) * E +
        ((N + 1) + (E * (N + 1) + 1) * (E * (N + 1) + 1)))) := by
        rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_add, ← pow_add]
    _ ≤ 2 ^ c ^ 5 := Nat.pow_le_pow_right (by norm_num) (by nlinarith)

private theorem add_two_pow_five_le_base_growth (a b : ℕ) : (b + 2) ^ 5 ≤ baseGrowth a b := by
  unfold baseGrowth
  calc (b + 2) ^ 5 ≤ (a + b + 2) ^ 5 := Nat.pow_le_pow_left (by omega) _
    _ ≤ (a + b + 2) ^ (a + 10) ^ 2 := Nat.pow_le_pow_right (by omega)
      ((by norm_num : 5 ≤ 10 ^ 2).trans (Nat.pow_le_pow_left (by omega) 2))

private theorem le_of_forward_step {a : ℕ} {G G' : ℕ → ℕ} (h : ForwardStep a G G') (b : ℕ) : G b ≤ G' b := by
  obtain ⟨⟨hmono, hBaseGrowthLeG⟩, hGAux⟩ := h
  have hle : ∀ x, x ≤ G x := fun x => by
    refine le_trans ?_ (hBaseGrowthLeG x)
    unfold baseGrowth
    exact (by omega : x ≤ a + x + 2).trans (Nat.le_self_pow (by positivity) _)
  have hIterateMono := hmono.monotone_iterate_of_le_map (hle b)
  calc G b = G^[1] b := rfl
    _ ≤ G^[9] b := hIterateMono (by norm_num : 1 ≤ 9)
    _ ≤ G' b := hGAux b

end bounds2

theorem ArithmeticBoundInputs.power_sum_polynomial_exists_after_step : holdsAfterForwardStep RootDerivativePowerSumBound := by
  intro a G G' hS N E
  have hG : (N + E + 2) ^ 5 ≤ G' (N + E) :=
    (add_two_pow_five_le_base_growth a (N + E)).trans ((hS.1.2 (N + E)).trans (le_of_forward_step hS (N + E)))
  obtain ⟨hDegreeAux, hnorm⟩ := power_sum_degree_and_coeff_bounds N E
  refine ⟨weightedPowerSumPoly N E, ⟨?_, ?_⟩, loss_weight_power_sum_poly_represents E⟩
  · exact (total_degree_weighted_power_sum_poly_le N E).trans (hDegreeAux.trans hG)
  · exact (coeff_norm_weighted_power_sum_poly_le N E).trans
      (hnorm.trans (Nat.pow_le_pow_right (by norm_num) hG))

end ArithmeticCore.V.FourPointHypotheses
