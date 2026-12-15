/- Reading edition
Constructs universal integer polynomials for power sums of roots multiplied by their
derivatives using Newton recurrences, with explicit total degree and coefficient bounds.
-/

module

public import P.Vojta.T.TransferCertificateStepStatements

@[expose] public section

noncomputable section
namespace ArithmeticCore.V.Vojta.TransferCertificate
open Polynomial

section norm
variable {σ : Type}

private def coeffL1Norm8 (P : MvPolynomial σ ℤ) : ℕ := ∑ a ∈ P.support, (P.coeff a).natAbs

private theorem coeffL1Norm_add_le2 (P Q : MvPolynomial σ ℤ) :
    coeffL1Norm8 (P + Q) ≤ coeffL1Norm8 P + coeffL1Norm8 Q := by
  classical
  have hP : coeffL1Norm8 P = ∑ a ∈ P.support ∪ Q.support, (P.coeff a).natAbs :=
    Finset.sum_subset Finset.subset_union_left fun a _ ha => by
      simp [MvPolynomial.notMem_support_iff.mp ha]
  have hQ : coeffL1Norm8 Q = ∑ a ∈ P.support ∪ Q.support, (Q.coeff a).natAbs :=
    Finset.sum_subset Finset.subset_union_right fun a _ ha => by
      simp [MvPolynomial.notMem_support_iff.mp ha]
  calc coeffL1Norm8 (P + Q) = ∑ a ∈ P.support ∪ Q.support, ((P + Q).coeff a).natAbs :=
        Finset.sum_subset MvPolynomial.support_add fun a _ ha => by
          rw [MvPolynomial.notMem_support_iff.mp ha, Int.natAbs_zero]
    _ ≤ ∑ a ∈ P.support ∪ Q.support, ((P.coeff a).natAbs + (Q.coeff a).natAbs) :=
        Finset.sum_le_sum fun a _ => by simpa using Int.natAbs_add_le (P.coeff a) (Q.coeff a)
    _ = coeffL1Norm8 P + coeffL1Norm8 Q := by rw [Finset.sum_add_distrib, hP, hQ]

private theorem coeffL1Norm_sum_le2 {ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) :
    coeffL1Norm8 (∑ i ∈ s, f i) ≤ ∑ i ∈ s, coeffL1Norm8 (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [coeffL1Norm8]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (coeffL1Norm_add_le2 _ _).trans (Nat.add_le_add_left ih _)

private theorem coeffL1Norm_monomial (d : σ →₀ ℕ) (r : ℤ) :
    coeffL1Norm8 (MvPolynomial.monomial d r) = r.natAbs := by
  classical
  by_cases h : r = 0 <;> simp [coeffL1Norm8, MvPolynomial.support_monomial, h]

private theorem coeffL1Norm_C (r : ℤ) :
    coeffL1Norm8 (MvPolynomial.C r : MvPolynomial σ ℤ) = r.natAbs := by
  rw [MvPolynomial.C_apply, coeffL1Norm_monomial]

private theorem coeffL1Norm_one : coeffL1Norm8 (1 : MvPolynomial σ ℤ) = 1 := by
  rw [← MvPolynomial.C_1, coeffL1Norm_C]
  rfl

private theorem coeffL1Norm_natCast (n : ℕ) : coeffL1Norm8 (n : MvPolynomial σ ℤ) = n := by
  rw [← map_natCast (MvPolynomial.C : ℤ →+* MvPolynomial σ ℤ), coeffL1Norm_C, Int.natAbs_natCast]

private theorem coeffL1Norm_neg (P : MvPolynomial σ ℤ) : coeffL1Norm8 (-P) = coeffL1Norm8 P := by
  simp [coeffL1Norm8, MvPolynomial.support_neg]

private theorem coeffL1Norm_mul_le (P Q : MvPolynomial σ ℤ) :
    coeffL1Norm8 (P * Q) ≤ coeffL1Norm8 P * coeffL1Norm8 Q := by
  have h : P * Q = ∑ a ∈ P.support, ∑ b ∈ Q.support,
      MvPolynomial.monomial (a + b) (P.coeff a * Q.coeff b) := by
    conv_lhs => rw [P.as_sum, Q.as_sum]
    rw [Finset.sum_mul_sum]
    simp_rw [MvPolynomial.monomial_mul_monomial]
  rw [h]
  refine (coeffL1Norm_sum_le2 _ _).trans ?_
  refine (Finset.sum_le_sum fun a _ => coeffL1Norm_sum_le2 _ _).trans_eq ?_
  simp only [coeffL1Norm_monomial, Int.natAbs_mul]
  rw [coeffL1Norm8, coeffL1Norm8, Finset.sum_mul_sum]

private theorem coeffL1Norm_prod_le {ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) :
    coeffL1Norm8 (∏ i ∈ s, f i) ≤ ∏ i ∈ s, coeffL1Norm8 (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.prod_empty, coeffL1Norm_one]
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    exact (coeffL1Norm_mul_le _ _).trans (Nat.mul_le_mul_left _ ih)

end norm

section GridParams
variable (N : ℕ)

private def coeffVar2 (j : ℕ) : MvPolynomial (Fin N) ℤ :=
  if h : j < N then MvPolynomial.X ⟨j, h⟩ else if j = N then 1 else 0

private def reversedCoeffVar (j : ℕ) : MvPolynomial (Fin N) ℤ := if j ≤ N then coeffVar2 N (N - j) else 0

private def powerSumPoly2 : ℕ → MvPolynomial (Fin N) ℤ
  | 0 => N
  | m + 1 => -((m + 1 : ℕ) : MvPolynomial (Fin N) ℤ) * reversedCoeffVar N (m + 1) -
      ∑ i ∈ Finset.range m, reversedCoeffVar N (i + 1) * powerSumPoly2 (m - i)

private def rootDerivativePowerSumPoly (E : ℕ) : MvPolynomial (Fin N) ℤ :=
  ∑ f : Fin E → Fin (N + 1),
    (∏ t, (((f t : ℕ) + 1 : ℕ) : MvPolynomial (Fin N) ℤ) * coeffVar2 N (f t + 1)) *
      powerSumPoly2 N (∑ t, ((f t : ℕ) + 1))

end GridParams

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

private theorem natDegree_prod_X_sub_C_le : (∏ i, (X - C (ε i))).natDegree ≤ N :=
  (natDegree_prod_le _ _).trans <|
    (Finset.sum_le_sum fun i _ => natDegree_X_sub_C_le (ε i)).trans (by simp)

private theorem aeval_coeffVar (j : ℕ) :
    MvPolynomial.aeval (fun l : Fin N => (∏ i, (X - C (ε i))).coeff l) (coeffVar2 N j) =
      (∏ i, (X - C (ε i))).coeff j := by
  unfold coeffVar2
  split_ifs with h h'
  · simp
  · subst h'
    rw [coeff_prod_X_sub_C_eq_esymm ε le_rfl]
    simp
  · rw [map_zero, coeff_eq_zero_of_natDegree_lt
      ((natDegree_prod_X_sub_C_le ε).trans_lt (by omega))]

private theorem esymm_eq_zero_of_card_lt {j : ℕ} (hj : N < j) : (Finset.univ.val.map ε).esymm j = 0 := by
  rw [Multiset.esymm, Multiset.powersetCard_eq_empty _ (by simpa using hj)]
  simp

private theorem aeval_reversedCoeffVar (j : ℕ) :
    MvPolynomial.aeval (fun l : Fin N => (∏ i, (X - C (ε i))).coeff l) (reversedCoeffVar N j) =
      (-1) ^ j * (Finset.univ.val.map ε).esymm j := by
  unfold reversedCoeffVar
  split_ifs with h
  · rw [aeval_coeffVar, coeff_prod_X_sub_C_eq_esymm ε (Nat.sub_le N j), Nat.sub_sub_self h]
  · rw [map_zero, esymm_eq_zero_of_card_lt ε (by omega), mul_zero]

private theorem sum_antidiagonal_filter_Ioo_eq_sum_range {M : Type} [AddCommMonoid M] (m : ℕ) (F : ℕ × ℕ → M) :
    ∑ a ∈ Finset.HasAntidiagonal.antidiagonal (m + 1) with a.1 ∈ Set.Ioo 0 (m + 1), F a =
      ∑ i ∈ Finset.range m, F (i + 1, m - i) := by
  rw [Finset.sum_filter, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ,
    Finset.sum_range_succ']
  simp only [Set.mem_Ioo, lt_self_iff_false, false_and, and_false, ite_false, add_zero]
  refine Finset.sum_congr rfl fun i hi => ?_
  simp [Finset.mem_range.mp hi]

private theorem newton_identity_power_sum_succ (m : ℕ) :
    ∑ i, ε i ^ (m + 1) =
      -((m + 1 : ℕ) : S) * ((-1) ^ (m + 1) * (Finset.univ.val.map ε).esymm (m + 1)) -
        ∑ i ∈ Finset.range m,
          (-1) ^ (i + 1) * (Finset.univ.val.map ε).esymm (i + 1) * ∑ l, ε l ^ (m - i) := by
  have h := congrArg (MvPolynomial.aeval ε)
    (MvPolynomial.psum_eq_mul_esymm_sub_sum (Fin N) ℤ (m + 1) m.succ_pos)
  rw [sum_antidiagonal_filter_Ioo_eq_sum_range] at h
  simp only [MvPolynomial.psum, map_sub, map_mul, map_sum, map_pow, map_neg, map_one, map_natCast,
    MvPolynomial.aeval_X, MvPolynomial.aeval_esymm_eq_multiset_esymm] at h
  rw [h]
  ring

private theorem aeval_powerSumPoly (k : ℕ) :
    MvPolynomial.aeval (fun l : Fin N => (∏ i, (X - C (ε i))).coeff l) (powerSumPoly2 N k) =
      ∑ i, ε i ^ k := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    cases k with
    | zero => simp [powerSumPoly2]
    | succ m =>
      rw [powerSumPoly2, newton_identity_power_sum_succ ε m]
      simp only [map_sub, map_mul, map_neg, map_natCast, map_sum, aeval_reversedCoeffVar]
      congr 1
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [ih (m - i) (by omega)]

private theorem lossWeight_eq_sum_derivative_coeff (j : Fin N) :
    lossWeight ε j = ∑ n : Fin (N + 1), (((n : ℕ) + 1 : ℕ) : S) *
      (∏ i, (X - C (ε i))).coeff ((n : ℕ) + 1) * ε j ^ ((n : ℕ) + 1) := by
  have hd : (derivative (∏ i, (X - C (ε i)))).natDegree < N + 1 :=
    (natDegree_derivative_le _).trans_lt (by have := natDegree_prod_X_sub_C_le ε; omega)
  rw [lossWeight, eval_eq_sum_range' hd, Finset.sum_mul, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [coeff_derivative]
  push_cast
  ring

private theorem represents_rootDerivativePowerSum (E : ℕ) : RepresentsLossWeightPowerSum E (rootDerivativePowerSumPoly N E) := by
  intro S _ ε
  simp only [rootDerivativePowerSumPoly, map_sum, map_mul, map_prod, map_natCast, aeval_coeffVar,
    aeval_powerSumPoly, lossWeight_eq_sum_derivative_coeff, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Fin.prod_const E, Fintype.prod_sum]
  refine Finset.sum_congr rfl fun f _ => ?_
  simp only [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]

end evaluation

section bounds2
variable (N : ℕ)

private theorem totalDegree_natCast (n : ℕ) : (n : MvPolynomial (Fin N) ℤ).totalDegree = 0 := by
  rw [← map_natCast (MvPolynomial.C : ℤ →+* MvPolynomial (Fin N) ℤ), MvPolynomial.totalDegree_C]

private theorem totalDegree_coeffVar_le_one (j : ℕ) : (coeffVar2 N j).totalDegree ≤ 1 := by
  unfold coeffVar2
  split_ifs
  · exact (MvPolynomial.totalDegree_X _).le
  · simp
  · simp

private theorem coeffL1Norm_coeffVar_le_one (j : ℕ) : coeffL1Norm8 (coeffVar2 N j) ≤ 1 := by
  unfold coeffVar2
  split_ifs
  · rw [MvPolynomial.X, coeffL1Norm_monomial]
    rfl
  · rw [coeffL1Norm_one]
  · simp [coeffL1Norm8]

private theorem totalDegree_reversedCoeffVar_le_one (j : ℕ) : (reversedCoeffVar N j).totalDegree ≤ 1 := by
  unfold reversedCoeffVar
  split_ifs
  · exact totalDegree_coeffVar_le_one N _
  · simp

private theorem coeffL1Norm_reversedCoeffVar_le_one (j : ℕ) : coeffL1Norm8 (reversedCoeffVar N j) ≤ 1 := by
  unfold reversedCoeffVar
  split_ifs
  · exact coeffL1Norm_coeffVar_le_one N _
  · simp [coeffL1Norm8]

private theorem totalDegree_powerSumPoly_le (k : ℕ) : (powerSumPoly2 N k).totalDegree ≤ k := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    cases k with
    | zero => simp [powerSumPoly2, totalDegree_natCast]
    | succ m =>
      rw [powerSumPoly2]
      refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ ?_)
      · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
        rw [MvPolynomial.totalDegree_neg, totalDegree_natCast]
        have := totalDegree_reversedCoeffVar_le_one N (m + 1)
        omega
      · refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun i hi => ?_)
        refine (MvPolynomial.totalDegree_mul _ _).trans ?_
        have h1 := totalDegree_reversedCoeffVar_le_one N (i + 1)
        have h2 := ih (m - i) (by omega)
        omega

private theorem coeffL1Norm_powerSumPoly_le (k : ℕ) :
    coeffL1Norm8 (powerSumPoly2 N k) ≤ (N + 1) * (k + 1).factorial := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    cases k with
    | zero => simp [powerSumPoly2, coeffL1Norm_natCast]
    | succ m =>
      have hsum : coeffL1Norm8 (∑ i ∈ Finset.range m, reversedCoeffVar N (i + 1) * powerSumPoly2 N (m - i)) ≤
          m * ((N + 1) * (m + 1).factorial) := by
        refine (coeffL1Norm_sum_le2 _ _).trans ((Finset.sum_le_card_nsmul _ _
          ((N + 1) * (m + 1).factorial) fun i hi => ?_).trans (by simp))
        refine (coeffL1Norm_mul_le _ _).trans ?_
        calc coeffL1Norm8 (reversedCoeffVar N (i + 1)) * coeffL1Norm8 (powerSumPoly2 N (m - i))
            ≤ 1 * ((N + 1) * (m - i + 1).factorial) :=
              Nat.mul_le_mul (coeffL1Norm_reversedCoeffVar_le_one N _) (ih _ (by omega))
          _ ≤ (N + 1) * (m + 1).factorial := by
              rw [one_mul]
              exact Nat.mul_le_mul_left _ (Nat.factorial_le (by omega))
      have hNegMulBound :
          coeffL1Norm8 (-((m + 1 : ℕ) : MvPolynomial (Fin N) ℤ) * reversedCoeffVar N (m + 1)) ≤ m + 1 := by
        refine (coeffL1Norm_mul_le _ _).trans ?_
        rw [coeffL1Norm_neg, coeffL1Norm_natCast]
        simpa using Nat.mul_le_mul_left (m + 1) (coeffL1Norm_reversedCoeffVar_le_one N (m + 1))
      rw [powerSumPoly2, sub_eq_add_neg]
      refine (coeffL1Norm_add_le2 _ _).trans ?_
      rw [coeffL1Norm_neg, Nat.factorial_succ (m + 1)]
      have hf := Nat.self_le_factorial (m + 1)
      generalize (m + 1).factorial = F at hf hsum ⊢
      nlinarith

private theorem prod_coeffVar_bounds {E : ℕ} (f : Fin E → Fin (N + 1)) :
    (∏ t, (((f t : ℕ) + 1 : ℕ) : MvPolynomial (Fin N) ℤ) * coeffVar2 N (f t + 1)).totalDegree ≤ E ∧
      coeffL1Norm8 (∏ t, (((f t : ℕ) + 1 : ℕ) : MvPolynomial (Fin N) ℤ) * coeffVar2 N (f t + 1)) ≤
        (N + 1) ^ E ∧ ∑ t, ((f t : ℕ) + 1) ≤ E * (N + 1) := by
  refine ⟨(MvPolynomial.totalDegree_finsetProd _ _).trans ?_,
    (coeffL1Norm_prod_le _ _).trans ?_, (Finset.sum_le_card_nsmul _ _ (N + 1) fun t _ => ?_).trans ?_⟩
  · refine (Finset.sum_le_card_nsmul _ _ 1 fun t _ => ?_).trans (by simp)
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [totalDegree_natCast, zero_add]
    exact totalDegree_coeffVar_le_one N _
  · refine (Finset.prod_le_pow_card _ _ (N + 1) fun t _ => ?_).trans (by simp)
    refine (coeffL1Norm_mul_le _ _).trans ?_
    rw [coeffL1Norm_natCast]
    have := (f t).isLt
    have := coeffL1Norm_coeffVar_le_one N ((f t : ℕ) + 1)
    nlinarith
  · exact Nat.succ_le_of_lt (f t).isLt
  · simp

private theorem totalDegree_rootDerivativePowerSumPoly_le (E : ℕ) :
    (rootDerivativePowerSumPoly N E).totalDegree ≤ E + E * (N + 1) := by
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun f _ => ?_)
  obtain ⟨h1, -, h3⟩ := prod_coeffVar_bounds N f
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  have := totalDegree_powerSumPoly_le N (∑ t, ((f t : ℕ) + 1))
  omega

private theorem coeffL1Norm_rootDerivativePowerSumPoly_le (E : ℕ) :
    coeffL1Norm8 (rootDerivativePowerSumPoly N E) ≤
      (N + 1) ^ E * ((N + 1) ^ E * ((N + 1) * (E * (N + 1) + 1).factorial)) := by
  refine (coeffL1Norm_sum_le2 _ _).trans ((Finset.sum_le_card_nsmul _ _
    ((N + 1) ^ E * ((N + 1) * (E * (N + 1) + 1).factorial)) fun f _ => ?_).trans (by simp))
  obtain ⟨-, h2, h3⟩ := prod_coeffVar_bounds N f
  refine (coeffL1Norm_mul_le _ _).trans (Nat.mul_le_mul h2 ?_)
  exact (coeffL1Norm_powerSumPoly_le N _).trans
    (Nat.mul_le_mul_left _ (Nat.factorial_le (Nat.succ_le_succ h3)))

private theorem rootDerivativePowerSum_bounds_le_growth {G : ℕ → ℕ} (hG : Good G) (N E : ℕ) :
    E + E * (N + 1) ≤ G (G (N + E)) ∧
      (N + 1) ^ E * ((N + 1) ^ E * ((N + 1) * (E * (N + 1) + 1).factorial)) ≤
        2 ^ G (G (N + E)) := by
  obtain ⟨-, hGrowth59⟩ := hG
  have hy := hGrowth59 (N + E)
  set y := G (N + E)
  have h2 : (N + E + 2) ^ 2 ≤ (N + E + 2) ^ (N + E + 2) :=
    Nat.pow_le_pow_right (by omega) (by omega)
  have hK : 2 * E + 1 + (E * (N + 1) + 1) ≤ y := by nlinarith
  have hN : N + 1 ≤ y := by nlinarith
  have hSqLe : y * y ≤ G y := by
    have h := hGrowth59 y
    have : (y + 2) ^ 2 ≤ (y + 2) ^ (y + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    nlinarith
  refine ⟨by nlinarith, ?_⟩
  calc _ ≤ y ^ E * (y ^ E * (y * y ^ (E * (N + 1) + 1))) := by
        gcongr
        exact (Nat.factorial_le_pow _).trans (Nat.pow_le_pow_left (by omega) _)
    _ = y ^ (2 * E + 1 + (E * (N + 1) + 1)) := by ring
    _ ≤ y ^ y := Nat.pow_le_pow_right (by omega) hK
    _ ≤ (2 ^ y) ^ y := Nat.pow_le_pow_left Nat.lt_two_pow_self.le _
    _ = 2 ^ (y * y) := (pow_mul 2 y y).symm
    _ ≤ 2 ^ G y := Nat.pow_le_pow_right (by norm_num) hSqLe

private theorem growth_twice_le_iterated_lift {G G' : ℕ → ℕ} (hIndexJ : IteratedLift 1 G G') (b : ℕ) : G (G b) ≤ G' b := by
  obtain ⟨⟨hmono, hGrowth59⟩, hJ2⟩ := hIndexJ
  have hle : ∀ x, x + 2 ≤ G x := fun x =>
    (Nat.le_self_pow (by omega : x + 2 ≠ 0) (x + 2)).trans (hGrowth59 x)
  have hIterMono := hmono.monotone_iterate_of_le_map (by have := hle b; omega : b ≤ G b)
  have hTwoLe : 2 ≤ G^[99] b :=
    (by rw [Function.iterate_one]; have := hle b; omega : 2 ≤ G^[1] b).trans
      (hIterMono (by norm_num : 1 ≤ 99))
  calc G (G b) = G^[2] b := rfl
    _ ≤ G^[G^[99] b] b := hIterMono hTwoLe
    _ ≤ G' b := by simpa [jump2] using hJ2 b

end bounds2

theorem root_derivative_power_sum_bound : powerSumPolynomialStep := by
  intro G G' hIndexJ N E
  have hTorusMul := growth_twice_le_iterated_lift hIndexJ (N + E)
  obtain ⟨hHomog, hnorm⟩ := rootDerivativePowerSum_bounds_le_growth hIndexJ.1 N E
  refine ⟨rootDerivativePowerSumPoly N E, ⟨?_, ?_⟩, represents_rootDerivativePowerSum E⟩
  · exact (totalDegree_rootDerivativePowerSumPoly_le N E).trans (hHomog.trans hTorusMul)
  · exact (coeffL1Norm_rootDerivativePowerSumPoly_le N E).trans
      (hnorm.trans (Nat.pow_le_pow_right (by norm_num) hTorusMul))

end ArithmeticCore.V.Vojta.TransferCertificate
