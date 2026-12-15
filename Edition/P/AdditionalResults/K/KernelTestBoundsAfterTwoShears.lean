/- Reading edition
Controls the degree and coefficient norm of an integer polynomial after two inverse shears
and establishes the bounded kernel test construction.
-/

import Mathlib
import P.AdditionalResults.P.PolynomialEliminationAndCoreReduction
import P.AdditionalResults.T.TaylorTailAndEliminationAdicEstimates
import P.AdditionalResults.P.PolynomialCoefficientNormAndDegreeBounds
import P.AdditionalResults.I.IteratedPolynomialDerivationEstimates
import P.AdditionalResults.T.TaylorTailEliminationNormBounds
import P.AdditionalResults.S.ShearCoordinateChangeLemmas
import P.AdditionalResults.K.KernelTestShearAndParameterBounds
import P.AdditionalResults.K.KernelTestMonomialAndAdicBounds
import P.AdditionalResults.I.IntegralAuxiliaryPolynomialWithHeights

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace CyclicIsogenyBounds.X.KernelTestConstruction

open MvPolynomial NumberField IsDedekindDomain CyclicIsogenyBounds.G CyclicIsogenyBounds.E

noncomputable section

theorem kernel_test_bounds_two_inverse_shears (δ z D1 T' : ℕ) (hδ : 1024 ≤ δ) (hZEq4 : z ≤ 10) (hDOneUpper : D1 ≤ δ ^ 673) (hD1 : 1 ≤ D1)
    (hUpper22 : T' ≤ δ ^ 673) (hSum8 w : Fin 10) (c1 c2 : Fin 10 → ℕ) (hc1 : ∀ i, c1 i ≤ δ ^ 14 + 1)
    (hcBound3 : ∀ i, c2 i ≤ δ ^ 62 + 1) (v : (Fin z → Fin D1) → ℤ)
    (hvb : ∀ ι, |v ι| ≤ 2 ^ ((Fintype.card (Fin z → Fin D1) + 10 * T' * (10 * D1 + δ ^ 63 * T' + 1) ^ 10) *
      (2 * δ ^ 1534 + (Fintype.card (Fin z → Fin D1) + 10 * T' * (10 * D1 + δ ^ 63 * T' + 1) ^ 10)))) :
    KernelTestBounds (bind₁ (inverseShearMatrix2 w c1) (bind₁ (inverseShearMatrix2 hSum8 c2) (∑ ι, v ι • monomial (isFormula_exists_index z D1 ι) (1 : ℤ))))
      (signedCoordinateSum δ) := by
  have h2 : 2 ≤ δ := by omega
  have h1 : 1 ≤ δ := by omega
  set auxPoly2 : TenVarPoly := ∑ ι, v ι • monomial (isFormula_exists_index z D1 ι) (1 : ℤ) with hXDeriv
  have hD0 : 10 * D1 ≤ δ ^ 674 := by
    calc 10 * D1 ≤ δ * δ ^ 673 := Nat.mul_le_mul (by omega) hDOneUpper
      _ = δ ^ 674 := by rw [← pow_succ']
  have hDegreeBound8 : auxPoly2.totalDegree ≤ δ ^ 674 := (padded_monomial_sum_total_degree_le z D1 v).trans hD0
  have hNondegAll : D1 ^ z ≤ δ ^ 6730 :=
    calc D1 ^ z ≤ D1 ^ 10 := Nat.pow_le_pow_right hD1 hZEq4
      _ ≤ (δ ^ 673) ^ 10 := Nat.pow_le_pow_left hDOneUpper 10
      _ = δ ^ 6730 := by rw [← pow_mul]
  have hNSpec2 : Fintype.card (Fin z → Fin D1) + 10 * T' * (10 * D1 + δ ^ 63 * T' + 1) ^ 10 ≤ δ ^ 8045 := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    have hDeltaPow : δ ^ 63 * T' ≤ δ ^ 736 := by
      calc _ ≤ δ ^ 63 * δ ^ 673 := Nat.mul_le_mul le_rfl hUpper22
        _ = δ ^ 736 := by rw [← pow_add]
    have finiteness_branch_of_auxiliary_results : 10 * D1 + δ ^ 63 * T' + 1 ≤ δ ^ 737 := by
      have a1 : δ ^ 674 ≤ δ ^ 736 := Nat.pow_le_pow_right h1 (by norm_num)
      have a2 : 1 ≤ δ ^ 736 := Nat.one_le_pow _ _ (by omega)
      have a3 : 3 * δ ^ 736 ≤ δ ^ 737 := by
        calc 3 * δ ^ 736 ≤ δ * δ ^ 736 := Nat.mul_le_mul_right _ (by omega)
          _ = δ ^ 737 := by rw [← pow_succ']
      omega
    have slotLabels : 10 * T' ≤ δ ^ 674 := by
      calc 10 * T' ≤ δ * δ ^ 673 := Nat.mul_le_mul (by omega) hUpper22
        _ = δ ^ 674 := by rw [← pow_succ']
    have widthFactor : 10 * T' * (10 * D1 + δ ^ 63 * T' + 1) ^ 10 ≤ δ ^ 8044 := by
      calc _ ≤ δ ^ 674 * (δ ^ 737) ^ 10 := Nat.mul_le_mul slotLabels (Nat.pow_le_pow_left finiteness_branch_of_auxiliary_results 10)
        _ = δ ^ 8044 := by rw [← pow_mul, ← pow_add]
    exact (Nat.add_le_add hNondegAll widthFactor).trans (add_powers_le_higher_power h2 (by norm_num) (by norm_num))
  set systemSize := Fintype.card (Fin z → Fin D1) + 10 * T' * (10 * D1 + δ ^ 63 * T' + 1) ^ 10 with hSizeDef2
  have hE : systemSize * (2 * δ ^ 1534 + systemSize) ≤ δ ^ 16091 := by
    have : 2 * δ ^ 1534 + systemSize ≤ δ ^ 8046 := by
      have : 2 * δ ^ 1534 ≤ δ ^ 1535 := by
        calc 2 * δ ^ 1534 ≤ δ * δ ^ 1534 := Nat.mul_le_mul_right _ h2
          _ = δ ^ 1535 := by rw [← pow_succ']
      exact (Nat.add_le_add this hNSpec2).trans (add_powers_le_higher_power h2 (by norm_num) (by norm_num))
    calc _ ≤ δ ^ 8045 * δ ^ 8046 := Nat.mul_le_mul hNSpec2 this
      _ = δ ^ 16091 := by rw [← pow_add]
  have hvBound4 : ∀ ι, (v ι).natAbs ≤ 2 ^ δ ^ 16091 := fun ι => by
    have h4 : (2 : ℤ) ^ (systemSize * (2 * δ ^ 1534 + systemSize)) ≤ 2 ^ δ ^ 16091 :=
      pow_le_pow_right₀ (by norm_num) hE
    have h5 := (hvb ι).trans h4
    rw [← Int.natCast_natAbs] at h5
    exact_mod_cast h5
  have hDoubleLe : δ ^ 62 + 1 + 1 ≤ δ ^ 63 := by
    have : 2 ≤ δ ^ 62 := h2.trans (Nat.le_self_pow (by norm_num) δ)
    exact (show δ ^ 62 + 1 + 1 ≤ δ ^ 62 + δ ^ 62 by omega).trans (add_powers_le_higher_power h2 (by norm_num) (by norm_num))
  have hPowLe2 : δ ^ 14 + 1 + 1 ≤ δ ^ 15 := by
    have : 2 ≤ δ ^ 14 := h2.trans (Nat.le_self_pow (by norm_num) δ)
    exact (show δ ^ 14 + 1 + 1 ≤ δ ^ 14 + δ ^ 14 by omega).trans (add_powers_le_higher_power h2 (by norm_num) (by norm_num))
  have hOneLeF : mvPolynomialCoeffNorm auxPoly2 ≤ 2 ^ δ ^ 16092 :=
    (padded_monomial_sum_coeff_norm_le z D1 v _ hvBound4).trans (transcendental_const_mul h2 (le_two_pow_of_le_delta_pow hNondegAll) le_rfl (by norm_num) (by norm_num))
  have hNormSq : mvPolynomialCoeffNorm (bind₁ (inverseShearMatrix2 hSum8 c2) auxPoly2) ≤ 2 ^ δ ^ 16093 :=
    (inverse_shear_coeff_norm_le hSum8 c2 _ hcBound3 auxPoly2).trans (transcendental_const_mul h2 hOneLeF (pow_le_two_pow_delta_pow h1 (le_two_pow_of_le_delta_pow hDoubleLe) hDegreeBound8 (show 63 + 674 ≤ 737 by norm_num))
      (by norm_num) (by norm_num))
  have hBindDegree : (bind₁ (inverseShearMatrix2 hSum8 c2) auxPoly2).totalDegree ≤ δ ^ 674 := by
    rw [total_degree_inverse_shear hSum8 c2 _ hcBound3]; exact hDegreeBound8
  refine ⟨?_, ?_⟩
  · rw [total_degree_inverse_shear w c1 _ hc1]
    refine hBindDegree.trans ?_
    unfold signedCoordinateSum; exact Nat.pow_le_pow_right h1 (by norm_num)
  · refine (inverse_shear_coeff_norm_le w c1 _ hc1 _).trans ((transcendental_const_mul h2 hNormSq (pow_le_two_pow_delta_pow h1 (le_two_pow_of_le_delta_pow hPowLe2) hBindDegree
      (show 15 + 674 ≤ 689 by norm_num)) (show 16093 < 16094 by norm_num) (by norm_num)).trans ?_)
    unfold signedCoordinateSum; exact Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right h1 (by norm_num))

set_option maxHeartbeats 400000 in
theorem bounded_kernel_test_construction : BoundedKernelTestConstruction := by
  intro F _ _ y q z δ K ξ lam mu m hK hDeltaMul3 hS w hw c1 hc1 c N weightAt α β' hc hNBound hNBound2 hRewrite12 hPApply hNatDegEq hPrimePowLe
    hValAlpha hValBeta hAlphaBound2 hBeta2 hNormPos8 hBetaMemSet hbv hNonneg6 hBounded3 hMapEval
  obtain ⟨hZEq4, hLP, hSystemAux, hSpec9, hXiAux10⟩ := hS
  have hδ : 1024 ≤ δ := hK.trans hDeltaMul3
  have hK1 : 1 ≤ K := by omega
  have h2 : 2 ≤ δ := by omega
  have h1 : 1 ≤ δ := by omega
  obtain ⟨hUpper22, hsum, -, hDOneUpper⟩ := intermediate_bounds_of_final_bound δ K hδ hK1 hDeltaMul3
  set b' := α * N.coeff 0 + β' * weightAt.leadingCoeff with hb'
  have hbPrimeNe : b' ≠ 0 := by
    intro h; rw [h, totalDegree_zero] at hNonneg6; exact lt_irrefl _ hNonneg6
  have hz2 : 2 ≤ z := by
    by_contra hz
    have e : lowerIndexFinset (z - 1) = ∅ := by ext i; simp [lowerIndexFinset]; omega
    rw [e, Finset.subset_empty] at hbv
    have e2 := (vars_eq_empty_iff_eq_C).1 hbv
    rw [e2, totalDegree_C] at hNonneg6; exact lt_irrefl _ hNonneg6
  set hSum8 : Fin 10 := ⟨z - 2, by omega⟩ with hj2
  have hIndexLt2 : hSum8 < w := by rw [Fin.lt_def]; simp only [hSum8]; omega
  have hProjection6 : b'.vars ⊆ le_ack_five_factorial_add hSum8 := hbv.trans (by
    intro i; simp only [lowerIndexFinset, le_ack_five_factorial_add, Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def, hSum8]; omega)
  obtain ⟨c2, hErrLe3, -, -, hChoiceAux⟩ := nullstellensatz_points 10 hSum8 b' hbPrimeNe hProjection6 ℚ 1 0 (Or.inl one_ne_zero)
  have hcBound3 : ∀ i, c2 i ≤ δ ^ 62 + 1 := fun i => (hErrLe3 i).trans (by omega)
  set WeightedMaximum : TenVarPoly →+* TenVarPoly := (bind₁ (shearMatrix hSum8 c2) : TenVarPoly →ₐ[ℤ] TenVarPoly).toRingHom with hS2
  set D1 := δ ^ 86 * (20 * δ ^ 63 * K) ^ 9 + 1 with hD1
  set T' := K * (10 * D1) with hT'
  set μ := finalDegreeBound δ with hμ
  set k := weightAt.natDegree with hk'
  have hk : k ≤ δ ^ 43 := le_trans (Nat.le_add_left _ _) (hNatDegEq k le_rfl)
  have hPBound2 : ∀ n, (weightAt.coeff n).totalDegree ≤ δ ^ 43 := fun n => by
    by_cases hn : n ≤ k
    · exact le_trans (Nat.le_add_right _ _) (hNatDegEq n hn)
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]; simp
  have hOneLeLam : ∀ i, (lam i).totalDegree ≤ 1 := fun i => total_degree_le_one_of_homogeneous _ (hLP.1 i).1
  have hbd' : ∀ p : TenVarPoly, (((bind₁ lam : TenVarPoly →ₐ[ℤ] TenVarPoly) : TenVarPoly →+* TenVarPoly) p).totalDegree ≤ p.totalDegree :=
    fun p => (polynomial_substitution_bounds _ _ p lam).2 hOneLeLam
  have hX1 : LatticeExpression (Polynomial.X * (scaledTaylorTail μ (T' + μ) c).map (bind₁ lam)) 0 (2 * μ + 5) :=
    coeff_degree_bound_mono (coeff_degree_bound_of_zero_const (coeff_degree_bound_mul2 (coeff_degree_bound_X 2) (coeff_degree_bound_map _ hbd' (scaled_tail_affine_degree_bound μ (T' + μ) c)))
      (Polynomial.coeff_X_mul_zero _)) le_rfl (by omega)
  have hXZero : LatticeExpression (Polynomial.X * (scaledTaylorTail μ (T' + μ) c).map (bind₁ lam)) (0 + 2 * (T' + μ)) 0 :=
    coeff_degree_bound_mul2 (coeff_degree_bound_X 0) (coeff_degree_bound_map _ hbd' (scaled_tail_uniform_degree_bound μ (T' + μ) c))
  have hSubschemeNoetherian : LatticeExpression N (δ ^ 14) 0 := fun n => by simpa using (hRewrite12 n).2.1
  have hInitialEstimate2 := elimination_coeff_degree_bound lam μ T' c N weightAt α β' 0 (2 * μ + 5) (δ ^ 62) (δ ^ 62) (δ ^ 14) (δ ^ 43)
    hX1 hAlphaBound2 hBeta2 hSubschemeNoetherian hPBound2
  have hShiftedEstimate2 := elimination_coeff_degree_bound lam μ T' c N weightAt α β' (0 + 2 * (T' + μ)) 0 (δ ^ 62) (δ ^ 62) (δ ^ 14) (δ ^ 43)
    hXZero hAlphaBound2 hBeta2 hSubschemeNoetherian hPBound2
  have hT := torsion_le_of_dvd δ T' hδ hUpper22

  have hDeltaPowSucc : δ * δ ^ 674 = δ ^ 675 := by rw [← pow_succ']
  have hNonvanish7 : δ ^ 62 + δ ^ 14 + (δ ^ 62 + (δ ^ 43 + k * (0 + 2 * (T' + μ)))) ≤ δ ^ 720 := by
    have e1 : k * (0 + 2 * (T' + μ)) ≤ δ ^ 718 := by
      calc _ ≤ δ ^ 43 * (δ * δ ^ 674) := Nat.mul_le_mul hk (by nlinarith)
        _ = δ ^ 718 := by rw [← pow_succ', ← pow_add]
    have a1 : δ ^ 62 ≤ δ ^ 718 := Nat.pow_le_pow_right h1 (by norm_num)
    have a2 : δ ^ 14 ≤ δ ^ 718 := Nat.pow_le_pow_right h1 (by norm_num)
    have a3 : δ ^ 43 ≤ δ ^ 718 := Nat.pow_le_pow_right h1 (by norm_num)
    have hMulLeftLe : 5 * δ ^ 718 ≤ δ ^ 720 := by
      have : δ ^ 720 = δ ^ 2 * δ ^ 718 := by rw [← pow_add]
      rw [this]; exact Nat.mul_le_mul_right _ (by nlinarith)
    omega
  have hLamNorm : ∀ i, mvPolynomialCoeffNorm (lam i) ≤ 2 ^ (δ ^ 2) := fun i => (hLP.1 i).2
  have hRStep2 := elimination_norm_le_two_pow_delta1533 δ T' c hδ hUpper22 hc lam hLamNorm N weightAt α β' hNBound2 (fun i => (hRewrite12 i).2.2) hk hPrimePowLe hNormPos8 hBetaMemSet
  have hN := input_coeff_norm_le_two_pow_delta314 δ hδ N hNBound2 (fun i => (hRewrite12 i).2.2)
  have hDoubleLe : δ ^ 62 + 1 + 1 ≤ δ ^ 63 := by
    have : 2 ≤ δ ^ 62 := h2.trans (Nat.le_self_pow (by norm_num) δ)
    exact (show δ ^ 62 + 1 + 1 ≤ δ ^ 62 + δ ^ 62 by omega).trans (add_powers_le_higher_power h2 (by norm_num) (by norm_num))
  have hDegreePreserved : ∀ p : TenVarPoly, (WeightedMaximum p).totalDegree = p.totalDegree := fun p => shear_forward_weight_bounds hSum8 c2 _ hcBound3 p
  have hSubstNorm : ∀ p : TenVarPoly, mvPolynomialCoeffNorm (WeightedMaximum p) ≤ mvPolynomialCoeffNorm p * (δ ^ 62 + 1 + 1) ^ p.totalDegree :=
    fun p => shift_norm_bound hSum8 c2 _ hcBound3 p
  have hLeadPreserved : ∀ j', hSum8 < j' → ∀ H : TenVarPoly, IsLeadOutput j' H → IsLeadOutput j' (WeightedMaximum H) :=
    fun j' h H hH => is_lead_output_shear_of_lt hSum8 c2 _ hcBound3 j' h H hH
  set base : Fin 10 → Polynomial TenVarPoly := fun j =>
    if j = hSum8 then combinedEliminationPolynomial lam μ T' c N weightAt α β' else if j = w then N else Polynomial.C (m j) with hbase
  set Rel : Fin 10 → Polynomial TenVarPoly := fun j => (base j).map WeightedMaximum with hHeightEstimates
  have hCases : ∀ j : Fin 10, z - 2 ≤ j.val → j = hSum8 ∨ j = w ∨ (z ≤ j.val ∧ j ≠ hSum8 ∧ j ≠ w) := by
    intro j hj
    by_cases a : j = hSum8
    · exact Or.inl a
    · by_cases b : j = w
      · exact Or.inr (Or.inl b)
      · refine Or.inr (Or.inr ⟨?_, a, b⟩)
        have a' : j.val ≠ z - 2 := fun h => a (Fin.ext h)
        have b' : j.val ≠ w.val := fun h => b (Fin.ext h)
        omega
  have hb2 : base hSum8 = combinedEliminationPolynomial lam μ T' c N weightAt α β' := by simp [hbase]
  have hbw : base w = N := by simp [hbase, (ne_of_lt hIndexLt2).symm]
  have hbo : ∀ j, j ≠ hSum8 → j ≠ w → base j = Polynomial.C (m j) := fun j a b => by simp [hbase, a, b]
  have hFactorialPowNe : ((((T' + μ).factorial ^ k : ℕ) : ℤ)) ≠ 0 := by positivity
  have hRBound : (Rel hSum8).coeff 0 = C (((T' + μ).factorial ^ k : ℕ) : ℤ) * bind₁ (shearMatrix hSum8 c2) b' := by
    show (Polynomial.map WeightedMaximum (base hSum8)).coeff 0 = _
    rw [Polynomial.coeff_map, hb2, elimination_coeff_zero, map_mul, hS2]
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, bind₁_C_right, b', hk']

  have hRelLead : ∀ j : Fin 10, z - 2 ≤ j.val → IsLeadOutput j ((Rel j).coeff 0) := by
    intro j hj
    rcases hCases j hj with h | h | ⟨hzAux3, a, b⟩
    · rw [h, hRBound]; exact is_lead_output_C_mul hSum8 _ hFactorialPowNe _ ⟨hChoiceAux, by rw [shear_forward_weight_bounds hSum8 c2 _ hcBound3]; exact hNonneg6⟩
    · rw [h]; show IsLeadOutput w ((Polynomial.map WeightedMaximum (base w)).coeff 0)
      rw [Polynomial.coeff_map, hbw]; exact hLeadPreserved w hIndexLt2 _ hNBound
    · show IsLeadOutput j ((Polynomial.map WeightedMaximum (base j)).coeff 0)
      rw [Polynomial.coeff_map, hbo j a b, Polynomial.coeff_C_zero]
      exact hLeadPreserved j (by rw [Fin.lt_def]; simp only [hSum8]; omega) _ (hSpec9 j hzAux3).1
  have hAStep : δ ^ 62 + δ ^ 14 + (δ ^ 62 + (δ ^ 43 + k * 0)) + (2 * μ + 5) ≤ δ ^ 63 := by
    have a1 : δ ^ 14 ≤ δ ^ 62 := Nat.pow_le_pow_right h1 (by norm_num)
    have a2 : δ ^ 43 ≤ δ ^ 62 := Nat.pow_le_pow_right h1 (by norm_num)
    have a3 : μ ≤ δ ^ 62 := Nat.pow_le_pow_right h1 (by norm_num)
    have hMulLeftLe : 5 ≤ δ ^ 62 := (show 5 ≤ δ by omega).trans (Nat.le_self_pow (by norm_num) δ)
    have hMulRightLe : 7 * δ ^ 62 ≤ δ ^ 63 := by rw [pow_succ]; nlinarith
    simp only [mul_zero, add_zero]; omega
  have hdeg : ∀ j : Fin 10, z - 2 ≤ j.val → ∀ i, 1 ≤ i → ((Rel j).coeff i).totalDegree ≤ δ ^ 63 * i := by
    intro j hj i hi
    show ((Polynomial.map WeightedMaximum (base j)).coeff i).totalDegree ≤ _
    rw [Polynomial.coeff_map]
    rcases hCases j hj with h | h | ⟨hzAux3, a, b⟩
    · rw [h, hb2, hDegreePreserved]
      refine (hInitialEstimate2 i).trans ?_
      calc _ ≤ (δ ^ 62 + δ ^ 14 + (δ ^ 62 + (δ ^ 43 + k * 0))) * i + (2 * μ + 5) * i :=
            Nat.add_le_add_right (Nat.le_mul_of_pos_right _ hi) _
        _ = _ := by ring
        _ ≤ δ ^ 63 * i := Nat.mul_le_mul_right _ hAStep
    · rw [h, hbw, hDegreePreserved]
      refine (hRewrite12 i).2.1.trans ?_
      exact (Nat.pow_le_pow_right h1 (by norm_num)).trans (Nat.le_mul_of_pos_right _ hi)
    · rw [hbo j a b, Polynomial.coeff_C, if_neg (by omega)]; simp
  have hnAux : ∀ j : Fin 10, z - 2 ≤ j.val →
      ∑ i ∈ (Rel j).support, mvPolynomialCoeffNorm ((Rel j).coeff i) ≤ 2 ^ (δ ^ 1534) := by
    intro j hj
    show dominanceTransferBound (Polynomial.map WeightedMaximum (base j)) ≤ _
    rcases hCases j hj with h | h | ⟨hzAux3, a, b⟩
    · rw [h, hb2]
      exact (poly_coeff_norm_map_shear_le hSum8 c2 _ hcBound3 _ (δ ^ 720) (coeff_degree_bound_mono hShiftedEstimate2 hNonvanish7 le_rfl)).trans
        (transcendental_const_mul h2 hRStep2 (pow_le_two_pow_delta_pow h1 (le_two_pow_of_le_delta_pow hDoubleLe) le_rfl (show 63 + 720 ≤ 783 by norm_num)) (by norm_num) (by norm_num))
    · rw [h, hbw]
      exact (poly_coeff_norm_map_shear_le hSum8 c2 _ hcBound3 _ (δ ^ 14) hSubschemeNoetherian).trans (two_pow_delta_pow_bound_mono h1 (transcendental_const_mul (e := 315) h2 hN
        (pow_le_two_pow_delta_pow h1 (le_two_pow_of_le_delta_pow hDoubleLe) le_rfl (show 63 + 14 ≤ 77 by norm_num)) (by norm_num) (by norm_num)) (by norm_num))
    · rw [hbo j a b, Polynomial.map_C]
      refine (poly_coeff_norm_C_le _).trans ((hSubstNorm (m j)).trans (two_pow_delta_pow_bound_mono h1 (transcendental_const_mul (e := 65) h2 (hSpec9 j hzAux3).2.2
        (pow_le_two_pow_delta_pow h1 (le_two_pow_of_le_delta_pow hDoubleLe) ((hSpec9 j hzAux3).2.1.trans (pow_one δ).symm.le) (show 63 + 1 ≤ 64 by norm_num))
        (by norm_num) (by norm_num)) (by norm_num)))

  have hρ : ∏ j ∈ upperIndices (n := 10) (z - 2), ((Rel j).coeff 0).totalDegree ≤ δ ^ 86 := by
    have hInd2 : upperIndices (n := 10) (z - 2) = insert hSum8 (insert w (upperIndices z)) := by
      ext j; simp only [upperIndices, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, hSum8, Fin.ext_iff]
      omega
    have hn1 : hSum8 ∉ insert w (upperIndices (n := 10) z) := by
      simp only [upperIndices, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, hSum8, Fin.ext_iff]; omega
    have hn2 : w ∉ upperIndices (n := 10) z := by
      simp only [upperIndices, Finset.mem_filter, Finset.mem_univ, true_and]; omega
    rw [hInd2, Finset.prod_insert hn1, Finset.prod_insert hn2]
    have e1 : ((Rel hSum8).coeff 0).totalDegree ≤ δ ^ 62 := by
      rw [hRBound, total_degree_C_mul_of_ne_zero _ hFactorialPowNe, shear_forward_weight_bounds hSum8 c2 _ hcBound3]; exact hBounded3
    have e2 : ((Rel w).coeff 0).totalDegree ≤ δ ^ 14 := by
      show ((Polynomial.map WeightedMaximum (base w)).coeff 0).totalDegree ≤ _
      rw [Polynomial.coeff_map, hbw, hDegreePreserved]; exact (hRewrite12 0).2.1
    have hcard : (upperIndices (n := 10) z).card ≤ 8 :=
      (Finset.card_le_card (fun j hj => by
        simp only [upperIndices, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢; omega :
          upperIndices (n := 10) z ⊆ upperIndices (n := 10) 2)).trans (by decide)
    have e3 : ∏ j ∈ upperIndices (n := 10) z, ((Rel j).coeff 0).totalDegree ≤ δ ^ 8 := by
      refine (Finset.prod_le_pow_card _ _ δ fun j hj => ?_).trans (Nat.pow_le_pow_right h1 hcard)
      have hzAux3 : z ≤ j.val := by simpa [upperIndices] using hj
      have a : j ≠ hSum8 := fun h => by rw [h] at hzAux3; simp only [hSum8] at hzAux3; omega
      have b : j ≠ w := fun h => by rw [h] at hzAux3; omega
      show ((Polynomial.map WeightedMaximum (base j)).coeff 0).totalDegree ≤ _
      rw [Polynomial.coeff_map, hbo j a b, Polynomial.coeff_C_zero, hDegreePreserved]; exact (hSpec9 j hzAux3).2.1
    calc _ ≤ δ ^ 62 * (δ ^ 14 * δ ^ 8) := Nat.mul_le_mul e1 (Nat.mul_le_mul e2 e3)
      _ = δ ^ 84 := by rw [← pow_add, ← pow_add]
      _ ≤ δ ^ 86 := Nat.pow_le_pow_right h1 (by norm_num)
  have hCount : T' * (∏ j ∈ upperIndices (n := 10) (z - 2), ((Rel j).coeff 0).totalDegree) *
      (10 * D1 + δ ^ 63 * T' + 1) ^ (z - 2) < Fintype.card (Fin z → Fin D1) := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    exact kernel_constraint_count_lt_box_card δ K z _ hδ hK1 hDeltaMul3 hz2 hZEq4 hρ
  obtain ⟨v, hNz2, hvb, IsIntertwining, -, -, hcong⟩ := integral_auxiliary_polynomial_holds 10 (z - 2) T' (δ ^ 63) (10 * D1) (δ ^ 1534) Rel
    (Fin z → Fin D1) (fun ι => monomial (isFormula_exists_index z D1 ι) (1 : ℤ)) hRelLead hdeg (fun ι => padded_monomial_total_degree_le z D1 ι)
    (fun ι => (coeff_norm_monomial_one_le _).trans Nat.one_le_two_pow) hnAux hCount

  beta_reduce at hcong
  set auxPoly2 : TenVarPoly := ∑ ι, v ι • monomial (isFormula_exists_index z D1 ι) (1 : ℤ) with hXDeriv
  refine ⟨T', 10 * D1, by omega, rfl, hUpper22, bind₁ (inverseShearMatrix2 hSum8 c2) auxPoly2, ?_, ?_, ?_, ?_, ?_⟩
  · intro h0
    obtain ⟨ringMap, hInvPos2⟩ := Function.ne_iff.1 hNz2
    have e := shear_after_inverse_shear hSum8 c2 _ hcBound3 auxPoly2
    rw [h0, map_zero] at e
    have := coeff_padded_monomial_sum z D1 hZEq4 v ringMap
    rw [← hXDeriv, ← e, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at this
    exact hInvPos2 this.symm
  · classical
    refine (vars_bind₁ _ _).trans (Finset.biUnion_subset.2 fun i hi => (inverse_shear_vars_subset2 hSum8 c2 i).trans ?_)
    have hi' := padded_monomial_sum_vars_subset z D1 v hi
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact hi'
    · simp only [lowerIndexFinset, Finset.mem_filter, Finset.mem_univ, true_and, hSum8]; omega
  · rw [total_degree_inverse_shear hSum8 c2 _ hcBound3]; exact padded_monomial_sum_total_degree_le z D1 v
  · exact kernel_test_bounds_two_inverse_shears δ z D1 T' hδ hZEq4 hDOneUpper (by omega) hUpper22 hSum8 w c1 c2 hc1 hcBound3 v hvb
  · intro p hp hR
    have hNormAux5 : ∀ i, Core.adicAbs2 p (ξ i) ≤ 1 := fun i => adic_abs_le_one_of_valuation_le_one p _ (hp i)
    have hXiSpec3 : ∀ i, Core.adicAbs2 p ((fun i => aeval ξ (inverseShearMatrix2 hSum8 c2 i)) i) ≤ 1 :=
      fun i => adic_abs_aeval_le_one p ξ hNormAux5 _
    have hxa : ∀ i, Core.adicAbs2 p (jInvariantFromQR y q i) ≤ 1 := fun i => by
      rw [← hSystemAux i]; exact adic_abs_aeval_le_one p ξ hNormAux5 _
    have ht : Core.adicAbs2 p (q 0 - y 0) ≤ 1 := by rw [← aeval_first_coordinate_difference y q]; exact adic_abs_aeval_le_one p _ hxa _
    rw [aeval_bind₁]
    refine adic_bound_of_relation_congruence p _ hXiSpec3 _ ht T' auxPoly2 Rel IsIntertwining (upperIndices (z - 2)) hcong ?_
    have hRealization : ∀ P : Polynomial TenVarPoly, ((P.map WeightedMaximum).map (ev fun i => aeval ξ (inverseShearMatrix2 hSum8 c2 i))).eval
        (q 0 - y 0) = (P.map (ev ξ)).eval (q 0 - y 0) := by
      intro P; rw [Polynomial.map_map, hS2, ev_comp_bind_eq_ev _ ξ (shearMatrix hSum8 c2) (aeval_shear_at_inverse_shear hSum8 c2 _ hcBound3 ξ)]
    intro j hj
    show Core.adicAbs2 p (((Polynomial.map WeightedMaximum (base j)).map _).eval _) ≤ _
    rw [hRealization]
    have hpos : 0 ≤ Core.adicAbs2 p (q 0 - y 0) ^ T' := pow_nonneg (AbsoluteValue.nonneg _ _) _
    have hj' : z - 2 ≤ j.val := by simpa [upperIndices] using hj
    rcases hCases j hj' with h | h | ⟨hzAux3, a, b⟩
    · rw [h, hb2]; exact hR
    · rw [h, hbw, hMapEval]; simpa using hpos
    · rw [hbo j a b, Polynomial.map_C, Polynomial.eval_C]
      show Core.adicAbs2 p (aeval ξ (m j)) ≤ _
      rw [(hXiAux10 j hzAux3).1]; simpa using hpos

end
end CyclicIsogenyBounds.X.KernelTestConstruction

namespace CyclicIsogenyBounds.X

theorem bounded_kernel_test_construction2 : CyclicIsogenyBounds.X.BoundedKernelTestConstruction := CyclicIsogenyBounds.X.KernelTestConstruction.bounded_kernel_test_construction

end CyclicIsogenyBounds.X
