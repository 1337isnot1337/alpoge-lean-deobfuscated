/- Reading edition
Uses degree estimates and the adjugate of the parameter derivative matrix to prove
uniqueness of decomposition coefficients and bound their numerators and filtration levels.
-/

import Mathlib
import P.AdditionalResults.D.DerivationAndTransportStatements
import P.AdditionalResults.P.PolynomialDerivationsAndFormalTransport
import P.AdditionalResults.I.IteratedPolynomialDerivationEstimates
import P.AdditionalResults.G.GenericCoordinateDescent
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace CyclicIsogenyBounds.M

namespace DecompositionBounds

open MvPolynomial CyclicIsogenyBounds CyclicIsogenyBounds.E

section filtrationScore

variable {σ τ R : Type*} [CommRing R]

theorem deg_map_le_of_scaled_inverse {S : Type*} [CommRing S] (f : R →+* S) (p : MvPolynomial σ R) :
    (map f p).totalDegree ≤ p.totalDegree := by
  classical
  unfold totalDegree
  exact Finset.sup_mono (support_map_subset f p)

theorem total_degree_bind_linear_le2 (g : σ → MvPolynomial τ R) (hg : ∀ i, (g i).totalDegree ≤ 1)
    (p : MvPolynomial σ R) : (bind₁ g p).totalDegree ≤ p.totalDegree := by
  classical
  conv_lhs => rw [p.as_sum]
  rw [map_sum]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun s hs => ?_)
  rw [bind₁_monomial]
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add]
  refine (totalDegree_finsetProd _ _).trans ?_
  refine le_trans (Finset.sum_le_sum fun i _ => (totalDegree_pow (g i) (s i)).trans
    (Nat.mul_le_mul_left _ (hg i))) ?_
  simp only [mul_one]
  exact le_totalDegree hs

theorem indexWeight_add_of_minor_mul {a b : MvPolynomial σ R} {p q : ℕ} (ha : a.totalDegree ≤ p) (hb : b.totalDegree ≤ q) :
    (a + b).totalDegree ≤ max p q :=
  (totalDegree_add a b).trans (max_le_max ha hb)

theorem sub_error_mem_two_mul {a b : MvPolynomial σ R} {p q : ℕ} (ha : a.totalDegree ≤ p) (hb : b.totalDegree ≤ q) :
    (a - b).totalDegree ≤ max p q :=
  (totalDegree_sub a b).trans (max_le_max ha hb)

theorem mul_error_mem_two_mul {a b : MvPolynomial σ R} {p q : ℕ} (ha : a.totalDegree ≤ p) (hb : b.totalDegree ≤ q) :
    (a * b).totalDegree ≤ p + q :=
  (totalDegree_mul a b).trans (Nat.add_le_add ha hb)

theorem neg_error_mem_two_mul {a : MvPolynomial σ R} {p : ℕ} (ha : a.totalDegree ≤ p) : (-a).totalDegree ≤ p := by
  rw [totalDegree_neg]; exact ha

theorem derivation_pow {a : MvPolynomial σ R} {p : ℕ} (n : ℕ) (ha : a.totalDegree ≤ p) :
    (a ^ n).totalDegree ≤ n * p :=
  (totalDegree_pow a n).trans (Nat.mul_le_mul_left n ha)

theorem partialX (i : σ) : (X i : MvPolynomial σ R).totalDegree ≤ 1 := by
  classical
  refine (totalDegree_monomial_le _ _).trans ?_
  simp

theorem total_degree_of_nat_le_zero (n : ℕ) [n.AtLeastTwo] : (OfNat.ofNat n : MvPolynomial σ R).totalDegree ≤ 0 := by
  rw [← map_ofNat C n, totalDegree_C]

theorem total_degree_one_le_zero2 : (1 : MvPolynomial σ R).totalDegree ≤ 0 := by
  rw [totalDegree_one]

theorem total_degree_zero_le_zero : (0 : MvPolynomial σ R).totalDegree ≤ 0 := by
  rw [totalDegree_zero]

end filtrationScore

theorem total_degree_e_X_le_two (i : Fin 5) : (e ℤ (X i)).totalDegree ≤ 2 := by
  rw [FormalTransport.e_X]
  fin_cases i <;> simp only [Fin.reduceFinMk, Fin.zero_eta, Fin.mk_one, Matrix.cons_val,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  · exact total_degree_zero_le_zero.trans (by norm_num)
  · exact total_degree_zero_le_zero.trans (by norm_num)
  · exact (sub_error_mem_two_mul (derivation_pow 2 (partialX _)) (partialX _)).trans (by norm_num)
  · exact (mul_error_mem_two_mul (total_degree_of_nat_le_zero _) (sub_error_mem_two_mul (mul_error_mem_two_mul (partialX _) (partialX _)) (partialX _))).trans (by norm_num)
  · exact (mul_error_mem_two_mul (total_degree_of_nat_le_zero _) (sub_error_mem_two_mul (mul_error_mem_two_mul (partialX _) (partialX _)) (derivation_pow 2 (partialX _)))).trans (by norm_num)

theorem total_degree_h_X_le_two (i : Fin 5) : (h ℤ (X i)).totalDegree ≤ 2 := by
  rw [FormalTransport.h_X]
  fin_cases i <;> simp only [Fin.reduceFinMk, Fin.zero_eta, Fin.mk_one, Matrix.cons_val,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  · exact total_degree_zero_le_zero.trans (by norm_num)
  · exact total_degree_zero_le_zero.trans (by norm_num)
  · exact (mul_error_mem_two_mul (total_degree_of_nat_le_zero _) (partialX _)).trans (by norm_num)
  · exact (mul_error_mem_two_mul (total_degree_of_nat_le_zero _) (partialX _)).trans (by norm_num)
  · exact (mul_error_mem_two_mul (total_degree_of_nat_le_zero _) (partialX _)).trans (by norm_num)

theorem total_degree_partial_p_X_le_two (i : Fin 5) : (thetaPowerProducts ℤ (X i)).totalDegree ≤ 2 := by
  rw [FormalTransport.partial_p_X]
  fin_cases i <;> simp only [Fin.reduceFinMk, Fin.zero_eta, Fin.mk_one, Matrix.cons_val,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  · exact total_degree_zero_le_zero.trans (by norm_num)
  · exact total_degree_zero_le_zero.trans (by norm_num)
  · exact total_degree_one_le_zero2.trans (by norm_num)
  · exact total_degree_zero_le_zero.trans (by norm_num)
  · exact total_degree_zero_le_zero.trans (by norm_num)

theorem parameter_matrix_degree_le_two (m i : Fin 3) : (parameterDerivativeMatrix ℤ m i).totalDegree ≤ 2 := by
  simp only [parameterDerivativeMatrix, Matrix.of_apply]
  fin_cases m
  · exact total_degree_e_X_le_two _
  · exact total_degree_h_X_le_two _
  · exact total_degree_partial_p_X_le_two _

theorem adjugate_entry_degree_le_twice {σ R : Type*} [CommRing R] (M : Matrix (Fin 3) (Fin 3) (MvPolynomial σ R)) (c : ℕ)
    (h : ∀ i j, (M i j).totalDegree ≤ c) (m i : Fin 3) : (M.adjugate m i).totalDegree ≤ c + c := by
  rw [Matrix.adjugate_fin_three]
  fin_cases m <;> fin_cases i <;> simp only [Fin.reduceFinMk, Fin.zero_eta, Fin.mk_one,
    Matrix.of_apply, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one]
  · exact (sub_error_mem_two_mul (mul_error_mem_two_mul (h _ _) (h _ _)) (mul_error_mem_two_mul (h _ _) (h _ _))).trans (max_self _).le
  · exact (indexWeight_add_of_minor_mul (neg_error_mem_two_mul (mul_error_mem_two_mul (h _ _) (h _ _))) (mul_error_mem_two_mul (h _ _) (h _ _))).trans (max_self _).le
  · exact (sub_error_mem_two_mul (mul_error_mem_two_mul (h _ _) (h _ _)) (mul_error_mem_two_mul (h _ _) (h _ _))).trans (max_self _).le
  · exact (indexWeight_add_of_minor_mul (neg_error_mem_two_mul (mul_error_mem_two_mul (h _ _) (h _ _))) (mul_error_mem_two_mul (h _ _) (h _ _))).trans (max_self _).le
  · exact (sub_error_mem_two_mul (mul_error_mem_two_mul (h _ _) (h _ _)) (mul_error_mem_two_mul (h _ _) (h _ _))).trans (max_self _).le
  · exact (indexWeight_add_of_minor_mul (neg_error_mem_two_mul (mul_error_mem_two_mul (h _ _) (h _ _))) (mul_error_mem_two_mul (h _ _) (h _ _))).trans (max_self _).le
  · exact (sub_error_mem_two_mul (mul_error_mem_two_mul (h _ _) (h _ _)) (mul_error_mem_two_mul (h _ _) (h _ _))).trans (max_self _).le
  · exact (indexWeight_add_of_minor_mul (neg_error_mem_two_mul (mul_error_mem_two_mul (h _ _) (h _ _))) (mul_error_mem_two_mul (h _ _) (h _ _))).trans (max_self _).le
  · exact (sub_error_mem_two_mul (mul_error_mem_two_mul (h _ _) (h _ _)) (mul_error_mem_two_mul (h _ _) (h _ _))).trans (max_self _).le

theorem finrank_adjoin_le (m i : Fin 3) : ((parameterDerivativeMatrix ℤ).adjugate m i).totalDegree ≤ 4 :=
  adjugate_entry_degree_le_twice (parameterDerivativeMatrix ℤ) 2 parameter_matrix_degree_le_two m i

theorem total_degree_D_X_le_three (i : Fin 5) : (D ℤ (X i : FiveVarPoly ℤ)).totalDegree ≤ 3 :=
  (CyclicIsogenyBounds.G.PolynomialDerivationEstimates.total_degree_derivation_le_add_two (X i)).trans (by have := partialX (R := ℤ) i; omega)

theorem discriminant_degree_le_three : (HasSecondDerivAtZero ℤ).totalDegree ≤ 3 :=
  (sub_error_mem_two_mul (derivation_pow 3 (partialX (R := ℤ) (3 : Fin 5))) (derivation_pow 2 (partialX (R := ℤ) (4 : Fin 5)))).trans (by norm_num)

theorem chain_of_normal {ValuedField : Type*} [Field ValuedField] [CharZero ValuedField] (d : Derivation ℚ ValuedField ValuedField) {n : ℕ}
    (η : Fin n → ValuedField) (P : MvPolynomial (Fin n) ℤ) :
    d (aeval η P) = ∑ j, aeval η (pderiv j P) * d (η j) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [Derivation.map_intCast]
  | add p q hp hq => simp [hp, hq, Finset.sum_add_distrib, add_mul]
  | mul_X p i hp =>
    simp only [map_mul, aeval_X, Derivation.leibniz, smul_eq_mul, hp, pderiv_X, map_add,
      add_mul, Finset.sum_add_distrib, Finset.mul_sum]
    simp [Pi.single_apply, mul_comm, mul_left_comm]

end DecompositionBounds

end CyclicIsogenyBounds.M

namespace CyclicIsogenyBounds.M

namespace DecompositionBounds

open MvPolynomial CyclicIsogenyBounds CyclicIsogenyBounds.E

theorem decomposition_iff_vec_mul {K : Type*} [Field K] [CharZero K] (d : Derivation ℚ K K) (y : Fin 5 → K) (n : Fin 3 → K) :
    IsUltrametricNorm d y n ↔ Matrix.vecMul n ((parameterDerivativeMatrix ℤ).map (aeval y)) =
      fun i => d (y (parameterIndex3 i)) - d (y 0) * aeval y (D ℤ (X (parameterIndex3 i))) := by
  simp only [IsUltrametricNorm, funext_iff, Matrix.vecMul, dotProduct, Matrix.map_apply, parameterDerivativeMatrix, Matrix.of_apply]
  constructor
  · intro h i
    rw [h i]
    ring
  · intro h i
    linear_combination -(h i)

theorem det_map_eq (K : Type*) [Field K] (y : Fin 5 → K) :
    ((parameterDerivativeMatrix ℤ).map (aeval y)).det = 24 * aeval y (HasSecondDerivAtZero ℤ) := by
  have h := RingHom.map_det (aeval y).toRingHom (parameterDerivativeMatrix ℤ)
  rw [parameter_matrix_det_eq ℤ] at h
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_mul, map_ofNat] at h
  rw [h]
  rfl

end DecompositionBounds

open MvPolynomial CyclicIsogenyBounds CyclicIsogenyBounds.E

theorem exists_unique_decomposition : UniqueDerivativeDecomposition := by
  intro K _ _ d y hy
  classical
  set A := (parameterDerivativeMatrix ℤ).map (aeval y) with hA
  have hDetAux4 : IsUnit A.det := by
    rw [hA, DecompositionBounds.det_map_eq]
    exact (mul_ne_zero (by norm_num) hy).isUnit
  set r : Fin 3 → K := fun i => d (y (parameterIndex3 i)) - d (y 0) * aeval y (D ℤ (X (parameterIndex3 i))) with hr
  refine ⟨Matrix.vecMul r A⁻¹, ?_, ?_⟩
  · show IsUltrametricNorm d y (Matrix.vecMul r A⁻¹)
    rw [DecompositionBounds.decomposition_iff_vec_mul, ← hA, ← hr, Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul _ hDetAux4,
      Matrix.vecMul_one]
  · intro n hn
    change IsUltrametricNorm d y n at hn
    rw [DecompositionBounds.decomposition_iff_vec_mul, ← hA, ← hr] at hn
    rw [← hn, Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv _ hDetAux4, Matrix.vecMul_one]

namespace DecompositionBounds

theorem normalize_with_positions {ValuedField : Type*} [Field ValuedField] [CharZero ValuedField] (d : Derivation ℚ ValuedField ValuedField) (η : Fin 10 → ValuedField)
    (Δ : ValuedField) (hΔ : Δ ≠ 0) (G : Fin 10 → MvPolynomial (Fin 10) ℚ) (c : ℕ)
    (hG : ∀ j, (G j).totalDegree ≤ c) (hDLeG : ∀ j, Δ * d (η j) = aeval η (G j))
    (L : Fin 5 → MvPolynomial (Fin 10) ℤ) (hL : ∀ i, (L i).totalDegree ≤ 1)
    (hBoundD : aeval (fun i => aeval η (L i)) (HasSecondDerivAtZero ℤ) ≠ 0) (n : Fin 3 → ValuedField)
    (hn : IsUltrametricNorm d (fun i => aeval η (L i)) n) (k : Fin 3) :
    ∃ N : MvPolynomial (Fin 10) ℚ, N.totalDegree ≤ c + 8 ∧
      n k = aeval η N / (Δ * aeval (fun i => aeval η (L i)) (HasSecondDerivAtZero ℤ)) := by
  classical
  set y : Fin 5 → ValuedField := fun i => aeval η (L i) with hy
  let HP : MvPolynomial (Fin 10) ℤ → MvPolynomial (Fin 10) ℚ :=
    fun P => ∑ j, map (algebraMap ℤ ℚ) (pderiv j P) * G j
  have hProductAux5 : ∀ P, aeval η (HP P) = Δ * d (aeval η P) := by
    intro P
    simp only [HP, map_sum, map_mul, aeval_map_algebraMap, chain_of_normal, Finset.mul_sum, ← hDLeG]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  have hDegLe10 : ∀ P, (HP P).totalDegree ≤ P.totalDegree + c := by
    intro P
    refine totalDegree_finsetSum_le fun j _ => (mul_error_mem_two_mul ((deg_map_le_of_scaled_inverse _ _).trans ?_) (hG j))
    exact (CyclicIsogenyBounds.E.DegreeBounds5.total_degree_pderiv_le j P).trans (Nat.sub_le _ _)
  have hRealization : ∀ Q : FiveVarPoly ℤ, aeval y Q = aeval η (map (algebraMap ℤ ℚ) (bind₁ L Q)) := by
    intro Q
    rw [aeval_map_algebraMap, aeval_bind₁]
  set A := (parameterDerivativeMatrix ℤ).map (aeval y) with hA
  have thetaLevel := (decomposition_iff_vec_mul d y n).1 hn
  rw [← hA] at thetaLevel
  have key : Matrix.vecMul (Matrix.vecMul n A) A.adjugate = A.det • n := by
    rw [Matrix.vecMul_vecMul, Matrix.mul_adjugate, Matrix.vecMul_smul, Matrix.vecMul_one]
  rw [thetaLevel, hA, det_map_eq] at key
  have hadj : ((parameterDerivativeMatrix ℤ).map (aeval y)).adjugate = (parameterDerivativeMatrix ℤ).adjugate.map (aeval y) := by
    have := RingHom.map_adjugate (aeval y).toRingHom (parameterDerivativeMatrix ℤ)
    exact this.symm
  rw [hadj] at key
  have hk := congrFun key k
  simp only [Matrix.vecMul, dotProduct, Matrix.map_apply, Pi.smul_apply, smul_eq_mul] at hk
  refine ⟨C (1 / 24 : ℚ) * ∑ i : Fin 3, (HP (L (parameterIndex3 i)) - HP (L 0) *
      map (algebraMap ℤ ℚ) (bind₁ L (D ℤ (X (parameterIndex3 i))))) * map (algebraMap ℤ ℚ) (bind₁ L ((parameterDerivativeMatrix ℤ).adjugate i k)), ?_, ?_⟩
  · refine (mul_error_mem_two_mul (totalDegree_C _).le (?_ : _ ≤ c + 8)).trans (by omega)
    refine totalDegree_finsetSum_le fun i _ => ?_
    refine (mul_error_mem_two_mul (sub_error_mem_two_mul (hDegLe10 _) (mul_error_mem_two_mul (hDegLe10 _) ((deg_map_le_of_scaled_inverse _ _).trans
      ((total_degree_bind_linear_le2 L hL _).trans (total_degree_D_X_le_three _))))) ((deg_map_le_of_scaled_inverse _ _).trans
      ((total_degree_bind_linear_le2 L hL _).trans (finrank_adjoin_le _ _)))).trans ?_
    have h1 := hL (parameterIndex3 i)
    have h0 := hL 0
    omega
  · rw [eq_div_iff (mul_ne_zero hΔ hBoundD)]
    simp only [map_mul, map_sum, map_sub, aeval_C, hProductAux5, ← hRealization]
    have hsum : ∑ x : Fin 3, (Δ * d (aeval η (L (parameterIndex3 x))) - Δ * d (aeval η (L 0)) *
        aeval y (D ℤ (X (parameterIndex3 x)))) * aeval y ((parameterDerivativeMatrix ℤ).adjugate x k) =
        Δ * (24 * aeval y (HasSecondDerivAtZero ℤ) * n k) := by
      rw [← hk, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    rw [hsum]
    simp only [map_div₀, map_one, map_ofNat]
    field_simp

end DecompositionBounds

theorem coeff_filtration_of_denominator_bound (h6 : CyclicIsogenyBounds.E.DerivationDenominatorBound) : DecompositionCoeffsInFirstFiltration := by
  intro F _ _ x z δ ξ lam mu m ValuedField _ _ η d i hδ hS hG hu hi hD
  have hSpec9 := hS.2.2.2.1
  have hLP := hS.2.1
  have hu' := hu
  simp only [upperUnit] at hu'
  have hq := right_ne_zero_of_mul hu'
  have hy := right_ne_zero_of_mul (left_ne_zero_of_mul hu')
  have hΔ := left_ne_zero_of_mul (left_ne_zero_of_mul hu')
  have hE := h6 F ValuedField z δ ξ m η d i (by omega) hSpec9 hG hΔ hi hD
  choose G hG2 hGDivE using hE
  have hLinearDeg : ∀ L : Fin 5 → MvPolynomial (Fin 10) ℤ, (∀ i, (L i).totalDegree ≤ 1) →
      (map (algebraMap ℤ ℚ) (bind₁ L (HasSecondDerivAtZero ℤ))).totalDegree ≤ 3 := fun L hL =>
    (DecompositionBounds.deg_map_le_of_scaled_inverse _ _).trans ((DecompositionBounds.total_degree_bind_linear_le2 L hL _).trans DecompositionBounds.discriminant_degree_le_three)
  have hFactorEq5 : ∀ i : Fin 5, (lam (Fin.castAdd 5 i)).totalDegree ≤ 1 :=
    fun i => ((hLP.1 _).1).totalDegree_le
  have hLamDeg : ∀ i : Fin 5, (lam (Fin.natAdd 5 i)).totalDegree ≤ 1 :=
    fun i => ((hLP.1 _).1).totalDegree_le
  refine ⟨fun n hn k => ?_, fun n hn k => ?_⟩
  · obtain ⟨N, hN, hNLeK⟩ := DecompositionBounds.normalize_with_positions d η _ hΔ G (10 * δ) hG2 hGDivE _ hFactorEq5 hy n hn k
    refine ⟨N * map (algebraMap ℤ ℚ) (bind₁ (fun i => lam (Fin.natAdd 5 i)) (HasSecondDerivAtZero ℤ)), ?_, ?_⟩
    · exact (DecompositionBounds.mul_error_mem_two_mul hN (hLinearDeg _ hLamDeg)).trans (by omega)
    · have e1 : selectedMultiplicity lam η = fun i => aeval η (lam (Fin.castAdd 5 i)) := rfl
      have e2 : secondBlockPoint lam η = fun i => aeval η (lam (Fin.natAdd 5 i)) := rfl
      rw [hNLeK, pow_one, upperUnit, map_mul, aeval_map_algebraMap, aeval_bind₁]
      rw [e1] at hy
      rw [e2] at hq
      rw [e1, e2]
      field_simp
  · obtain ⟨N, hN, hNLeK⟩ := DecompositionBounds.normalize_with_positions d η _ hΔ G (10 * δ) hG2 hGDivE _ hLamDeg hq n hn k
    refine ⟨N * map (algebraMap ℤ ℚ) (bind₁ (fun i => lam (Fin.castAdd 5 i)) (HasSecondDerivAtZero ℤ)), ?_, ?_⟩
    · exact (DecompositionBounds.mul_error_mem_two_mul hN (hLinearDeg _ hFactorEq5)).trans (by omega)
    · have e1 : selectedMultiplicity lam η = fun i => aeval η (lam (Fin.castAdd 5 i)) := rfl
      have e2 : secondBlockPoint lam η = fun i => aeval η (lam (Fin.natAdd 5 i)) := rfl
      rw [hNLeK, pow_one, upperUnit, map_mul, aeval_map_algebraMap, aeval_bind₁]
      rw [e1] at hy
      rw [e2] at hq
      rw [e1, e2]
      field_simp

end CyclicIsogenyBounds.M
