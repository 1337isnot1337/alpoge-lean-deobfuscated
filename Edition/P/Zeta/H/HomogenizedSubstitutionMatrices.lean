/- Reading edition
Studies the linear map substituting a homogeneous pair into polynomials. Proves
multiplicativity, powers, composition, degree bounds and inverse cancellation under
GL2, preservation of products of linear factors, and coefficient matrix forms for
symmetric power, multiplication and power-block matrices, with their commutation
identities. The archive theorem names beginning submatrixLinear concern this
substitution map, not submatrices.
-/

module
public import P.Zeta.G.GradedPullbackByPolynomialPair
public import P.Auxiliary.S.SymmetricPowerMatricesAndFrobeniusShifts
public import P.Auxiliary.G.GradedFamilySaturationByLinearProducts

@[expose] public section

open Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ZetaTheory.HomogenizedSubstitution
open AuxiliaryTheory AuxiliaryTheory.LocalModels ZetaTheory.WeightedSupport2

variable {K : Type} [Field K]

def homogeneousSubstitution7 (D : ℕ) (a b : K[X]) : K[X] →ₗ[K] K[X] where
  toFun p := ∑ i ∈ Finset.range (D + 1), C (p.coeff i) * a ^ i * b ^ (D - i)
  map_add' p q := by simp only [coeff_add, C_add, add_mul, Finset.sum_add_distrib]
  map_smul' c p := by
    simp only [smul_eq_C_mul, coeff_C_mul, C_mul, RingHom.id_apply, Finset.mul_sum, mul_assoc]

theorem submatrixLinear_apply (D : ℕ) (a b p : K[X]) :
    homogeneousSubstitution7 D a b p = ∑ i ∈ Finset.range (D + 1), C (p.coeff i) * a ^ i * b ^ (D - i) := rfl

theorem eq_sum_coeff_smul_pow_of_nat_degree_lt {p : K[X]} {N : ℕ} (h : p.natDegree < N) :
    p = ∑ i ∈ Finset.range N, p.coeff i • (X : K[X]) ^ i := by
  conv_lhs => rw [p.as_sum_range' N h]
  simp only [← smul_X_eq_monomial]

theorem submatrixLinear_X_pow {D k : ℕ} (a b : K[X]) (hk : k ≤ D) :
    homogeneousSubstitution7 D a b (X ^ k) = a ^ k * b ^ (D - k) := by
  rw [submatrixLinear_apply, Finset.sum_eq_single k]
  · simp
  · intro i _ hi
    simp [coeff_X_pow, hi]
  · intro hk'
    exact absurd (Finset.mem_range.2 (Nat.lt_succ_of_le hk)) hk'

theorem submatrixLinear_mul {D D' : ℕ} (a b : K[X]) {p q : K[X]} (hp : p.natDegree ≤ D)
    (hq : q.natDegree ≤ D') : homogeneousSubstitution7 (D + D') a b (p * q) = homogeneousSubstitution7 D a b p * homogeneousSubstitution7 D' a b q := by
  have hL : ∀ i ∈ Finset.range (D + 1), ∀ j ∈ Finset.range (D' + 1),
      homogeneousSubstitution7 (D + D') a b ((p.coeff i • X ^ i) * (q.coeff j • X ^ j)) =
        homogeneousSubstitution7 D a b (p.coeff i • X ^ i) * homogeneousSubstitution7 D' a b (q.coeff j • X ^ j) := by
    intro i hi j hj
    rw [Finset.mem_range] at hi hj
    rw [smul_mul_smul_comm, ← pow_add, map_smul, map_smul, map_smul, submatrixLinear_X_pow _ _ (by omega),
      submatrixLinear_X_pow _ _ (by omega), submatrixLinear_X_pow _ _ (by omega), smul_mul_smul_comm]
    congr 1
    rw [show D + D' - (i + j) = (D - i) + (D' - j) by omega, pow_add, pow_add]
    ring
  rw [eq_sum_coeff_smul_pow_of_nat_degree_lt (N := D + 1) (p := p) (by omega), eq_sum_coeff_smul_pow_of_nat_degree_lt (N := D' + 1) (p := q) (by omega),
    Finset.sum_mul_sum]
  simp only [map_sum]
  rw [Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => hL i hi j hj

theorem natDegree_submatrixLinear_le {D k : ℕ} {a b : K[X]} (ha : a.natDegree ≤ k) (hb : b.natDegree ≤ k)
    (p : K[X]) : (homogeneousSubstitution7 D a b p).natDegree ≤ k * D := by
  rw [submatrixLinear_apply]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun i hi => ?_
  rw [Finset.mem_range] at hi
  calc (C (p.coeff i) * a ^ i * b ^ (D - i)).natDegree
      ≤ (C (p.coeff i) * a ^ i).natDegree + (b ^ (D - i)).natDegree := natDegree_mul_le
    _ ≤ (a ^ i).natDegree + (b ^ (D - i)).natDegree := by
        gcongr
        exact natDegree_C_mul_le _ _
    _ ≤ i * a.natDegree + (D - i) * b.natDegree := by
        gcongr <;> exact natDegree_pow_le
    _ ≤ i * k + (D - i) * k := by gcongr
    _ = k * D := by rw [← add_mul, Nat.add_sub_cancel' (by omega), mul_comm]

theorem submatrixLinear_pow {k : ℕ} (a b : K[X]) {P : K[X]} (hP : P.natDegree ≤ k) (i : ℕ) :
    homogeneousSubstitution7 (k * i) a b (P ^ i) = homogeneousSubstitution7 k a b P ^ i := by
  induction i with
  | zero => simp [submatrixLinear_apply]
  | succ i ih =>
    rw [pow_succ, pow_succ, Nat.mul_succ, submatrixLinear_mul a b (natDegree_pow_le.trans (by rw [mul_comm]; gcongr)) hP, ih]

theorem submatrixLinear_comp {D k : ℕ} (a b : K[X]) {P Q p : K[X]} (hP : P.natDegree ≤ k) (hQ : Q.natDegree ≤ k) :
    homogeneousSubstitution7 (k * D) a b (homogeneousSubstitution7 D P Q p) = homogeneousSubstitution7 D (homogeneousSubstitution7 k a b P) (homogeneousSubstitution7 k a b Q) p := by
  rw [submatrixLinear_apply D P Q, submatrixLinear_apply D (homogeneousSubstitution7 k a b P), map_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.mem_range] at hi
  rw [mul_assoc, C_mul', map_smul, show k * D = k * i + k * (D - i) by rw [← mul_add]; congr 1; omega,
    submatrixLinear_mul a b (natDegree_pow_le.trans (by rw [mul_comm]; gcongr))
      (natDegree_pow_le.trans (by rw [mul_comm]; gcongr)), submatrixLinear_pow a b hP, submatrixLinear_pow a b hQ, mul_assoc, C_mul']


theorem natDegree_linearForm_le (g : Matrix (Fin 2) (Fin 2) K) (i : Fin 2) : (linearForm g i).natDegree ≤ 1 :=
  natDegree_linear_le

theorem submatrixLinear_one_linearForm (a b : K[X]) (g : Matrix (Fin 2) (Fin 2) K) (i : Fin 2) :
    homogeneousSubstitution7 1 a b (linearForm g i) = C (g i 0) * a + C (g i 1) * b := by
  simp [submatrixLinear_apply, Finset.sum_range_succ, linearForm]
  ring

theorem linear_form_mul (g' g : Matrix (Fin 2) (Fin 2) K) (i : Fin 2) :
    linearForm (g' * g) i = C (g' i 0) * linearForm g 0 + C (g' i 1) * linearForm g 1 := by
  simp only [linearForm, Matrix.mul_apply, Fin.sum_univ_two, C_add, C_mul]
  ring

theorem submatrixLinear_X_one {D : ℕ} {u : K[X]} (hu : u.natDegree ≤ D) : homogeneousSubstitution7 D X 1 u = u := by
  rw [submatrixLinear_apply]
  conv_rhs => rw [u.as_sum_range' (D + 1) (by omega)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [one_pow, mul_one, C_mul_X_pow_eq_monomial]

theorem submatrixLinear_inv_cancel (g : GL (Fin 2) K) {D : ℕ} {u : K[X]} (hu : u.natDegree ≤ D) :
    homogeneousSubstitution7 D (linearForm (g : Matrix (Fin 2) (Fin 2) K) 0) (linearForm (g : Matrix (Fin 2) (Fin 2) K) 1)
      (homogeneousSubstitution7 D (linearForm ((g⁻¹ : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) 0)
        (linearForm ((g⁻¹ : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) 1) u) = u := by
  have h := submatrixLinear_comp (k := 1) (D := D) (linearForm (g : Matrix (Fin 2) (Fin 2) K) 0)
    (linearForm (g : Matrix (Fin 2) (Fin 2) K) 1) (p := u)
    (natDegree_linearForm_le ((g⁻¹ : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) 0)
    (natDegree_linearForm_le ((g⁻¹ : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) 1)
  rw [one_mul] at h
  rw [h, submatrixLinear_one_linearForm, submatrixLinear_one_linearForm, ← linear_form_mul, ← linear_form_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one]
  have h0 : linearForm (1 : Matrix (Fin 2) (Fin 2) K) 0 = X := by simp [linearForm]
  have h1 : linearForm (1 : Matrix (Fin 2) (Fin 2) K) 1 = 1 := by simp [linearForm]
  rw [h0, h1, submatrixLinear_X_one hu]

theorem isLinearProduct_submatrixLinear (g : GL (Fin 2) K) {q : K[X]} {m : ℕ} (h : LinearProducts.IsLinearProduct q m) :
    LinearProducts.IsLinearProduct
      (homogeneousSubstitution7 m (linearForm (g : Matrix (Fin 2) (Fin 2) K) 0) (linearForm (g : Matrix (Fin 2) (Fin 2) K) 1) q) m := by
  induction h with
  | one =>
    have : homogeneousSubstitution7 0 (linearForm (g : Matrix (Fin 2) (Fin 2) K) 0) (linearForm (g : Matrix (Fin 2) (Fin 2) K) 1) 1 = 1 := by
      simp [submatrixLinear_apply]
    rw [this]
    exact LinearProducts.IsLinearProduct.one
  | @cons α β hαβ q m hq ih =>
    have e1 : homogeneousSubstitution7 (m + 1) (linearForm (g : Matrix (Fin 2) (Fin 2) K) 0) (linearForm (g : Matrix (Fin 2) (Fin 2) K) 1)
        ((C α * X + C β) * q) =
        homogeneousSubstitution7 1 (linearForm (g : Matrix (Fin 2) (Fin 2) K) 0) (linearForm (g : Matrix (Fin 2) (Fin 2) K) 1) (C α * X + C β) *
          homogeneousSubstitution7 m (linearForm (g : Matrix (Fin 2) (Fin 2) K) 0) (linearForm (g : Matrix (Fin 2) (Fin 2) K) 1) q := by
      rw [show m + 1 = 1 + m by omega]
      exact submatrixLinear_mul _ _ natDegree_linear_le hq.natDegree_le2
    have e2 : homogeneousSubstitution7 1 (linearForm (g : Matrix (Fin 2) (Fin 2) K) 0) (linearForm (g : Matrix (Fin 2) (Fin 2) K) 1) (C α * X + C β) =
        C (α * g 0 0 + β * g 1 0) * X + C (α * g 0 1 + β * g 1 1) := by
      simp [submatrixLinear_apply, Finset.sum_range_succ, linearForm]
      ring
    rw [e1, e2]
    refine LinearProducts.IsLinearProduct.cons ?_ ih
    intro h0
    apply hαβ
    have h3 : homogeneousSubstitution7 1 (linearForm (g : Matrix (Fin 2) (Fin 2) K) 0) (linearForm (g : Matrix (Fin 2) (Fin 2) K) 1) (C α * X + C β) = 0 := by
      rw [e2]
      simp only [Prod.mk_eq_zero] at h0
      rw [h0.1, h0.2]
      simp
    have h4 := submatrixLinear_inv_cancel g⁻¹ (D := 1) (u := C α * X + C β) natDegree_linear_le
    rw [inv_inv, h3, map_zero] at h4
    have ha := congrArg (fun p => Polynomial.coeff p 1) h4
    have hb := congrArg (fun p => Polynomial.coeff p 0) h4
    simp at ha hb
    simp [ha.symm, hb.symm]

def coeffMatrix18 {ι : Type} (f : ι → K[X]) (n : ℕ) : Matrix (Fin n) ι K := fun i j => (f j).coeff i

theorem coeffMatrix_mul {n n' : ℕ} {ι : Type} (f : Fin n → K[X]) (T : K[X] →ₗ[K] K[X])
    (hf : ∀ k : Fin n, f k = T (X ^ (k : ℕ))) (h : ι → K[X]) (hh : ∀ j, (h j).natDegree < n) :
    coeffMatrix18 f n' * coeffMatrix18 h n = coeffMatrix18 (fun j => T (h j)) n' := by
  ext r j
  simp only [coeffMatrix18, Matrix.mul_apply]
  conv_rhs => rw [eq_sum_coeff_smul_pow_of_nat_degree_lt (hh j), map_sum, finsetSum_coeff]
  rw [← Fin.sum_univ_eq_sum_range (fun k => (T ((h j).coeff k • X ^ k)).coeff r) n]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_smul, coeff_smul, smul_eq_mul, hf, mul_comm]

theorem symPowMatrix_eq_coeffMatrix (g : Matrix (Fin 2) (Fin 2) K) (e : ℕ) :
    symPowMatrix g e = coeffMatrix18 (fun j : Fin e => homogeneousSubstitution7 (e - 1) (linearForm g 0) (linearForm g 1) (X ^ (j : ℕ))) e := by
  ext i j
  simp only [symPowMatrix, coeffMatrix18]
  rw [submatrixLinear_X_pow _ _ (by have := j.isLt; omega)]

theorem multMatrix_eq_coeffMatrix (q : K[X]) (e e' : ℕ) :
    multMatrix q e e' = coeffMatrix18 (fun j : Fin e => LinearMap.mulLeft K q (X ^ (j : ℕ))) e' := rfl

theorem powerBlock_eq_coeffMatrix (F G : K[X]) (δ n : ℕ) :
    powerCoeffMatrix F G δ n = coeffMatrix18 (fun i : Fin n => homogeneousSubstitution7 (n - 1) G F (X ^ (i : ℕ))) (δ * (n - 1) + 1) := by
  ext k i
  simp only [powerCoeffMatrix, coeffMatrix18]
  rw [submatrixLinear_X_pow _ _ (by have := i.isLt; omega)]

theorem sym_pow_matrix_mul_mult_matrix (g : Matrix (Fin 2) (Fin 2) K) {u : K[X]} {m e : ℕ}
    (hu : u.natDegree + m ≤ e) :
    symPowMatrix g e * multMatrix u m e = multMatrix (homogeneousSubstitution7 (e - m) (linearForm g 0) (linearForm g 1) u) m e * symPowMatrix g m := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · ext _ j
    exact j.elim0
  rw [symPowMatrix_eq_coeffMatrix, symPowMatrix_eq_coeffMatrix, multMatrix_eq_coeffMatrix, multMatrix_eq_coeffMatrix,
    coeffMatrix_mul _ (homogeneousSubstitution7 (e - 1) (linearForm g 0) (linearForm g 1)) (fun _ => rfl),
    coeffMatrix_mul _ (LinearMap.mulLeft K _) (fun _ => rfl)]
  · congr 1
    funext j
    have hj := j.isLt
    rw [LinearMap.mulLeft_apply, LinearMap.mulLeft_apply, show e - 1 = (e - m) + (m - 1) by omega,
      submatrixLinear_mul _ _ (by omega) (by rw [natDegree_X_pow]; omega)]
  · intro j
    have hj := j.isLt
    have := natDegree_submatrixLinear_le (D := m - 1) (natDegree_linearForm_le g 0) (natDegree_linearForm_le g 1) (X ^ (j : ℕ))
    omega
  · intro j
    have hj := j.isLt
    rw [LinearMap.mulLeft_apply]
    have := natDegree_mul_le (p := u) (q := (X : K[X]) ^ (j : ℕ))
    rw [natDegree_X_pow] at this
    omega

theorem symPowMatrix_mul_powerBlock (g : Matrix (Fin 2) (Fin 2) K) {F G : K[X]} {δ : ℕ}
    (hF : F.natDegree ≤ δ) (hG : G.natDegree ≤ δ) (n : ℕ) :
    symPowMatrix g (δ * (n - 1) + 1) * powerCoeffMatrix F G δ n =
      powerCoeffMatrix (homogeneousSubstitution7 δ (linearForm g 0) (linearForm g 1) F) (homogeneousSubstitution7 δ (linearForm g 0) (linearForm g 1) G) δ n := by
  rw [symPowMatrix_eq_coeffMatrix, powerBlock_eq_coeffMatrix, powerBlock_eq_coeffMatrix, coeffMatrix_mul _ _ (fun _ => rfl)]
  · congr 1
    funext i
    rw [Nat.add_sub_cancel, submatrixLinear_comp _ _ hG hF]
  · intro i
    have := natDegree_submatrixLinear_le (D := n - 1) hG hF (X ^ (i : ℕ))
    omega

theorem powerBlock_mul_symPowMatrix (γ : Matrix (Fin 2) (Fin 2) K) (F G : K[X]) (δ n : ℕ) :
    powerCoeffMatrix F G δ n * symPowMatrix γ n =
      powerCoeffMatrix (C (γ 1 0) * G + C (γ 1 1) * F) (C (γ 0 0) * G + C (γ 0 1) * F) δ n := by
  rw [powerBlock_eq_coeffMatrix, powerBlock_eq_coeffMatrix, symPowMatrix_eq_coeffMatrix, coeffMatrix_mul _ _ (fun _ => rfl)]
  · congr 1
    funext j
    have h := submatrixLinear_comp (k := 1) (D := n - 1) G F (p := X ^ (j : ℕ)) (natDegree_linearForm_le γ 0)
      (natDegree_linearForm_le γ 1)
    rw [one_mul] at h
    rw [h, submatrixLinear_one_linearForm, submatrixLinear_one_linearForm]
  · intro j
    have hj := j.isLt
    have := natDegree_submatrixLinear_le (D := n - 1) (natDegree_linearForm_le γ 0) (natDegree_linearForm_le γ 1) (X ^ (j : ℕ))
    omega

theorem symPowMatrix_mul_mult_powerBlock (α β : GL (Fin 2) K) {F G : K[X]} {δ : ℕ} (hF : F.natDegree ≤ δ)
    (hG : G.natDegree ≤ δ) {n e : ℕ} {u : K[X]} (hu : u.natDegree + (δ * (n - 1) + 1) ≤ e) :
    symPowMatrix (β : Matrix (Fin 2) (Fin 2) K) e * (multMatrix u (δ * (n - 1) + 1) e * powerCoeffMatrix F G δ n) =
      multMatrix (homogeneousSubstitution7 (e - (δ * (n - 1) + 1)) (linearForm (β : Matrix (Fin 2) (Fin 2) K) 0)
          (linearForm (β : Matrix (Fin 2) (Fin 2) K) 1) u) (δ * (n - 1) + 1) e *
        (powerCoeffMatrix
            (C ((α⁻¹ : GL (Fin 2) K) 1 0) * homogeneousSubstitution7 δ (linearForm (β : Matrix (Fin 2) (Fin 2) K) 0)
                (linearForm (β : Matrix (Fin 2) (Fin 2) K) 1) G +
              C ((α⁻¹ : GL (Fin 2) K) 1 1) * homogeneousSubstitution7 δ (linearForm (β : Matrix (Fin 2) (Fin 2) K) 0)
                (linearForm (β : Matrix (Fin 2) (Fin 2) K) 1) F)
            (C ((α⁻¹ : GL (Fin 2) K) 0 0) * homogeneousSubstitution7 δ (linearForm (β : Matrix (Fin 2) (Fin 2) K) 0)
                (linearForm (β : Matrix (Fin 2) (Fin 2) K) 1) G +
              C ((α⁻¹ : GL (Fin 2) K) 0 1) * homogeneousSubstitution7 δ (linearForm (β : Matrix (Fin 2) (Fin 2) K) 0)
                (linearForm (β : Matrix (Fin 2) (Fin 2) K) 1) F) δ n *
          symPowMatrix (α : Matrix (Fin 2) (Fin 2) K) n) := by
  rw [← Matrix.mul_assoc, sym_pow_matrix_mul_mult_matrix _ hu, Matrix.mul_assoc, symPowMatrix_mul_powerBlock _ hF hG,
    ← powerBlock_mul_symPowMatrix, Matrix.mul_assoc, ← symPowMatrix_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one,
    symPowMatrix_one, Matrix.mul_one]

end ZetaTheory.HomogenizedSubstitution
