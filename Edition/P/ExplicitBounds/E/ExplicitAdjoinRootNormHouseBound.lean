/- Reading edition
Combines house estimates for powers of the root multiplication matrix and its polynomial
expressions with a determinant bound to control logarithmic coefficient houses of the
algebra norm.
-/

import P.ExplicitBounds.C.CurveNormsDerivativesAndDehomogenization
import P.ExplicitBounds.B.BivariatePolynomialHouseNorms

noncomputable section

namespace ArithBounds.Curves2

open NumberField Polynomial ArithmeticCore.D

def heightConstant3 (a N _d : ℕ) : ℕ :=
  2 * (N + 1) ^ 2 * (a * N + N + 1)

section HouseNormEstimates

variable {F : Type} [Field F] [NumberField F]

private theorem house_norm_matrix_pow_entry_le {n : Type} [Fintype n] [DecidableEq n]
    (M : Matrix n n (MvPolynomial (Fin 2) (𝓞 F))) {B : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ i j, integralBivariateHouseNorm (M i j) ≤ B) (k : ℕ) (i j : n) :
    integralBivariateHouseNorm ((M ^ k) i j) ≤ (Fintype.card n * B) ^ k := by
  induction k generalizing i j with
  | zero =>
    rw [pow_zero, pow_zero, Matrix.one_apply]
    split_ifs
    · exact integral_house_norm_one_le
    · simp [integral_house_norm_zero]
  | succ k ih =>
    rw [pow_succ, Matrix.mul_apply]
    calc integralBivariateHouseNorm (∑ l, (M ^ k) i l * M l j)
        ≤ ∑ _l : n, (Fintype.card n * B) ^ k * B :=
          (integral_house_norm_sum_le _ _).trans <| Finset.sum_le_sum fun l _ =>
            (integral_house_norm_mul_le _ _).trans <|
              mul_le_mul (ih i l) (hB l j) (integral_house_norm_nonneg _) (by positivity)
      _ = (Fintype.card n * B) ^ (k + 1) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, pow_succ]
          ring

private theorem house_norm_det_le {n : Type} [Fintype n] [DecidableEq n]
    (M : Matrix n n (MvPolynomial (Fin 2) (𝓞 F))) {B : ℝ}
    (hB : ∀ i j, integralBivariateHouseNorm (M i j) ≤ B) :
    integralBivariateHouseNorm M.det ≤ (Fintype.card n).factorial * B ^ Fintype.card n := by
  rw [Matrix.det_apply]
  calc integralBivariateHouseNorm (∑ σ : Equiv.Perm n, Equiv.Perm.sign σ • ∏ i, M (σ i) i)
      ≤ ∑ _σ : Equiv.Perm n, B ^ Fintype.card n :=
        (integral_house_norm_sum_le _ _).trans <| Finset.sum_le_sum fun σ _ =>
          (integral_house_norm_unit_smul_le _ _).trans <| (integral_house_norm_prod_le _ _).trans <| by
            rw [← Finset.card_univ, ← Finset.prod_const]
            exact Finset.prod_le_prod₀ (fun i _ => integral_house_norm_nonneg _) fun i _ => hB _ _
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, nsmul_eq_mul]

private theorem house_norm_X_pow_mod_coeff_le (G : (MvPolynomial (Fin 2) (𝓞 F))[X])
    (hG : G.Monic) {k i : ℕ} (hk : k ≤ G.natDegree) (hi : i < G.natDegree) :
    integralBivariateHouseNorm ((X ^ k %ₘ G).coeff i) ≤
      1 + ∑ l ∈ Finset.range (G.natDegree + 1), integralBivariateHouseNorm (G.coeff l) := by
  have hS : 0 ≤ ∑ l ∈ Finset.range (G.natDegree + 1), integralBivariateHouseNorm (G.coeff l) :=
    Finset.sum_nonneg fun l _ => integral_house_norm_nonneg _
  have hXPowCoeffLeOne : integralBivariateHouseNorm ((X ^ k : (MvPolynomial (Fin 2) (𝓞 F))[X]).coeff i) ≤ 1 := by
    rw [coeff_X_pow]
    split_ifs
    · exact integral_house_norm_one_le
    · simp [integral_house_norm_zero]
  rcases hk.lt_or_eq with hk | hk
  · rw [(modByMonic_eq_self_iff hG).2 (by
      rw [degree_X_pow, degree_eq_natDegree hG.ne_zero]
      exact_mod_cast hk)]
    linarith
  · have hXPowDegreeEq : (X ^ k : (MvPolynomial (Fin 2) (𝓞 F))[X]).degree = G.degree := by
      rw [degree_X_pow, degree_eq_natDegree hG.ne_zero, hk]
    have hSubDegreeLt : (X ^ k - G).degree < G.degree := hXPowDegreeEq ▸
      degree_sub_lt_left hXPowDegreeEq (monic_X_pow k).ne_zero
        (by rw [(monic_X_pow k).leadingCoeff, hG.leadingCoeff])
    rw [(div_modByMonic_unique 1 (X ^ k - G) hG ⟨by ring, hSubDegreeLt⟩).2, coeff_sub, sub_eq_add_neg]
    refine (integral_house_norm_add_le _ _).trans ?_
    rw [integral_house_norm_neg]
    have := Finset.single_le_sum (f := fun l => integralBivariateHouseNorm (G.coeff l))
      (fun l _ => integral_house_norm_nonneg _) (Finset.mem_range.2 (by omega : i < G.natDegree + 1))
    linarith

private theorem house_norm_root_mul_matrix_entry_le (G : (MvPolynomial (Fin 2) (𝓞 F))[X])
    (hG : G.Monic) (i j : Fin (AdjoinRoot.powerBasis' hG).dim) :
    integralBivariateHouseNorm
        (Algebra.leftMulMatrix (AdjoinRoot.powerBasis' hG).basis (AdjoinRoot.root G) i j) ≤
      1 + ∑ k ∈ Finset.range (G.natDegree + 1), integralBivariateHouseNorm (G.coeff k) := by
  have hj : (j : ℕ) + 1 ≤ G.natDegree := j.isLt
  rw [Algebra.leftMulMatrix_eq_repr_mul, PowerBasis.basis_eq_pow, AdjoinRoot.powerBasis'_gen,
    ← pow_succ', ← AdjoinRoot.mk_X, ← map_pow]
  have hPowerBasisRepr : (AdjoinRoot.powerBasis' hG).basis.repr (AdjoinRoot.mk G (X ^ ((j : ℕ) + 1))) i =
      (X ^ ((j : ℕ) + 1) %ₘ G).coeff i :=
    (AdjoinRoot.powerBasisAux'_repr_apply_to_fun hG _ i).trans (by rw [AdjoinRoot.modByMonicHom_mk])
  rw [hPowerBasisRepr]
  exact house_norm_X_pow_mod_coeff_le G hG hj i.isLt

end HouseNormEstimates

private theorem geometric_sum_le2 (N : ℕ) {s B : ℝ} (hs : 1 ≤ s) (hB0 : 0 ≤ B)
    (hB : B ≤ 1 + (N + 1) * s) :
    ∑ k ∈ Finset.range (N + 1), s * (N * B) ^ k ≤ ((N + 1) * (N + 2) * s) ^ (N + 1) := by
  have hN : (0 : ℝ) ≤ N := N.cast_nonneg
  have hOneLeProd : 1 ≤ (N + 1) * (N + 2) * s := by nlinarith
  have hNB : N * B ≤ (N + 1) * (N + 2) * s := by nlinarith
  calc ∑ k ∈ Finset.range (N + 1), s * (N * B) ^ k
      ≤ ∑ _k ∈ Finset.range (N + 1), s * ((N + 1) * (N + 2) * s) ^ N :=
        Finset.sum_le_sum fun k hk => mul_le_mul_of_nonneg_left
          ((pow_le_pow_left₀ (by positivity) hNB k).trans
            (pow_le_pow_right₀ hOneLeProd (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)))) (by linarith)
    _ = (N + 1) * s * ((N + 1) * (N + 2) * s) ^ N := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        push_cast
        ring
    _ ≤ ((N + 1) * (N + 2) * s) * ((N + 1) * (N + 2) * s) ^ N :=
        mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
    _ = _ := (pow_succ' _ _).symm

private theorem log_house_le_norm_height_factor {x L : ℝ} (a N d : ℕ) (hL : 0 ≤ L)
    (hx : x ≤ ((N.factorial * ((N + 1) * (N + 2) * (a * N + 1) ^ 2) ^ (N * (N + 1)) : ℕ) : ℝ) *
      Real.exp L ^ (N * (N + 1))) :
    Real.log (max 1 x) ≤ heightConstant3 a N d * (1 + L) := by
  set Q : ℕ := (N + 1) * (N + 2) * (a * N + 1) ^ 2 with hQDef
  set e : ℕ := N * (N + 1) with heDef
  have hF0 : (0 : ℝ) < N.factorial := by exact_mod_cast Nat.factorial_pos N
  have hQPos : (0 : ℝ) < Q := by rw [hQDef]; positivity
  have hK0 : (0 : ℝ) < ((N.factorial * Q ^ e : ℕ) : ℝ) := by push_cast; positivity
  have hE : 1 ≤ Real.exp L ^ e := one_le_pow₀ (Real.one_le_exp hL)
  have h1 : max 1 x ≤ ((N.factorial * Q ^ e : ℕ) : ℝ) * Real.exp L ^ e := by
    refine max_le ?_ hx
    have hK1 : (1 : ℝ) ≤ ((N.factorial * Q ^ e : ℕ) : ℝ) := by
      exact_mod_cast Nat.succ_le_of_lt (Nat.mul_pos (Nat.factorial_pos N) (by positivity))
    exact one_le_mul_of_one_le_of_one_le hK1 hE
  have h2 : Real.log (max 1 x) ≤ Real.log N.factorial + e * Real.log Q + e * L := by
    calc Real.log (max 1 x) ≤ Real.log (((N.factorial * Q ^ e : ℕ) : ℝ) * Real.exp L ^ e) :=
          Real.log_le_log (lt_max_of_lt_left one_pos) h1
      _ = Real.log N.factorial + e * Real.log Q + e * L := by
          push_cast
          rw [Real.log_mul (by positivity) (by positivity), Real.log_mul hF0.ne' (by positivity),
            Real.log_pow, Real.log_pow, Real.log_exp]
  have hLogSuccLe : ∀ n : ℕ, Real.log ((n : ℝ) + 1) ≤ n := fun n => by
    have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < n + 1 by positivity)
    linarith
  have hfac : Real.log N.factorial ≤ (N : ℝ) * N := by
    have hle : N.factorial ≤ (N + 1) ^ N :=
      (Nat.factorial_le_pow N).trans (Nat.pow_le_pow_left (Nat.le_succ N) N)
    calc Real.log N.factorial ≤ Real.log (((N + 1) ^ N : ℕ) : ℝ) :=
          Real.log_le_log hF0 (by exact_mod_cast hle)
      _ = N * Real.log ((N : ℝ) + 1) := by push_cast; rw [Real.log_pow]
      _ ≤ N * N := mul_le_mul_of_nonneg_left (hLogSuccLe N) (Nat.cast_nonneg N)
  have hLogQLe : Real.log Q ≤ 2 * (a : ℝ) * N + 2 * N + 1 := by
    have h3 := hLogSuccLe N
    have h4 := hLogSuccLe (N + 1)
    have h5 := hLogSuccLe (a * N)
    rw [hQDef]
    push_cast at h4 h5 ⊢
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_pow]
    have hLogAddTwoLe : Real.log ((N : ℝ) + 2) ≤ N + 1 := by
      rw [show (N : ℝ) + 2 = N + 1 + 1 by ring]
      exact h4
    push_cast
    linarith
  have he0 : (0 : ℝ) ≤ e := Nat.cast_nonneg e
  have hA : Real.log N.factorial + e * Real.log Q ≤
      (N : ℝ) * N + e * (2 * (a : ℝ) * N + 2 * N + 1) := by
    have := mul_le_mul_of_nonneg_left hLogQLe he0
    linarith
  have ha : (0 : ℝ) ≤ a := Nat.cast_nonneg a
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hECastEq : (e : ℝ) = N * (N + 1) := by rw [heDef]; push_cast; ring
  have hBoundCastEq : (heightConstant3 a N d : ℝ) = ((N : ℝ) * N + e * (2 * (a : ℝ) * N + 2 * N + 1)) +
      ((N + 1) * (2 * (a : ℝ) * N + 2 * N + 1) + 2 * N + 1) := by
    rw [hECastEq]
    unfold heightConstant3
    push_cast
    ring
  have hR : (0 : ℝ) ≤ (N + 1) * (2 * (a : ℝ) * N + 2 * N + 1) + 2 * N + 1 := by positivity
  have hELeSum : (e : ℝ) ≤ (N : ℝ) * N + e * (2 * (a : ℝ) * N + 2 * N + 1) := by
    have hEProdNonneg : (0 : ℝ) ≤ e * (2 * (a : ℝ) * N + 2 * N) := by positivity
    nlinarith
  rw [hBoundCastEq]
  nlinarith [mul_nonneg hR hL, mul_nonneg (sub_nonneg.2 hELeSum) hL]

theorem adjoin_root_norm_coeff_log_house_le :
    ∀ (a N d : ℕ) (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
    ∀ (G H : (MvPolynomial (Fin 2) (𝓞 F))[X]) (L : ℝ), 0 ≤ L →
      WeightedMonicFormOverRing a N G → H.natDegree ≤ N →
      (∀ i, (H.coeff i).totalDegree ≤ a * N) →
      (∀ i m, Real.log (max 1 (house (((G.coeff i).coeff m : 𝓞 F) : F))) ≤ L) →
      (∀ i m, Real.log (max 1 (house (((H.coeff i).coeff m : 𝓞 F) : F))) ≤ L) →
      ∀ m, Real.log (max 1 (house (((adjoinRootNorm G H).coeff m : 𝓞 F) : F))) ≤ heightConstant3 a
        N d * (1 + L) := by
  intro a N d F _ _ _ G H L hL hG hHN hHDegree hGEstimate hHL m
  have hGNatDegree : G.natDegree = N := hG.natDegree_eq
  set s : ℝ := ((a * N + 1) ^ 2 : ℕ) * Real.exp L with hsDef2
  have hs : 1 ≤ s := one_le_mul_of_one_le_of_one_le
    (by exact_mod_cast Nat.one_le_pow _ _ (by omega)) (Real.one_le_exp hL)
  have hGCoeffLe k : integralBivariateHouseNorm (G.coeff k) ≤ s :=
    integral_house_norm_le_of_log_bound _ (coeff_total_degree_le2 hG k) (hGEstimate k)
  have hHCoeffLe k : integralBivariateHouseNorm (H.coeff k) ≤ s := integral_house_norm_le_of_log_bound _ (hHDegree k) (hHL k)
  set B : ℝ := 1 + ∑ k ∈ Finset.range (N + 1), integralBivariateHouseNorm (G.coeff k)
  have hB0 : 0 ≤ B :=
    add_nonneg zero_le_one (Finset.sum_nonneg fun k _ => integral_house_norm_nonneg _)
  have hBLe : B ≤ 1 + (N + 1) * s := by
    have h := Finset.sum_le_sum (s := Finset.range (N + 1)) fun k _ => hGCoeffLe k
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h
    push_cast at h
    linarith
  let P := AdjoinRoot.powerBasis' hG.monic
  have hcard : Fintype.card (Fin P.dim) = N := by
    rw [Fintype.card_fin, AdjoinRoot.powerBasis'_dim, hGNatDegree]
  have hM i j : integralBivariateHouseNorm (Algebra.leftMulMatrix P.basis (AdjoinRoot.root G) i j) ≤ B := by
    simpa only [hGNatDegree] using house_norm_root_mul_matrix_entry_le G hG.monic i j
  have hP i j : integralBivariateHouseNorm (Algebra.leftMulMatrix P.basis (AdjoinRoot.mk G H) i j) ≤
      ∑ k ∈ Finset.range (N + 1), s * (N * B) ^ k := by
    rw [← AdjoinRoot.aeval_eq, ← aeval_algHom_apply, aeval_eq_sum_range' (Nat.lt_succ_of_le hHN),
      Matrix.sum_apply]
    refine (integral_house_norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
    rw [Matrix.smul_apply, smul_eq_mul]
    refine (integral_house_norm_mul_le _ _).trans
      (mul_le_mul (hHCoeffLe k) ?_ (integral_house_norm_nonneg _) (by positivity))
    simpa only [hcard] using house_norm_matrix_pow_entry_le _ hB0 hM k i j
  have hFactorialSumBound : integralBivariateHouseNorm (adjoinRootNorm G H) ≤
      N.factorial * (∑ k ∈ Finset.range (N + 1), s * (N * B) ^ k) ^ N := by
    simpa only [hcard, adjoinRootNorm, ← Algebra.norm_eq_matrix_det] using
      house_norm_det_le _ hP
  refine log_house_le_norm_height_factor a N d hL ?_
  calc house (((adjoinRootNorm G H).coeff m : 𝓞 F) : F)
      ≤ N.factorial * (∑ k ∈ Finset.range (N + 1), s * (N * B) ^ k) ^ N :=
        (house_coeff_le_integral_house_norm _ m).trans hFactorialSumBound
    _ ≤ N.factorial * (((N + 1) * (N + 2) * s) ^ (N + 1)) ^ N :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
          (geometric_sum_le2 N hs hB0 hBLe) N) (by positivity)
    _ = _ := by
        have hq : ((N : ℝ) + 1) * (N + 2) * s =
            (((N + 1) * (N + 2) * (a * N + 1) ^ 2 : ℕ) : ℝ) * Real.exp L := by
          rw [hsDef2]
          push_cast
          ring
        rw [← pow_mul', hq, mul_pow, ← mul_assoc]
        norm_cast

end ArithBounds.Curves2
