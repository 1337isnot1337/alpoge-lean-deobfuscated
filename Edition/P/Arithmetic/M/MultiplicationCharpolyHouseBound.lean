/- Reading edition
Bounds the logarithmic houses of multiplication characteristic polynomial coefficients
using power basis matrix entries, monic remainders and bivariate house norm estimates.
-/

import P.Arithmetic.M.MultiplicationCharacteristicPolynomial
import P.Arithmetic.B.BivariatePolynomialHouseNorm

noncomputable section
namespace ArithmeticCore.PlaneModel2
open NumberField Polynomial IntermediateField Module WithZero D

variable {K : Type} [Field K] [NumberField K]

private theorem house_one : house (1 : K) = 1 := by
  simpa using house_intCast (K := K) 1

private theorem bivariate_house_norm_zero : bivariateHouseNorm (0 : (𝓞 K)[X][X]) = 0 := by
  simp [bivariateHouseNorm]

private theorem house_sum_neg (P : (𝓞 K)[X][X]) : bivariateHouseNorm (-P) = bivariateHouseNorm P := by
  simp [bivariateHouseNorm, house]

private theorem bivariate_house_norm_one_le : bivariateHouseNorm (1 : (𝓞 K)[X][X]) ≤ 1 := by
  simpa using bivariate_house_norm_pow_le (1 : (𝓞 K)[X][X]) 0

private theorem bivariate_house_norm_X_pow_le (k : ℕ) : bivariateHouseNorm ((X : (𝓞 K)[X][X]) ^ k) ≤ 1 := by
  have hX : bivariateHouseNorm (X : (𝓞 K)[X][X]) ≤ 1 := by
    simp only [bivariateHouseNorm, support_X, Finset.sum_singleton, coeff_X_one]
    rw [← C_1, support_C one_ne_zero, Finset.sum_singleton, coeff_C_zero]
    simp [house_one]
  refine (bivariate_house_norm_pow_le X k).trans ?_
  rw [max_eq_left hX, one_pow]

private theorem house_norm_C_coeff_le (P : (𝓞 K)[X][X]) (i : ℕ) : bivariateHouseNorm (C (P.coeff i)) ≤ bivariateHouseNorm P := by
  rw [bivariate_house_norm_C]
  by_cases hi : i ∈ P.support
  · exact Finset.single_le_sum (f := fun i => ∑ j ∈ (P.coeff i).support, house (((P.coeff i).coeff j : 𝓞 K) : K))
      (fun i _ => Finset.sum_nonneg fun j _ => house_nonneg _) hi
  · rw [notMem_support_iff.mp hi]
    simpa using bivariate_house_norm_nonneg P

private theorem house_sum_sub_le (P Q : (𝓞 K)[X][X]) : bivariateHouseNorm (P - Q) ≤ bivariateHouseNorm P + bivariateHouseNorm Q := by
  rw [sub_eq_add_neg, ← house_sum_neg Q]
  exact bivariate_house_norm_add_le P (-Q)

private theorem bivariate_house_norm_prod_le {ι : Type*} (s : Finset ι) (F : ι → (𝓞 K)[X][X]) :
    bivariateHouseNorm (∏ i ∈ s, F i) ≤ ∏ i ∈ s, bivariateHouseNorm (F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using bivariate_house_norm_one_le
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact (bivariate_house_norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left ih (bivariate_house_norm_nonneg _))

private theorem house_norm_modByMonic_le {g : (𝓞 K)[X][X]} (hg : g.Monic) (P : (𝓞 K)[X][X]) :
    bivariateHouseNorm (P %ₘ g) ≤ bivariateHouseNorm P * (1 + bivariateHouseNorm g) ^ P.natDegree := by
  have h1 : 1 ≤ 1 + bivariateHouseNorm g := le_add_of_nonneg_right (bivariate_house_norm_nonneg g)
  induction h : P.natDegree using Nat.strong_induction_on generalizing P with
  | _ n ih =>
    by_cases hlt : P.degree < g.degree
    · rw [(modByMonic_eq_self_iff hg).mpr hlt]
      exact le_mul_of_one_le_right (bivariate_house_norm_nonneg P) (one_le_pow₀ h1)
    have hDegGLeDegP : g.natDegree ≤ P.natDegree := natDegree_le_natDegree (not_lt.mp hlt)
    have hP0 : P ≠ 0 := by
      rintro rfl
      exact hlt (by rw [degree_zero]; exact bot_lt_iff_ne_bot.mpr (by simpa using hg.ne_zero))
    set T := C P.leadingCoeff * X ^ (P.natDegree - g.natDegree) * g with hT
    set Q := P - T with hQ
    have hModByMonicEq : P %ₘ g = Q %ₘ g := by
      rw [hQ, sub_modByMonic, (modByMonic_eq_zero_iff_dvd hg).mpr (dvd_mul_left g _), sub_zero]
    have hQSizeBound : bivariateHouseNorm Q ≤ bivariateHouseNorm P * (1 + bivariateHouseNorm g) := by
      have hTSizeBound : bivariateHouseNorm T ≤ bivariateHouseNorm P * bivariateHouseNorm g := by
        refine (bivariate_house_norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right ?_ (bivariate_house_norm_nonneg g))
        refine (bivariate_house_norm_mul_le _ _).trans ?_
        calc bivariateHouseNorm (C P.leadingCoeff) * bivariateHouseNorm (X ^ (P.natDegree - g.natDegree))
            ≤ bivariateHouseNorm P * 1 := mul_le_mul (house_norm_C_coeff_le P _) (bivariate_house_norm_X_pow_le _)
              (bivariate_house_norm_nonneg _) (bivariate_house_norm_nonneg _)
          _ = bivariateHouseNorm P := mul_one _
      calc bivariateHouseNorm Q ≤ bivariateHouseNorm P + bivariateHouseNorm T := house_sum_sub_le P T
        _ ≤ bivariateHouseNorm P + bivariateHouseNorm P * bivariateHouseNorm g := by linarith
        _ = bivariateHouseNorm P * (1 + bivariateHouseNorm g) := by ring
    by_cases hQZero4 : Q = 0
    · rw [hModByMonicEq, hQZero4, zero_modByMonic, bivariate_house_norm_zero]
      exact mul_nonneg (bivariate_house_norm_nonneg P) (pow_nonneg (zero_le_one.trans h1) _)
    have hLeadingCoeffPNeZero : P.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hP0
    have hTNeZero : T ≠ 0 := mul_ne_zero (by simpa using hLeadingCoeffPNeZero) hg.ne_zero
    have hDegTEqDegP : T.natDegree = P.natDegree := by
      rw [hT, natDegree_mul (by simpa using hLeadingCoeffPNeZero) hg.ne_zero, natDegree_C_mul_X_pow _ _ hLeadingCoeffPNeZero]
      omega
    have hLeadingCoeffTEqP : T.leadingCoeff = P.leadingCoeff := by
      simp [hT, hg.leadingCoeff]
    have hDegQLtN : Q.natDegree < n := by
      rw [← h]
      refine natDegree_lt_natDegree hQZero4 (degree_sub_lt_left ?_ hP0 hLeadingCoeffTEqP.symm)
      rw [degree_eq_natDegree hP0, degree_eq_natDegree hTNeZero, hDegTEqDegP]
    rw [hModByMonicEq]
    calc bivariateHouseNorm (Q %ₘ g) ≤ bivariateHouseNorm Q * (1 + bivariateHouseNorm g) ^ Q.natDegree := ih _ hDegQLtN Q rfl
      _ ≤ bivariateHouseNorm P * (1 + bivariateHouseNorm g) * (1 + bivariateHouseNorm g) ^ (n - 1) :=
        mul_le_mul hQSizeBound (pow_le_pow_right₀ h1 (by omega)) (pow_nonneg (zero_le_one.trans h1) _)
          (mul_nonneg (bivariate_house_norm_nonneg P) (zero_le_one.trans h1))
      _ = bivariateHouseNorm P * (1 + bivariateHouseNorm g) ^ n := by
        rw [mul_assoc, ← pow_succ']
        congr 2
        omega


private theorem left_mul_matrix_eq_modByMonic_coeff {R : Type} [CommRing R] {g : R[X]} (hg : g.Monic) (A : R[X])
    (i j : Fin (AdjoinRoot.powerBasis' hg).dim) :
    Algebra.leftMulMatrix (AdjoinRoot.powerBasis' hg).basis (AdjoinRoot.mk g A) i j =
      ((A * X ^ (j : ℕ)) %ₘ g).coeff i := by
  rw [Algebra.leftMulMatrix_eq_repr_mul, PowerBasis.coe_basis]
  simp only [AdjoinRoot.powerBasis'_gen, ← AdjoinRoot.mk_X, ← map_pow, ← map_mul]
  exact (AdjoinRoot.powerBasisAux'_repr_apply_to_fun hg _ i).trans (by rw [AdjoinRoot.modByMonicHom_mk])

private theorem one_add_le_exp_one_add {x a : ℝ} (ha : 0 ≤ a) (h : x ≤ Real.exp a) : 1 + x ≤ Real.exp (1 + a) := by
  have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have h1 : 1 ≤ Real.exp a := Real.one_le_exp ha
  rw [Real.exp_add]
  nlinarith [Real.exp_pos a]

private theorem scaled_growth_add_one_le_next {n d m L Λ : ℝ} (hn : 0 ≤ n) (hnd : n ≤ d) (hm : 0 ≤ m) (hL : 0 ≤ L) (hΛ : 0 ≤ Λ) :
    n * n + n * (1 + 2 * m + L + (m + n) * (3 + 6 * d + Λ)) ≤ (m + d + 2) ^ 5 * (L + Λ + 1) := by
  have hd : 0 ≤ d := hn.trans hnd
  calc n * n + n * (1 + 2 * m + L + (m + n) * (3 + 6 * d + Λ))
      ≤ d * d + d * (1 + 2 * m + L + (m + d) * (3 + 6 * d + Λ)) := by gcongr
    _ ≤ (m + d + 2) ^ 5 * (L + Λ + 1) := by
      rw [← sub_nonneg]
      ring_nf
      positivity

theorem mul_charpoly_log_house_le {δ m : ℕ} {Λ L : ℝ} (M : ImportedModel K δ Λ) (A : (𝓞 K)[X][X])
    (hA : Sized2 A m L) (j k : ℕ) :
    Real.log (max 1 (house ((((mulCharpoly M.g A M.monic).coeff j).coeff k : 𝓞 K) : K))) ≤
      (m + δ + 2) ^ 5 * (L + Λ + 1) := by
  classical
  have hL : 0 ≤ L := (Real.log_nonneg (le_max_left _ _)).trans ((hA.2 0).2 0)
  have hΛ : 0 ≤ Λ := (Real.log_nonneg (le_max_left _ _)).trans ((M.sized.1.2 0).2 0)
  set N := M.g.natDegree with hN
  set H := bivariateHouseNorm M.g with hHDef
  set E := bivariateHouseNorm A * (1 + H) ^ (m + N) with hE
  have hHNonneg : 0 ≤ H := bivariate_house_norm_nonneg M.g
  have hOneLeOneAddH : 1 ≤ 1 + H := le_add_of_nonneg_right hHNonneg
  have hENonneg : 0 ≤ E := mul_nonneg (bivariate_house_norm_nonneg A) (pow_nonneg (zero_le_one.trans hOneLeOneAddH) _)
  set Mat := Algebra.leftMulMatrix (AdjoinRoot.powerBasis' M.monic).basis (AdjoinRoot.mk M.g A) with hLinear2
  have hentry : ∀ i l, bivariateHouseNorm (C (Mat i l)) ≤ E := by
    intro i l
    rw [hLinear2, left_mul_matrix_eq_modByMonic_coeff]
    refine (house_norm_C_coeff_le _ _).trans ((house_norm_modByMonic_le M.monic _).trans ?_)
    have hDegMulXPowLe : (A * X ^ (l : ℕ)).natDegree ≤ m + N :=
      natDegree_mul_le.trans (add_le_add hA.1 ((natDegree_X_pow_le _).trans l.is_lt.le))
    refine mul_le_mul ?_ (pow_le_pow_right₀ hOneLeOneAddH hDegMulXPowLe) (pow_nonneg (zero_le_one.trans hOneLeOneAddH) _)
      (bivariate_house_norm_nonneg A)
    calc bivariateHouseNorm (A * X ^ (l : ℕ)) ≤ bivariateHouseNorm A * 1 :=
          (bivariate_house_norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left (bivariate_house_norm_X_pow_le _) (bivariate_house_norm_nonneg A))
      _ = bivariateHouseNorm A := mul_one _
  have hchar : ∀ i l, bivariateHouseNorm (Mat.charmatrix i l) ≤ 1 + E := by
    intro i l
    rw [Matrix.charmatrix_apply]
    refine (house_sum_sub_le _ _).trans (add_le_add ?_ (hentry i l))
    by_cases hiEqL : i = l
    · simpa [hiEqL] using bivariate_house_norm_X_pow_le (K := K) 1
    · simp [Matrix.diagonal_apply_ne _ hiEqL, bivariate_house_norm_zero]
  have hFactorialSizeBound : bivariateHouseNorm (mulCharpoly M.g A M.monic) ≤ N.factorial * (1 + E) ^ N := by
    rw [mulCharpoly, ← hLinear2, Matrix.charpoly, Matrix.det_apply]
    refine (Finset.le_sum_of_subadditive bivariateHouseNorm bivariate_house_norm_zero.le bivariate_house_norm_add_le _ _).trans ?_
    calc _ ≤ ∑ _σ : Equiv.Perm (Fin (AdjoinRoot.powerBasis' M.monic).dim), (1 + E) ^ N :=
          Finset.sum_le_sum fun σ _ => by
            have hCharmatrixProdSizeBound : bivariateHouseNorm (∏ i, Mat.charmatrix (σ i) i) ≤ (1 + E) ^ N := by
              refine (bivariate_house_norm_prod_le _ _).trans ?_
              calc ∏ i, bivariateHouseNorm (Mat.charmatrix (σ i) i)
                  ≤ ∏ _i : Fin (AdjoinRoot.powerBasis' M.monic).dim, (1 + E) :=
                    Finset.prod_le_prod₀ (fun i _ => bivariate_house_norm_nonneg _) fun i _ => hchar _ _
                _ = (1 + E) ^ N := by simp [hN]
            rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs
            · simpa [hs] using hCharmatrixProdSizeBound
            · simpa [hs, Units.smul_def, house_sum_neg] using hCharmatrixProdSizeBound
      _ = N.factorial * (1 + E) ^ N := by simp [hN, Fintype.card_perm, Fintype.card_fin]
  have hδ : (N : ℝ) ≤ δ := by exact_mod_cast M.degree
  have hAddOneLeExp : ∀ x : ℝ, 0 ≤ x → x + 1 ≤ Real.exp x := fun x _ => by linarith [Real.add_one_le_exp x]
  have hHLeExp : H ≤ Real.exp (2 + 6 * δ + Λ) := by
    have hs := bivariate_house_norm_le_of_sized M.sized.1
    push_cast at hs
    have hDoubleCubeAddOneLeExp : (2 : ℝ) * δ ^ 3 + 1 ≤ Real.exp (1 + 3 * δ) := by
      have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      have hDeltaAddOneCubeLeExp : ((δ : ℝ) + 1) ^ 3 ≤ Real.exp (3 * δ) := by
        rw [show (3 : ℝ) * δ = ((3 : ℕ) : ℝ) * δ by norm_num, Real.exp_nat_mul]
        exact pow_le_pow_left₀ (by positivity) (hAddOneLeExp _ (by positivity)) 3
      calc (2 : ℝ) * δ ^ 3 + 1 ≤ 2 * (δ + 1) ^ 3 := by
            rw [← sub_nonneg]; ring_nf; positivity
        _ ≤ Real.exp 1 * Real.exp (3 * δ) := mul_le_mul h2 hDeltaAddOneCubeLeExp (by positivity) (by positivity)
        _ = Real.exp (1 + 3 * δ) := (Real.exp_add _ _).symm
    calc H ≤ (2 * (δ : ℝ) ^ 3 + 1) ^ 2 * Real.exp Λ := hs
      _ ≤ Real.exp (1 + 3 * δ) ^ 2 * Real.exp Λ := by gcongr
      _ = Real.exp (2 + 6 * δ + Λ) := by
        rw [← Real.exp_nat_mul, ← Real.exp_add]; push_cast; ring_nf
  have hSizeALeExp : bivariateHouseNorm A ≤ Real.exp (2 * m + L) := by
    calc bivariateHouseNorm A ≤ ((m : ℝ) + 1) ^ 2 * Real.exp L := by exact_mod_cast bivariate_house_norm_le_of_sized hA
      _ ≤ Real.exp m ^ 2 * Real.exp L := by gcongr; exact hAddOneLeExp _ (by positivity)
      _ = Real.exp (2 * m + L) := by
        rw [← Real.exp_nat_mul, ← Real.exp_add]; push_cast; ring_nf
  set c : ℝ := 3 + 6 * δ + Λ with hc
  set F : ℝ := 1 + 2 * m + L + (m + N) * c with hF
  have hOneAddHLeExp : 1 + H ≤ Real.exp c := by
    rw [hc, show (3 : ℝ) + 6 * δ + Λ = 1 + (2 + 6 * δ + Λ) by ring]
    exact one_add_le_exp_one_add (by positivity) hHLeExp
  have hOneAddELeExp : 1 + E ≤ Real.exp F := by
    rw [hF, show (1 : ℝ) + 2 * m + L + (m + N) * c = 1 + (2 * m + L + (m + N) * c) by ring]
    refine one_add_le_exp_one_add (by positivity) ?_
    calc E ≤ Real.exp (2 * m + L) * Real.exp c ^ (m + N) :=
          mul_le_mul hSizeALeExp (pow_le_pow_left₀ (zero_le_one.trans hOneLeOneAddH) hOneAddHLeExp _)
            (pow_nonneg (zero_le_one.trans hOneLeOneAddH) _) (Real.exp_pos _).le
      _ = Real.exp (2 * m + L + (m + N) * c) := by
        rw [← Real.exp_nat_mul, ← Real.exp_add]; push_cast; ring_nf
  have hFactorialLeExp : (N.factorial : ℝ) ≤ Real.exp (N * N) := by
    calc (N.factorial : ℝ) ≤ (N : ℝ) ^ N := by exact_mod_cast Nat.factorial_le_pow N
      _ ≤ Real.exp N ^ N := pow_le_pow_left₀ (by positivity) (by linarith [hAddOneLeExp N (by positivity)]) N
      _ = Real.exp (N * N) := by rw [← Real.exp_nat_mul]
  have hFactorialMulPowLeExp : (N.factorial : ℝ) * (1 + E) ^ N ≤ Real.exp ((m + δ + 2) ^ 5 * (L + Λ + 1)) := by
    calc (N.factorial : ℝ) * (1 + E) ^ N ≤ Real.exp (N * N) * Real.exp F ^ N :=
          mul_le_mul hFactorialLeExp (pow_le_pow_left₀ (by positivity) hOneAddELeExp N) (by positivity) (Real.exp_pos _).le
      _ = Real.exp (N * N + N * F) := by rw [← Real.exp_nat_mul, ← Real.exp_add]
      _ ≤ Real.exp ((m + δ + 2) ^ 5 * (L + Λ + 1)) :=
          Real.exp_le_exp.mpr (scaled_growth_add_one_le_next (by positivity) hδ (by positivity) hL hΛ)
  rw [Real.log_le_iff_le_exp (lt_of_lt_of_le zero_lt_one (le_max_left _ _))]
  exact max_le (Real.one_le_exp (by positivity))
    ((house_coeff_le_bivariate_house_norm _ j k).trans (hFactorialSizeBound.trans hFactorialMulPowLeExp))

end ArithmeticCore.PlaneModel2
