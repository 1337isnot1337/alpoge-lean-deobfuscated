/- Reading edition
For coprime pairs, shows GL (Fin 2) k source substitutions and target changes preserve
coprimality and pairDegree and transform projectivePairEval and localPairScore.
-/

module

public import P.PrimeCoordinates.H.HomogeneousProjectivePolynomialEvaluation

@[expose] public section

open Polynomial
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates.ProjectivePolynomialPairs

variable {k : Type} [Field k] {A : Type} [CommRing A] [Algebra k A]

def mobiusSubst (γ : GL (Fin 2) k) (D : ℕ) (q : k[X]) : k[X] :=
  homEval D q (C (γ 0 0) * X + C (γ 0 1)) (C (γ 1 0) * X + C (γ 1 1))

variable (γ : GL (Fin 2) k)

theorem natDegree_mobiusSubst_le (D : ℕ) (q : k[X]) : (mobiusSubst γ D q).natDegree ≤ D :=
  nat_degree_homEval_linear_le D q natDegree_linear_le natDegree_linear_le

theorem triple_form_substitution (D : ℕ) (q : k[X]) (x y : A) : homEval D (mobiusSubst γ D q) x y =
    homEval D q (algebraMap k A (γ 0 0) * x + algebraMap k A (γ 0 1) * y)
      (algebraMap k A (γ 1 0) * x + algebraMap k A (γ 1 1) * y) := by
  rw [mobiusSubst, homEval_comp_linear D q natDegree_linear_le natDegree_linear_le, homEval_linear, homEval_linear]

theorem mobiusSubst_mobiusSubst (γ' : GL (Fin 2) k) (D : ℕ) (q : k[X]) : mobiusSubst γ' D (mobiusSubst γ D q) = mobiusSubst (γ * γ') D q := by
  rw [mobiusSubst, triple_form_substitution, mobiusSubst]
  congr 1 <;> simp only [algebraMap_eq, Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, C_add, C_mul] <;> ring

theorem mobiusSubst_one {D : ℕ} {q : k[X]} (hq : q.natDegree ≤ D) : mobiusSubst 1 D q = q := by
  simpa [mobiusSubst] using homEval_X_one hq

theorem mobiusSubst_inv_mobiusSubst {D : ℕ} {q : k[X]} (hq : q.natDegree ≤ D) : mobiusSubst γ⁻¹ D (mobiusSubst γ D q) = q := by
  rw [mobiusSubst_mobiusSubst, mul_inv_cancel, mobiusSubst_one hq]

theorem mobiusSubst_zero (D : ℕ) : mobiusSubst γ D 0 = 0 := by
  simp [mobiusSubst, homEval]

theorem mobiusSubst_eq_zero_iff {D : ℕ} {q : k[X]} (hq : q.natDegree ≤ D) : mobiusSubst γ D q = 0 ↔ q = 0 :=
  ⟨fun h => by rw [← mobiusSubst_inv_mobiusSubst γ hq, h, mobiusSubst_zero], fun h => h ▸ mobiusSubst_zero γ D⟩

theorem mobiusSubst_mul {D E : ℕ} {p q : k[X]} (hp : p.natDegree ≤ D) (hq : q.natDegree ≤ E) :
    mobiusSubst γ (D + E) (p * q) = mobiusSubst γ D p * mobiusSubst γ E q := homEval_mul hp hq _ _

theorem mobiusSubst_linear_pow {L : k[X]} (hL : L.natDegree ≤ 1) (n : ℕ) : mobiusSubst γ n (L ^ n) = mobiusSubst γ 1 L ^ n := homEval_linear_pow hL n _ _

theorem target_polynomial_sub (D : ℕ) (l : OnePoint k) (f g : k[X]) :
    targetPolynomial l (mobiusSubst γ D f) (mobiusSubst γ D g) = mobiusSubst γ D (targetPolynomial l f g) := by
  cases l with
  | infty => rfl
  | coe v => simp only [targetPolynomial, OnePoint.elim_some, mobiusSubst, homEval_sub, homEval_const_mul, algebraMap_eq]

theorem matrix_mul_coords_ne_zero {x y : k} (h : x ≠ 0 ∨ y ≠ 0) :
    γ 0 0 * x + γ 0 1 * y ≠ 0 ∨ γ 1 0 * x + γ 1 1 * y ≠ 0 := by
  by_contra hc
  push Not at hc
  have hd : γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 ≠ 0 := by
    simpa [Matrix.det_fin_two] using γ.det_ne_zero
  rcases h with h | h
  · exact mul_ne_zero hd h (by linear_combination γ 1 1 * hc.1 - γ 0 1 * hc.2)
  · exact mul_ne_zero hd h (by linear_combination γ 0 0 * hc.2 - γ 1 0 * hc.1)

theorem projective_coords_ne_zero (s : OnePoint k) : projectiveNumerator s ≠ 0 ∨ projectiveDenominator s ≠ 0 := by
  cases s <;> simp [projectiveNumerator, projectiveDenominator]

variable [DecidableEq k]

theorem smul_eq_ratio_coords (s : OnePoint k) :
    γ • s = projectiveRatio (γ 1 0 * projectiveNumerator s + γ 1 1 * projectiveDenominator s) (γ 0 0 *
        projectiveNumerator s + γ 0 1 * projectiveDenominator s) := by
  cases s with
  | infty => rw [OnePoint.smul_infty_eq_ite]; simp [projectiveRatio, projectiveNumerator, projectiveDenominator]
  | coe v => rw [OnePoint.smul_some_eq_ite]; simp [projectiveRatio, projectiveNumerator, projectiveDenominator]

theorem smul_ratio {x y : k} (h : x ≠ 0 ∨ y ≠ 0) :
    γ • projectiveRatio x y = projectiveRatio (γ 1 0 * y + γ 1 1 * x) (γ 0 0 * y + γ 0 1 * x) := by
  obtain ⟨c, hc, hy, hx⟩ := exists_scale_projective_coordinates h
  rw [smul_eq_ratio_coords, ← ratio_mul_left_cancel hc]
  congr 1
  · linear_combination -γ 1 0 * hy - γ 1 1 * hx
  · linear_combination -γ 0 0 * hy - γ 0 1 * hx

theorem exists_scale_val_sub (s : OnePoint k) :
    ∃ c : k, c ≠ 0 ∧ ∀ (D : ℕ) (q : k[X]), val D (mobiusSubst γ D q) s = c ^ D * val D q (γ • s) := by
  obtain ⟨c, hc, hx, hy⟩ := exists_scale_projective_coordinates (matrix_mul_coords_ne_zero γ (projective_coords_ne_zero s)).symm
  rw [← smul_eq_ratio_coords] at hx hy
  refine ⟨c, hc, fun D q => ?_⟩
  rw [val, triple_form_substitution, val, ← homEval_scale, ← hx, ← hy]
  rfl

theorem sub_point_linear_smul (b : OnePoint k) : ∃ c : k, c ≠ 0 ∧ mobiusSubst γ 1 (pointLinear (γ • b)) =
    C c * pointLinear b := by
  obtain ⟨c, -, hc⟩ := exists_scale_val_sub γ b
  obtain ⟨e, he⟩ := eq_const_mul_point_linear_of_val_zero (natDegree_mobiusSubst_le γ 1 (pointLinear (γ •
      b))) (by rw [hc, val_point_linear_self, mul_zero])
  refine ⟨e, ?_, he⟩
  rintro rfl
  rw [C_0, zero_mul, mobiusSubst_eq_zero_iff γ (natDegree_linear_le_one _)] at he
  exact point_polynomial_ne_zero _ he

theorem vanishing_order_le_sub (b : OnePoint k) {D : ℕ} {q : k[X]} (hq : q.natDegree ≤ D) (h₀ : q ≠ 0) :
    projectiveVanishingOrder (γ • b) D q ≤ projectiveVanishingOrder b D (mobiusSubst γ D q) := by
  obtain ⟨E, r, hD, hr, hqr⟩ := (le_vanishing_order_iff_factorization hq h₀).mp (le_refl (projectiveVanishingOrder (γ • b) D q))
  obtain ⟨c, -, hc⟩ := sub_point_linear_smul γ b
  generalize projectiveVanishingOrder (γ • b) D q = m at hD hqr
  rw [le_vanishing_order_iff_factorization (natDegree_mobiusSubst_le γ D q) ((mobiusSubst_eq_zero_iff γ hq).not.mpr h₀)]
  refine ⟨E, C (c ^ m) * mobiusSubst γ E r, hD, (natDegree_C_mul_le _ _).trans (natDegree_mobiusSubst_le γ E r), ?_⟩
  rw [hqr, hD, mobiusSubst_mul γ (nat_degree_linear_pow_le (natDegree_linear_le_one _) m) hr, mobiusSubst_linear_pow γ (natDegree_linear_le_one _), hc,
    C_pow]
  ring

theorem vanishing_order_sub (b : OnePoint k) {D : ℕ} {q : k[X]} (hq : q.natDegree ≤ D) (h₀ : q ≠ 0) :
    projectiveVanishingOrder b D (mobiusSubst γ D q) = projectiveVanishingOrder (γ • b) D q := by
  refine le_antisymm ?_ (vanishing_order_le_sub γ b hq h₀)
  have h := vanishing_order_le_sub γ⁻¹ (γ • b) (natDegree_mobiusSubst_le γ D q) ((mobiusSubst_eq_zero_iff γ hq).not.mpr h₀)
  rwa [inv_smul_smul, mobiusSubst_inv_mobiusSubst γ hq] at h

theorem val_sub_ne_zero_or_of_coprime {f g : k[X]} (h : IsCoprime f g) (s : OnePoint k) :
    val (pairDegree f g) (mobiusSubst γ (pairDegree f g) f) s ≠ 0 ∨ val (pairDegree f g) (mobiusSubst γ (pairDegree f g) g) s ≠ 0 := by
  obtain ⟨c, hc, hValEq14⟩ := exists_scale_val_sub γ s
  rw [hValEq14, hValEq14]
  exact (val_ne_zero_or_of_coprime h (γ • s)).imp (mul_ne_zero (pow_ne_zero _ hc)) (mul_ne_zero (pow_ne_zero _ hc))

theorem pair_degree_sub {f g : k[X]} (h : IsCoprime f g) :
    pairDegree (mobiusSubst γ (pairDegree f g) f) (mobiusSubst γ (pairDegree f g) g) = pairDegree f g :=
  pair_degree_eq_of_val_infty_ne_zero (natDegree_mobiusSubst_le _ _ _) (natDegree_mobiusSubst_le _ _ _) (val_sub_ne_zero_or_of_coprime γ h _)

theorem coprime_sub {f g : k[X]} (h : IsCoprime f g) :
    IsCoprime (mobiusSubst γ (pairDegree f g) f) (mobiusSubst γ (pairDegree f g) g) := by
  obtain ⟨u, v, huv⟩ := id h
  obtain ⟨c, hc, hLinearCoeff2⟩ := sub_point_linear_smul γ (γ⁻¹ • OnePoint.infty)
  rw [smul_inv_smul] at hLinearCoeff2
  set s : OnePoint k := γ⁻¹ • OnePoint.infty
  set n := pairDegree u v + pairDegree f g
  have hSubPairSumEq : mobiusSubst γ (pairDegree u v) u * mobiusSubst γ (pairDegree f g) f + mobiusSubst γ (pairDegree u v) v * mobiusSubst γ (pairDegree f g) g =
      (C c * pointLinear s) ^ n := by
    rw [← mobiusSubst_mul γ (nat_degree_left_le_pair_degree u v) (nat_degree_left_le_pair_degree f g),
      ← mobiusSubst_mul γ (nat_degree_right_le_pair_degree u v) (nat_degree_right_le_pair_degree f g), ← hLinearCoeff2,
      ← mobiusSubst_linear_pow γ (natDegree_linear_le_one _), mobiusSubst, mobiusSubst, ← homEval_add, huv]
    simp [mobiusSubst, pointLinear, n]
  have hSubValNeZeroImp : ∀ q : k[X], val (pairDegree f g) (mobiusSubst γ (pairDegree f g) q) s ≠ 0 →
      IsCoprime ((C c * pointLinear s) ^ n) (mobiusSubst γ (pairDegree f g) q) := fun q hq =>
    ((isCoprime_mul_unit_left_left (isUnit_C.mpr hc.isUnit) _ _).mpr
      (coprime_point_linear_of_val_ne_zero (natDegree_mobiusSubst_le _ _ _) hq)).pow_left
  refine IsRelPrime.isCoprime fun z hf hg => ?_
  have hz : z ∣ (C c * pointLinear s) ^ n := hSubPairSumEq ▸ dvd_add (hf.mul_left _) (hg.mul_left _)
  rcases val_sub_ne_zero_or_of_coprime γ h s with hs | hs
  · exact (hSubValNeZeroImp f hs).isUnit_of_dvd' hz hf
  · exact (hSubValNeZeroImp g hs).isUnit_of_dvd' hz hg

omit [DecidableEq k] in
theorem nat_degree_target_polynomial_le (l : OnePoint k) (f g : k[X]) : (targetPolynomial l f g).natDegree ≤ pairDegree f g := by
  cases l with
  | infty => exact nat_degree_left_le_pair_degree f g
  | coe v =>
    exact (Polynomial.natDegree_sub_le _ _).trans
      (max_le (nat_degree_right_le_pair_degree f g) ((natDegree_C_mul_le _ _).trans (nat_degree_left_le_pair_degree f g)))

theorem local_pair_score_sub (a : ℕ) (b l : OnePoint k) {f g : k[X]} (h : IsCoprime f g) :
    localPairScore a b l (mobiusSubst γ (pairDegree f g) f) (mobiusSubst γ (pairDegree f g) g) = localPairScore a (γ • b) l f g := by
  rw [localPairScore, localPairScore, pair_degree_sub γ h, target_polynomial_sub]
  by_cases h₀ : targetPolynomial l f g = 0
  · simp [mobiusSubst_zero, h₀]
  · simp [mobiusSubst_eq_zero_iff γ (nat_degree_target_polynomial_le l f g), h₀, vanishing_order_sub γ b
      (nat_degree_target_polynomial_le l f g) h₀]

theorem projective_pair_eval_sub {f g : k[X]} (h : IsCoprime f g) (s : OnePoint k) :
    projectivePairEval (mobiusSubst γ (pairDegree f g) f) (mobiusSubst γ (pairDegree f g) g) s = projectivePairEval f g (γ • s) := by
  obtain ⟨c, hc, hValEq14⟩ := exists_scale_val_sub γ s
  rw [projective_pair_eval_eq_ratio, projective_pair_eval_eq_ratio, pair_degree_sub γ h, hValEq14, hValEq14,
      ratio_mul_left_cancel (pow_ne_zero _ hc)]

omit [DecidableEq k] in
theorem val_linear_combination (D : ℕ) (a b : k) (f g : k[X]) (s : OnePoint k) :
    val D (C a * g + C b * f) s = a * val D g s + b * val D f s := by
  simp only [val, homEval_add, homEval_const_mul, Algebra.algebraMap_self_apply]

omit [DecidableEq k] in
theorem nat_degree_linear_combination_le (a b : k) (f g : k[X]) : (C a * g + C b * f).natDegree ≤ pairDegree f g :=
  natDegree_add_le_of_degree_le ((natDegree_C_mul_le _ _).trans (nat_degree_right_le_pair_degree f g))
    ((natDegree_C_mul_le _ _).trans (nat_degree_left_le_pair_degree f g))

omit [DecidableEq k] in
theorem pair_degree_target_change {f g : k[X]} (h : IsCoprime f g) :
    pairDegree (C (γ 1 0) * g + C (γ 1 1) * f) (C (γ 0 0) * g + C (γ 0 1) * f) = pairDegree f g := by
  refine pair_degree_eq_of_val_infty_ne_zero (nat_degree_linear_combination_le _ _ f g) (nat_degree_linear_combination_le _ _ f g) ?_
  rw [val_linear_combination, val_linear_combination]
  exact (matrix_mul_coords_ne_zero γ (val_ne_zero_or_of_coprime h _).symm).symm

omit [DecidableEq k] in
theorem coprime_target_change {f g : k[X]} (h : IsCoprime f g) :
    IsCoprime (C (γ 1 0) * g + C (γ 1 1) * f) (C (γ 0 0) * g + C (γ 0 1) * f) := by
  obtain ⟨u, v, huv⟩ := h
  have hd : γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 ≠ 0 := by
    simpa [Matrix.det_fin_two] using γ.det_ne_zero
  obtain ⟨e, he⟩ := hd.isUnit.exists_right_inv
  have hDetMulInv : (C (γ 0 0) * C (γ 1 1) - C (γ 0 1) * C (γ 1 0)) * C e = (1 : k[X]) := by
    rw [← C_mul, ← C_mul, ← C_sub, ← C_mul, he, C_1]
  exact ⟨C e * (C (γ 0 0) * u - C (γ 0 1) * v), C e * (C (γ 1 1) * v - C (γ 1 0) * u),
    by linear_combination huv + (u * f + v * g) * hDetMulInv⟩

theorem target_polynomial_change_eq_const_mul (l : OnePoint k) (f g : k[X]) : ∃ c : k, c ≠ 0 ∧
    targetPolynomial (γ • l) (C (γ 1 0) * g + C (γ 1 1) * f) (C (γ 0 0) * g + C (γ 0 1) * f) = C c * targetPolynomial l f g := by
  obtain ⟨c, hc, hLinearCoeff2⟩ := sub_point_linear_smul γ l
  refine ⟨c, hc, ?_⟩
  have h := triple_form_substitution γ 1 (pointLinear (γ • l)) g f
  rw [hLinearCoeff2, homEval_const_mul, algebraMap_eq] at h
  rw [target_polynomial_eq_homEval, target_polynomial_eq_homEval, h]

theorem local_pair_score_target_change (a : ℕ) (b l : OnePoint k) {f g : k[X]} (h : IsCoprime f g) :
    localPairScore a b (γ • l) (C (γ 1 0) * g + C (γ 1 1) * f) (C (γ 0 0) * g + C (γ 0 1) * f) = localPairScore a b l f g := by
  obtain ⟨c, hc, hl⟩ := target_polynomial_change_eq_const_mul γ l f g
  by_cases h₀ : targetPolynomial l f g = 0 <;> simp [localPairScore, pair_degree_target_change γ h, hl,
      vanishing_order_const_mul b _ hc, hc, h₀]

theorem projective_pair_eval_target_change {f g : k[X]} (h : IsCoprime f g) (s : OnePoint k) :
    projectivePairEval (C (γ 1 0) * g + C (γ 1 1) * f) (C (γ 0 0) * g + C (γ 0 1) * f) s = γ • projectivePairEval f g s := by
  rw [projective_pair_eval_eq_ratio, projective_pair_eval_eq_ratio, pair_degree_target_change γ h,
      val_linear_combination, val_linear_combination, smul_ratio γ (val_ne_zero_or_of_coprime h s)]

end AuxiliaryTheory.PrimeCoordinates.ProjectivePolynomialPairs
