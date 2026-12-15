import RationalAbc.HomogeneousForms
import Mathlib.Topology.Compactification.OnePoint.ProjectiveLine
import Mathlib.Tactic.LinearCombination

/-!
# Changing source and target coordinates

Precomposition pulls back degree-D forms by an invertible matrix.
The two forms acquire the same nonzero scale at any given projective
point. Pulling a node factor back gives another node factor up to a
unit, so orders are preserved. Postcomposition instead takes invertible
linear combinations of the two forms and moves the targets with them.

Reading edition of Alpöge–Anonymous–Claude, project 11, P.M54101.
-/

open Polynomial
noncomputable section
namespace RationalAbcReading.Preliminary.Exchange.ProjectiveScore.Homogeneous

variable {k : Type} [Field k] {A : Type} [CommRing A] [Algebra k A]

-- Project 11 · P.M54101 · lines 13–46
def pullForm (γ : GL (Fin 2) k) (D : ℕ) (q : k[X]) : k[X] :=
  homEval D q (C (γ 0 0) * X + C (γ 0 1)) (C (γ 1 0) * X + C (γ 1 1))

variable (γ : GL (Fin 2) k)

theorem degree_pullForm_le (D : ℕ) (q : k[X]) : (pullForm γ D q).natDegree ≤ D :=
  degree_substitution_le D q natDegree_linear_le natDegree_linear_le

theorem homEval_pullForm (D : ℕ) (q : k[X]) (x y : A) : homEval D (pullForm γ D q) x y =
    homEval D q (algebraMap k A (γ 0 0) * x + algebraMap k A (γ 0 1) * y)
      (algebraMap k A (γ 1 0) * x + algebraMap k A (γ 1 1) * y) := by
  rw [pullForm, homEval_substitution D q natDegree_linear_le natDegree_linear_le, homEval_linear, homEval_linear]

theorem pullForm_pullForm (γ' : GL (Fin 2) k) (D : ℕ) (q : k[X]) : pullForm γ' D (pullForm γ D q) = pullForm (γ * γ') D q := by
  rw [pullForm, homEval_pullForm, pullForm]
  congr 1 <;> simp only [algebraMap_eq, Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, C_add, C_mul] <;> ring

theorem pullForm_one {D : ℕ} {q : k[X]} (hq : q.natDegree ≤ D) : pullForm 1 D q = q := by
  simpa [pullForm] using homEval_X_one hq

theorem pullForm_inv {D : ℕ} {q : k[X]} (hq : q.natDegree ≤ D) : pullForm γ⁻¹ D (pullForm γ D q) = q := by
  rw [pullForm_pullForm, mul_inv_cancel, pullForm_one hq]

theorem pullForm_zero (D : ℕ) : pullForm γ D 0 = 0 := by
  simp [pullForm, homEval]

theorem pullForm_eq_zero {D : ℕ} {q : k[X]} (hq : q.natDegree ≤ D) : pullForm γ D q = 0 ↔ q = 0 :=
  ⟨fun h => by rw [← pullForm_inv γ hq, h, pullForm_zero], fun h => h ▸ pullForm_zero γ D⟩

theorem pullForm_mul {D E : ℕ} {p q : k[X]} (hp : p.natDegree ≤ D) (hq : q.natDegree ≤ E) :
    pullForm γ (D + E) (p * q) = pullForm γ D p * pullForm γ E q := homEval_mul hp hq _ _

theorem pullForm_linear_pow {L : k[X]} (hL : L.natDegree ≤ 1) (n : ℕ) : pullForm γ n (L ^ n) = pullForm γ 1 L ^ n := homEval_linear_pow hL n _ _

-- Project 11 · P.M54101 · lines 47–81
theorem targetEquation_pullForm (D : ℕ) (l : OnePoint k) (f g : k[X]) :
    targetEquation l (pullForm γ D f) (pullForm γ D g) = pullForm γ D (targetEquation l f g) := by
  cases l with
  | infty => rfl
  | coe v => simp only [targetEquation, OnePoint.elim_some, pullForm, homEval_sub, homEval_C_mul, algebraMap_eq]

theorem matrix_pair_ne_zero {x y : k} (h : x ≠ 0 ∨ y ≠ 0) :
    γ 0 0 * x + γ 0 1 * y ≠ 0 ∨ γ 1 0 * x + γ 1 1 * y ≠ 0 := by
  by_contra hc
  push Not at hc
  have hd : γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 ≠ 0 := by
    simpa [Matrix.det_fin_two] using γ.det_ne_zero
  rcases h with h | h
  · exact mul_ne_zero hd h (by linear_combination γ 1 1 * hc.1 - γ 0 1 * hc.2)
  · exact mul_ne_zero hd h (by linear_combination γ 0 0 * hc.2 - γ 1 0 * hc.1)

theorem coords_ne_zero (s : OnePoint k) : firstCoord s ≠ 0 ∨ secondCoord s ≠ 0 := by
  cases s <;> simp [firstCoord, secondCoord]

variable [DecidableEq k]

theorem smul_coords (s : OnePoint k) :
    γ • s = ratio (γ 1 0 * firstCoord s + γ 1 1 * secondCoord s) (γ 0 0 * firstCoord s + γ 0 1 * secondCoord s) := by
  cases s with
  | infty => rw [OnePoint.smul_infty_eq_ite]; simp [ratio, firstCoord, secondCoord]
  | coe v => rw [OnePoint.smul_some_eq_ite]; simp [ratio, firstCoord, secondCoord]

theorem smul_ratio {x y : k} (h : x ≠ 0 ∨ y ≠ 0) :
    γ • ratio x y = ratio (γ 1 0 * y + γ 1 1 * x) (γ 0 0 * y + γ 0 1 * x) := by
  obtain ⟨c, hc, hy, hx⟩ := exists_ratio_scale h
  rw [smul_coords, ← ratio_scale hc]
  congr 1
  · linear_combination -γ 1 0 * hy - γ 1 1 * hx
  · linear_combination -γ 0 0 * hy - γ 0 1 * hx

-- Project 11 · P.M54101 · lines 82–114
theorem homValue_pullForm (s : OnePoint k) :
    ∃ c : k, c ≠ 0 ∧ ∀ (D : ℕ) (q : k[X]), homValue D (pullForm γ D q) s = c ^ D * homValue D q (γ • s) := by
  obtain ⟨c, hc, hx, hy⟩ := exists_ratio_scale (matrix_pair_ne_zero γ (coords_ne_zero s)).symm
  rw [← smul_coords] at hx hy
  refine ⟨c, hc, fun D q => ?_⟩
  rw [homValue, homEval_pullForm, homValue, ← homEval_scale, ← hx, ← hy]
  rfl

theorem pullForm_nodeFactor (b : OnePoint k) : ∃ c : k, c ≠ 0 ∧ pullForm γ 1 (nodeFactor (γ • b)) = C c * nodeFactor b := by
  obtain ⟨c, -, hc⟩ := homValue_pullForm γ b
  obtain ⟨e, he⟩ := linear_multiple_of_vanish (degree_pullForm_le γ 1 (nodeFactor (γ • b))) (by rw [hc, homValue_nodeFactor, mul_zero])
  refine ⟨e, ?_, he⟩
  rintro rfl
  rw [C_0, zero_mul, pullForm_eq_zero γ (degree_nodeFactor_le _)] at he
  exact nodeFactor_ne_zero _ he

theorem pointOrder_le_pullForm (b : OnePoint k) {D : ℕ} {q : k[X]} (hq : q.natDegree ≤ D) (h₀ : q ≠ 0) :
    pointOrder (γ • b) D q ≤ pointOrder b D (pullForm γ D q) := by
  obtain ⟨E, r, hD, hr, hqr⟩ := (le_pointOrder_iff_factor hq h₀).mp (le_refl (pointOrder (γ • b) D q))
  obtain ⟨c, -, hc⟩ := pullForm_nodeFactor γ b
  generalize pointOrder (γ • b) D q = m at hD hqr
  rw [le_pointOrder_iff_factor (degree_pullForm_le γ D q) ((pullForm_eq_zero γ hq).not.mpr h₀)]
  refine ⟨E, C (c ^ m) * pullForm γ E r, hD, (natDegree_C_mul_le _ _).trans (degree_pullForm_le γ E r), ?_⟩
  rw [hqr, hD, pullForm_mul γ (degree_linear_pow_le (degree_nodeFactor_le _) m) hr, pullForm_linear_pow γ (degree_nodeFactor_le _), hc,
    C_pow]
  ring

theorem pointOrder_pullForm (b : OnePoint k) {D : ℕ} {q : k[X]} (hq : q.natDegree ≤ D) (h₀ : q ≠ 0) :
    pointOrder b D (pullForm γ D q) = pointOrder (γ • b) D q := by
  refine le_antisymm ?_ (pointOrder_le_pullForm γ b hq h₀)
  have h := pointOrder_le_pullForm γ⁻¹ (γ • b) (degree_pullForm_le γ D q) ((pullForm_eq_zero γ hq).not.mpr h₀)
  rwa [inv_smul_smul, pullForm_inv γ hq] at h

-- Project 11 · P.M54101 · lines 115–147
theorem pullForm_pair_ne_zero {f g : k[X]} (h : IsCoprime f g) (s : OnePoint k) :
    homValue (pairDegree f g) (pullForm γ (pairDegree f g) f) s ≠ 0 ∨ homValue (pairDegree f g) (pullForm γ (pairDegree f g) g) s ≠ 0 := by
  obtain ⟨c, hc, value_scale⟩ := homValue_pullForm γ s
  rw [value_scale, value_scale]
  exact (homValue_pair_ne_zero h (γ • s)).imp (mul_ne_zero (pow_ne_zero _ hc)) (mul_ne_zero (pow_ne_zero _ hc))

theorem pairDegree_pullForm {f g : k[X]} (h : IsCoprime f g) :
    pairDegree (pullForm γ (pairDegree f g) f) (pullForm γ (pairDegree f g) g) = pairDegree f g :=
  pairDegree_of_infty (degree_pullForm_le _ _ _) (degree_pullForm_le _ _ _) (pullForm_pair_ne_zero γ h _)

theorem isCoprime_pullForm {f g : k[X]} (h : IsCoprime f g) :
    IsCoprime (pullForm γ (pairDegree f g) f) (pullForm γ (pairDegree f g) g) := by
  obtain ⟨u, v, huv⟩ := id h
  obtain ⟨c, hc, transformed_factor⟩ := pullForm_nodeFactor γ (γ⁻¹ • OnePoint.infty)
  rw [smul_inv_smul] at transformed_factor
  set s : OnePoint k := γ⁻¹ • OnePoint.infty
  set n := pairDegree u v + pairDegree f g
  have transformed_bezout : pullForm γ (pairDegree u v) u * pullForm γ (pairDegree f g) f + pullForm γ (pairDegree u v) v * pullForm γ (pairDegree f g) g =
      (C c * nodeFactor s) ^ n := by
    rw [← pullForm_mul γ (degree_first_le u v) (degree_first_le f g),
      ← pullForm_mul γ (degree_second_le u v) (degree_second_le f g), ← transformed_factor,
      ← pullForm_linear_pow γ (degree_nodeFactor_le _), pullForm, pullForm, ← homEval_add, huv]
    simp [pullForm, nodeFactor, n]
  have coprime_factor : ∀ q : k[X], homValue (pairDegree f g) (pullForm γ (pairDegree f g) q) s ≠ 0 →
      IsCoprime ((C c * nodeFactor s) ^ n) (pullForm γ (pairDegree f g) q) := fun q hq =>
    ((isCoprime_mul_unit_left_left (isUnit_C.mpr hc.isUnit) _ _).mpr
      (isCoprime_of_homValue_ne_zero (degree_pullForm_le _ _ _) hq)).pow_left
  refine IsRelPrime.isCoprime fun z hf hg => ?_
  have hz : z ∣ (C c * nodeFactor s) ^ n := transformed_bezout ▸ dvd_add (hf.mul_left _) (hg.mul_left _)
  rcases pullForm_pair_ne_zero γ h s with hs | hs
  · exact (coprime_factor f hs).isUnit_of_dvd' hz hf
  · exact (coprime_factor g hs).isUnit_of_dvd' hz hg

-- Project 11 · P.M54101 · lines 148–168
omit [DecidableEq k] in
theorem degree_targetEquation_le (l : OnePoint k) (f g : k[X]) : (targetEquation l f g).natDegree ≤ pairDegree f g := by
  cases l with
  | infty => exact degree_first_le f g
  | coe v =>
    exact (Polynomial.natDegree_sub_le _ _).trans
      (max_le (degree_second_le f g) ((natDegree_C_mul_le _ _).trans (degree_first_le f g)))

theorem localScore_pullForm (a : ℕ) (b l : OnePoint k) {f g : k[X]} (h : IsCoprime f g) :
    localScore a b l (pullForm γ (pairDegree f g) f) (pullForm γ (pairDegree f g) g) = localScore a (γ • b) l f g := by
  rw [localScore, localScore, pairDegree_pullForm γ h, targetEquation_pullForm]
  by_cases h₀ : targetEquation l f g = 0
  · simp [pullForm_zero, h₀]
  · simp [pullForm_eq_zero γ (degree_targetEquation_le l f g), h₀, pointOrder_pullForm γ b (degree_targetEquation_le l f g) h₀]

theorem projectiveMap_pullForm {f g : k[X]} (h : IsCoprime f g) (s : OnePoint k) :
    projectiveMap (pullForm γ (pairDegree f g) f) (pullForm γ (pairDegree f g) g) s = projectiveMap f g (γ • s) := by
  obtain ⟨c, hc, value_scale⟩ := homValue_pullForm γ s
  rw [projectiveMap_homValue, projectiveMap_homValue, pairDegree_pullForm γ h, value_scale, value_scale, ratio_scale (pow_ne_zero _ hc)]

-- Project 11 · P.M54101 · lines 168–196
omit [DecidableEq k] in
theorem homValue_linear_combination (D : ℕ) (a b : k) (f g : k[X]) (s : OnePoint k) :
    homValue D (C a * g + C b * f) s = a * homValue D g s + b * homValue D f s := by
  simp only [homValue, homEval_add, homEval_C_mul, Algebra.algebraMap_self_apply]

omit [DecidableEq k] in
theorem degree_linear_combination_le (a b : k) (f g : k[X]) : (C a * g + C b * f).natDegree ≤ pairDegree f g :=
  natDegree_add_le_of_degree_le ((natDegree_C_mul_le _ _).trans (degree_second_le f g))
    ((natDegree_C_mul_le _ _).trans (degree_first_le f g))

omit [DecidableEq k] in
theorem pairDegree_postcompose {f g : k[X]} (h : IsCoprime f g) :
    pairDegree (C (γ 1 0) * g + C (γ 1 1) * f) (C (γ 0 0) * g + C (γ 0 1) * f) = pairDegree f g := by
  refine pairDegree_of_infty (degree_linear_combination_le _ _ f g) (degree_linear_combination_le _ _ f g) ?_
  rw [homValue_linear_combination, homValue_linear_combination]
  exact (matrix_pair_ne_zero γ (homValue_pair_ne_zero h _).symm).symm

omit [DecidableEq k] in
theorem isCoprime_postcompose {f g : k[X]} (h : IsCoprime f g) :
    IsCoprime (C (γ 1 0) * g + C (γ 1 1) * f) (C (γ 0 0) * g + C (γ 0 1) * f) := by
  obtain ⟨u, v, huv⟩ := h
  have hd : γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 ≠ 0 := by
    simpa [Matrix.det_fin_two] using γ.det_ne_zero
  obtain ⟨e, he⟩ := hd.isUnit.exists_right_inv
  have det_inv : (C (γ 0 0) * C (γ 1 1) - C (γ 0 1) * C (γ 1 0)) * C e = (1 : k[X]) := by
    rw [← C_mul, ← C_mul, ← C_sub, ← C_mul, he, C_1]
  exact ⟨C e * (C (γ 0 0) * u - C (γ 0 1) * v), C e * (C (γ 1 1) * v - C (γ 1 0) * u),
    by linear_combination huv + (u * f + v * g) * det_inv⟩

-- Project 11 · P.M54101 · lines 197–212
theorem targetEquation_postcompose (l : OnePoint k) (f g : k[X]) : ∃ c : k, c ≠ 0 ∧
    targetEquation (γ • l) (C (γ 1 0) * g + C (γ 1 1) * f) (C (γ 0 0) * g + C (γ 0 1) * f) = C c * targetEquation l f g := by
  obtain ⟨c, hc, transformed_factor⟩ := pullForm_nodeFactor γ l
  refine ⟨c, hc, ?_⟩
  have h := homEval_pullForm γ 1 (nodeFactor (γ • l)) g f
  rw [transformed_factor, homEval_C_mul, algebraMap_eq] at h
  rw [targetEquation_homEval, targetEquation_homEval, h]

theorem localScore_postcompose (a : ℕ) (b l : OnePoint k) {f g : k[X]} (h : IsCoprime f g) :
    localScore a b (γ • l) (C (γ 1 0) * g + C (γ 1 1) * f) (C (γ 0 0) * g + C (γ 0 1) * f) = localScore a b l f g := by
  obtain ⟨c, hc, hl⟩ := targetEquation_postcompose γ l f g
  by_cases h₀ : targetEquation l f g = 0 <;> simp [localScore, pairDegree_postcompose γ h, hl, pointOrder_C_mul b _ hc, hc, h₀]

theorem projectiveMap_postcompose {f g : k[X]} (h : IsCoprime f g) (s : OnePoint k) :
    projectiveMap (C (γ 1 0) * g + C (γ 1 1) * f) (C (γ 0 0) * g + C (γ 0 1) * f) s = γ • projectiveMap f g s := by
  rw [projectiveMap_homValue, projectiveMap_homValue, pairDegree_postcompose γ h, homValue_linear_combination, homValue_linear_combination, smul_ratio γ (homValue_pair_ne_zero h s)]

end RationalAbcReading.Preliminary.Exchange.ProjectiveScore.Homogeneous
