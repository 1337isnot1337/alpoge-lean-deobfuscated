/- Reading edition
P.M97943 · What do common short vectors say about two quadratic forms?

P and Q are positive definite in dimension at most t, and P[x] means xᵀ P x. Three results follow.
The constant is c = (t (ρ + 1) · 2 (2t (ρ + 1) + 1)^t)², called formComparisonBound t ρ.

1. Comparison (source lines 38–72 and 93–106). Let the rows of an integer matrix x with nonzero
determinant have P-value and Q-value at most ρ, and let Q[m] ≥ 1 for every nonzero integer vector
m. Then P[v] ≤ c Q[v] for every real v. Write v as a combination of the rows with coefficients
a i. The triangle inequality for √P gives √P[v] ≤ t √ρ max |a i|, which needs no lower bound for
P. In the other direction, small Q[v] must force small a i. This is the approximation argument
of P.M42181: a combination with a large coefficient and a small Q-value would produce a nonzero
integer vector with Q-value below 1. It gives |a i| ≤ 2 (2t (ρ + 1) + 1)^t √Q[v]. The bounds in
P.M42181 use natural numbers, so √ρ is replaced by ρ + 1 there (lines 28–32).

2. A unimodular matrix (lines 108–138). If such an x exists for P, some integer matrix g with
integer inverse has columns of P-value at most t²ρ. Let D = det x, and let M be the integer
vectors y for which y x is divisible by D. M contains D times each unit vector. By the first part
of P.M55537 it is spanned by vectors b i with entries at most |D| in absolute value. The columns
of g are b i x / D. They are combinations of the rows of x with coefficients in [−1, 1], hence the
bound t²ρ. They span all integer vectors: for an integer vector z, the vector z adj(x) lies in M,
since z adj(x) x = D z. Writing z adj(x) through the b i and dividing by D gives z.
For x with rows (1, 1) and (1, −1) we have D = −2, and M is spanned by (1, 1) and (0, 2). The
columns of g are (−1, 0) and (−1, 1).

3. Coordinates (lines 140–154). If P[m] ≥ 1 for nonzero integer m, and the columns of g and the
vector g z all have P-value at most ρ, with det g ≠ 0 and z integral, then |z i| ≤ c. This is the
coefficient bound applied to the columns of g.

P.M18693 uses the comparison, and P.M12575 uses all three.
-/

import P.AdditionalResults.B.BoundedIntegralMatrixActions
import P.AdditionalResults.S.SimultaneousApproximationAndCoordinates
import P.AdditionalResults.C.CosetWalkWordDecomposition

namespace IntegralMatrixReduction

open Matrix

variable {κ σ : Type} [Fintype κ] [DecidableEq κ] {A : σ → Matrix κ κ ℤ} {adj : σ → σ} {t ρ : ℕ}
  {P Q : Matrix κ κ ℝ}

open scoped MatrixOrder Matrix.Norms.L2Operator in
private theorem exists_isometry_of_posDef (hP : P.PosDef) : ∃ L : (κ → ℝ) →ₗ[ℝ] EuclideanSpace ℝ κ,
    Function.Injective L ∧ ∀ v, ‖L v‖ = √(quadForm2 P v) := by
  obtain ⟨U, hU, hS⟩ := CStarAlgebra.isStrictlyPositive_iff_eq_star_mul_self.1 hP.isStrictlyPositive
  rw [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] at hS
  refine ⟨(WithLp.linearEquiv 2 ℝ (κ → ℝ)).symm.toLinearMap ∘ₗ U.mulVecLin,
    (WithLp.linearEquiv 2 ℝ (κ → ℝ)).symm.injective.comp (mulVec_injective_iff_isUnit.2 hU), fun v => ?_⟩
  rw [EuclideanSpace.norm_eq, quadForm2, hS, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
  simp [dotProduct, sq]

omit [DecidableEq κ] in
private theorem map_vec_mul_eq_sum_rows (L : (κ → ℝ) →ₗ[ℝ] EuclideanSpace ℝ κ) (a : κ → ℝ) (x : Matrix κ κ ℤ) :
    L (a ᵥ* x.map (↑)) = ∑ i, a i • L ((↑) ∘ x i) := by
  rw [vecMul_eq_sum, map_sum]
  exact Finset.sum_congr rfl fun i _ => map_smul L _ _

private theorem sqrt_le_nat_add_one {y : ℝ} (h : y ≤ ρ) : √y ≤ (ρ + 1 : ℕ) := by
  refine Real.sqrt_le_iff.2 ⟨by positivity, h.trans ?_⟩
  have : (0 : ℝ) ≤ ρ := by positivity
  push_cast
  nlinarith

private theorem is_unit_real_cast_of_det_ne_zero {x : Matrix κ κ ℤ} (hx : x.det ≠ 0) : IsUnit (x.map ((↑) : ℤ → ℝ)) := by
  rw [isUnit_iff_isUnit_det, isUnit_iff_ne_zero, ← Int.cast_det]
  exact_mod_cast hx

private theorem value_vec_mul_le_of_bounded_coeffs (ht : Fintype.card κ ≤ t) (hP : P.PosDef) {x : Matrix κ κ ℤ}
    (h : ∀ i, quadForm2 P ((↑) ∘ x i) ≤ ρ) {a : κ → ℝ} {c : ℝ} (hc : 0 ≤ c) (ha : ∀ i, |a i| ≤ c) :
    quadForm2 P (a ᵥ* x.map (↑)) ≤ t * t * ρ * c ^ 2 := by
  obtain ⟨L, -, hL⟩ := exists_isometry_of_posDef hP
  refine ((Real.sqrt_le_left (y := t * √ρ * c) (by positivity)).1 ?_).trans_eq
    (by rw [mul_pow, mul_pow, Real.sq_sqrt ρ.cast_nonneg, sq])
  rw [← hL, map_vec_mul_eq_sum_rows]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ (c * √ρ) fun i _ => ?_).trans ?_)
  · rw [norm_smul, hL]
    exact mul_le_mul (ha i) (Real.sqrt_le_sqrt (h i)) (Real.sqrt_nonneg _) hc
  · have : (Fintype.card κ : ℝ) ≤ t := by exact_mod_cast ht
    rw [nsmul_eq_mul, Finset.card_univ, mul_assoc, mul_comm c]
    gcongr

private theorem abs_coeff_le_mul_sqrt_value (ht : Fintype.card κ ≤ t) (hQ : Q.PosDef)
    (sep : ∀ m : κ → ℤ, m ≠ 0 → 1 ≤ quadForm2 Q ((↑) ∘ m)) {x : Matrix κ κ ℤ} (hx : x.det ≠ 0)
    (k : ∀ i, quadForm2 Q ((↑) ∘ x i) ≤ ρ) (a : κ → ℝ) (i : κ) :
    |a i| ≤ (2 * (2 * t * (ρ + 1) + 1) ^ t : ℕ) * √(quadForm2 Q (a ᵥ* x.map (↑))) := by
  obtain ⟨L, inj, hL⟩ := exists_isometry_of_posDef hQ
  let ι : (κ → ℤ) →+ EuclideanSpace ℝ κ := AddMonoidHom.mk' (fun m => L ((↑) ∘ m)) fun m m' => by
    rw [← map_add]
    congr 1
    ext j
    simp
  have hs : Independence4.ShortSpanningFamily ι x (ρ + 1) :=
    { independent := (linearIndependent_rows_iff_isUnit.2 (is_unit_real_cast_of_det_ne_zero hx)).map' L (LinearMap.ker_eq_bot.2 inj)
      hSpan35 := fun m => by
        obtain ⟨b, hb⟩ := vecMul_surjective_iff_isUnit.2 (is_unit_real_cast_of_det_ne_zero hx) ((↑) ∘ m)
        refine (Submodule.mem_span_range_iff_exists_fun ℝ).2 ⟨b, ?_⟩
        exact (map_vec_mul_eq_sum_rows L b x).symm.trans (congrArg L hb)
      short := fun j => (hL _).trans_le (sqrt_le_nat_add_one (k j)) }
  have := hs.abs_coeff_le_mul_norm_sum (K := (2 * t * (ρ + 1) + 1) ^ t) (fun m hm => (Real.one_le_sqrt.2 (sep m hm)).trans_eq (hL _).symm)
    ((Nat.pow_le_pow_left (by gcongr) _).trans (Nat.pow_le_pow_right (by omega) ht)) a i
  rw [← hL, map_vec_mul_eq_sum_rows, Nat.cast_mul]
  exact this

private theorem exists_bounded_basis_of_scaled_units {D : ℕ} (hD : D ≠ 0) (M : Submodule ℤ (κ → ℤ))
    (h : ∀ i, Pi.single i (D : ℤ) ∈ M) :
    ∃ b : Matrix κ κ ℤ, (∀ i j, (b i j).natAbs ≤ D) ∧ (∀ i, b i ∈ M) ∧ ∀ y ∈ M, ∃ c, c ᵥ* b = y := by
  let e := Fintype.equivFin κ
  let φ := LinearEquiv.funCongrLeft ℤ ℤ e
  obtain ⟨b, hb, sp⟩ := Computable2.exists_bounded_spanning_family _ D hD (M.comap φ.toLinearMap) fun i => by
    convert h (e.symm i) using 1
    refine Iff.of_eq (congrArg (· ∈ M) (funext fun j => ?_))
    simp [φ, Pi.single_apply, Equiv.eq_symm_apply]
  refine ⟨of fun i => φ (b (e i)), fun i j => hb _ _, fun i => ?_, fun y hy => ?_⟩
  · exact (sp ▸ Submodule.subset_span ⟨e i, rfl⟩ : b (e i) ∈ M.comap φ.toLinearMap)
  · have : φ.symm y ∈ Submodule.span ℤ (Set.range b) := by
      rw [sp]
      simpa using hy
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).1 this
    refine ⟨c ∘ e, ?_⟩
    rw [← φ.apply_symm_apply y, ← hc, map_sum, vecMul_eq_sum, ← e.sum_comp]
    exact Finset.sum_congr rfl fun i _ => (map_smul φ _ _).symm

theorem form_le_of_common_short_rows (ht : Fintype.card κ ≤ t) (hP : P.PosDef) (hQ : Q.PosDef)
    (sep : ∀ m : κ → ℤ, m ≠ 0 → 1 ≤ quadForm2 Q ((↑) ∘ m)) {x : Matrix κ κ ℤ} (hx : x.det ≠ 0)
    (h : ∀ i, quadForm2 P ((↑) ∘ x i) ≤ ρ) (k : ∀ i, quadForm2 Q ((↑) ∘ x i) ≤ ρ) : FormLeMul (formComparisonBound t ρ) P Q := by
  intro v
  obtain ⟨a, rfl⟩ := vecMul_surjective_iff_isUnit.2 (is_unit_real_cast_of_det_ne_zero hx) v
  have h0 : 0 ≤ quadForm2 Q (a ᵥ* x.map (↑)) := by
    simpa [quadForm2] using hQ.posSemidef.dotProduct_mulVec_nonneg (a ᵥ* x.map (↑))
  refine (value_vec_mul_le_of_bounded_coeffs ht hP h (by positivity) (abs_coeff_le_mul_sqrt_value ht hQ sep hx k a)).trans ?_
  rw [mul_pow, Real.sq_sqrt h0, ← mul_assoc, formComparisonBound]
  refine mul_le_mul_of_nonneg_right ?_ h0
  norm_cast
  rw [mul_pow (t * _), mul_pow t, sq t]
  gcongr
  nlinarith

theorem exists_unimodular_short_basis (ht : Fintype.card κ ≤ t) (hP : P.PosDef) (h : HasShortBasis ρ P) :
    ∃ g : Matrix κ κ ℤ, IsUnit g ∧ ∀ i, quadForm2 P ((↑) ∘ gᵀ i) ≤ (t * t * ρ : ℕ) := by
  obtain ⟨x, hx, h⟩ := h
  let M : Submodule ℤ (κ → ℤ) := (LinearMap.range (LinearMap.lsmul ℤ (κ → ℤ) x.det)).comap x.vecMulLinear
  have mem (y) : y ∈ M ↔ ∃ z : κ → ℤ, x.det • z = y ᵥ* x := by simp [M]
  obtain ⟨b, hb, hbProp, sp⟩ := exists_bounded_basis_of_scaled_units (Int.natAbs_ne_zero.2 hx) M fun i => by
    refine (mem _).2 ⟨x.det.sign • x i, ?_⟩
    rw [single_vecMul, smul_smul, Int.mul_sign_self]
    rfl
  choose G hG using fun i => (mem _).1 (hbProp i)
  have hR : (x.det : ℝ) ≠ 0 := by exact_mod_cast hx
  refine ⟨(of G)ᵀ, (isUnit_transpose _).2 (vecMul_surjective_iff_isUnit.1 fun z => ?_), fun i => ?_⟩
  · obtain ⟨c, hc⟩ := sp (z ᵥ* x.adjugate) ((mem _).2 ⟨z, by simp [adjugate_mul]⟩)
    refine ⟨c, smul_right_injective _ hx ?_⟩
    have e : x.det • of G = b * x := by
      ext i j
      exact congrFun (hG i) j
    simp only [← vecMul_smul, e, ← vecMul_vecMul, hc]
    simp [adjugate_mul]
  · have e : ((↑) ∘ (of G)ᵀᵀ i : κ → ℝ) = (fun j => (b i j : ℝ) / x.det) ᵥ* x.map (↑) := by
      ext j
      have := congrArg ((↑) : ℤ → ℝ) (congrFun (hG i) j)
      simp only [Pi.smul_apply, smul_eq_mul, vecMul, dotProduct, Int.cast_mul, Int.cast_sum] at this
      simp only [vecMul, dotProduct, map_apply, div_mul_eq_mul_div, ← Finset.sum_div, ← this]
      simp [hR]
    rw [e]
    refine (value_vec_mul_le_of_bounded_coeffs ht hP h one_pos.le fun j => ?_).trans_eq (by push_cast; ring)
    rw [abs_div, div_le_one (abs_pos.2 hR)]
    have := hb i j
    zify at this
    exact_mod_cast this

theorem nat_abs_coord_le_of_short_mul_vec (ht : Fintype.card κ ≤ t) (hP : P.PosDef)
    (sep : ∀ m : κ → ℤ, m ≠ 0 → 1 ≤ quadForm2 P ((↑) ∘ m)) {g : Matrix κ κ ℤ} {z : κ → ℤ} (hg : g.det ≠ 0)
    (h : ∀ i, quadForm2 P ((↑) ∘ gᵀ i) ≤ ρ) (hz : quadForm2 P ((↑) ∘ (g *ᵥ z)) ≤ ρ) (i : κ) :
    (z i).natAbs ≤ formComparisonBound t ρ := by
  have h1 := abs_coeff_le_mul_sqrt_value ht hP sep (x := gᵀ) (by rwa [det_transpose]) h ((↑) ∘ z) i
  have e : ((↑) ∘ z) ᵥ* gᵀ.map ((↑) : ℤ → ℝ) = (↑) ∘ (g *ᵥ z) := by
    ext j
    simp [vecMul, mulVec, dotProduct, mul_comm]
  rw [e] at h1
  have h2 := h1.trans (mul_le_mul_of_nonneg_left (sqrt_le_nat_add_one hz) (by positivity))
  rw [Function.comp_apply, ← Int.cast_abs, ← Nat.cast_natAbs] at h2
  have t0 : 0 < t := (Fintype.card_pos_iff.2 ⟨i⟩).trans_le ht
  refine le_trans (by exact_mod_cast h2) (le_trans ?_ (Nat.le_self_pow two_ne_zero _))
  rw [mul_assoc t, mul_comm (ρ + 1)]
  exact Nat.le_mul_of_pos_left _ t0

end IntegralMatrixReduction
