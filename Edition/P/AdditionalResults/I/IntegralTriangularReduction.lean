/- Reading edition
P.M20817 · Triangular reduction by induction on the dimension

The proof of ReducedDecompositionExists passes from g to g + 1 in four steps.
borderedMatrix a u v B (source line 25) is the matrix with corner a, first row u, first
column v and remaining block B.

1. Choose a unimodular U₀ for which the first diagonal entry y of U₀ᵀYU₀ is as small as
possible (lines 157–190). The minimum exists because xᵀYx ≥ m‖x‖² with m > 0 (lines
132–155), so only finitely many integer columns have a value below a given bound.

2. Let r be the rest of the first row and T the remaining block. Completing the square
leaves S = T − rᵀr/y, which is positive definite (lines 233–250). The induction hypothesis
gives a unimodular V with VᵀSV = N'ᵀD'N' (line 251).

3. Let W have first row (1, t), zeros below the 1 and block V, where t is an integer vector.
The first row of the new N is (1, n) with n = t + rV/y. Rounding −rV/y to the nearest
integers gives |nⱼ| ≤ 1/2 (lines 254–262). With D = (y, D') the block product is
(U₀W)ᵀY(U₀W) = NᵀDN (lines 271–296).

4. Compare y with the first entry d of D'. The second diagonal entry of NᵀDN is yn₁² + d.
Swapping the first two columns of U₀W moves it to the first place, so it is at least y by
the choice of U₀. Since n₁² ≤ 1/4, this gives 3y/4 ≤ d and hence y ≤ 2d (lines 321–336). The
later inequalities dᵢ ≤ 2dᵢ₊₁ come from the induction hypothesis.

For Y with rows (2, 1) and (1, 2) the smallest first entry is y = 2. With U₀ = 1, V = 1 and
t = 0 one finds n = 1/2 and d = 2 − 1/2 = 3/2.
-/

module

public import P.AdditionalResults.S.SiegelReductionAndSymplecticActions
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Topology.MetricSpace.ProperSpace
public import Mathlib.Analysis.Normed.Module.RCLike.Real
public import Mathlib.Topology.Order.Compact
public import Mathlib.Algebra.Order.Round
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Data.Set.Finite.Lemmas
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Fintype.Pi

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace PolynomialHeightBounds.levelReduction2

open Matrix

def borderedMatrix {R : Type*} {g : ℕ} (a : R) (u v : Fin g → R) (B : Matrix (Fin g) (Fin g) R) :
    Matrix (Fin (g + 1)) (Fin (g + 1)) R :=
  Matrix.of fun i j =>
    Fin.cases (motive := fun _ => R) (Fin.cases (motive := fun _ => R) a u j)
      (fun i' => Fin.cases (motive := fun _ => R) (v i') (B i') j) i

section Block

variable {R : Type*} {g : ℕ}

@[simp] theorem bordered_zero_zero (a : R) (u v : Fin g → R) (B : Matrix (Fin g) (Fin g) R) :
    borderedMatrix a u v B 0 0 = a := by simp [borderedMatrix]

@[simp] theorem bordered_zero_succ (a : R) (u v : Fin g → R) (B : Matrix (Fin g) (Fin g) R) (j : Fin g) :
    borderedMatrix a u v B 0 j.succ = u j := by simp [borderedMatrix]

@[simp] theorem bordered_succ_zero (a : R) (u v : Fin g → R) (B : Matrix (Fin g) (Fin g) R) (i : Fin g) :
    borderedMatrix a u v B i.succ 0 = v i := by simp [borderedMatrix]

@[simp] theorem bordered_succ_succ (a : R) (u v : Fin g → R) (B : Matrix (Fin g) (Fin g) R) (i j : Fin g) :
    borderedMatrix a u v B i.succ j.succ = B i j := by simp [borderedMatrix]

theorem matrix_ext_zero_succ {A B : Matrix (Fin (g + 1)) (Fin (g + 1)) R} (hCornerEq : A 0 0 = B 0 0)
    (h0s : ∀ j : Fin g, A 0 j.succ = B 0 j.succ) (hs0 : ∀ i : Fin g, A i.succ 0 = B i.succ 0)
    (hss : ∀ i j : Fin g, A i.succ j.succ = B i.succ j.succ) : A = B := by
  ext i j
  refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
  · exact hCornerEq
  · exact h0s j
  · exact hs0 i
  · exact hss i j

@[simp] theorem bordered_submatrix_succ (a : R) (u v : Fin g → R) (B : Matrix (Fin g) (Fin g) R) :
    (borderedMatrix a u v B).submatrix Fin.succ Fin.succ = B := by
  ext i j; simp

theorem transpose_bordered (a : R) (u v : Fin g → R) (B : Matrix (Fin g) (Fin g) R) :
    (borderedMatrix a u v B)ᵀ = borderedMatrix a v u Bᵀ := by
  apply matrix_ext_zero_succ <;> intros <;> simp

theorem blockMatrix_map2 {S : Type*} (f : R → S) (a : R) (u v : Fin g → R) (B : Matrix (Fin g) (Fin g) R) :
    (borderedMatrix a u v B).map f = borderedMatrix (f a) (fun j => f (u j)) (fun i => f (v i)) (B.map f) := by
  apply matrix_ext_zero_succ <;> intros <;> simp

theorem blockMatrix_mul2 [CommRing R] (a a' : R) (u v u' v' : Fin g → R) (B B' : Matrix (Fin g) (Fin g) R) :
    borderedMatrix a u v B * borderedMatrix a' u' v' B' =
      borderedMatrix (a * a' + u ⬝ᵥ v') (a • u' + u ᵥ* B') (a' • v + B *ᵥ v') (vecMulVec v u' + B * B') := by
  apply matrix_ext_zero_succ <;> intros <;>
    (simp [Matrix.mul_apply, Fin.sum_univ_succ, dotProduct, vecMul, mulVec, vecMulVec_apply]; try ring)

theorem det_bordered_zero_column [CommRing R] (a : R) (u : Fin g → R) (B : Matrix (Fin g) (Fin g) R) :
    (borderedMatrix a u 0 B).det = a * B.det := by
  rw [det_succ_column_zero, Fin.sum_univ_succ]
  simp [Fin.succAbove_zero]

theorem one_eq_bordered [CommRing R] : (1 : Matrix (Fin (g + 1)) (Fin (g + 1)) R) = borderedMatrix 1 0 0 1 := by
  apply matrix_ext_zero_succ
  · simp
  · intro j; simp [one_apply, (Fin.succ_ne_zero j).symm]
  · intro i; simp [one_apply, Fin.succ_ne_zero i]
  · intro i j; simp [one_apply]

theorem diagonal_cons_eq_bordered [CommRing R] (y : R) (d : Fin g → R) :
    diagonal (Fin.cons y d : Fin (g + 1) → R) = borderedMatrix y 0 0 (diagonal d) := by
  apply matrix_ext_zero_succ
  · simp
  · intro j; simp [(Fin.succ_ne_zero j).symm]
  · intro i; simp [Fin.succ_ne_zero i]
  · intro i j; simp [diagonal_apply]

end Block

theorem det_int_cast_real {n : ℕ} (U : Matrix (Fin n) (Fin n) ℤ) :
    (U.map ((↑) : ℤ → ℝ)).det = (U.det : ℝ) := by
  have h := RingHom.map_det (Int.castRingHom ℝ) U
  simpa [RingHom.mapMatrix_apply] using h.symm

theorem int_cast_real_mul {n : ℕ} (U W : Matrix (Fin n) (Fin n) ℤ) :
    (U * W).map ((↑) : ℤ → ℝ) = U.map ((↑) : ℤ → ℝ) * W.map ((↑) : ℤ → ℝ) := by
  ext i j; simp [Matrix.mul_apply]

theorem congr_mul2 {n : ℕ} (U W : Matrix (Fin n) (Fin n) ℤ) (Y : Matrix (Fin n) (Fin n) ℝ) :
    congr (U * W) Y = congr W (congr U Y) := by
  simp only [congr, int_cast_real_mul, transpose_mul, Matrix.mul_assoc]

theorem posDef_congr_of_isUnit_det {n : ℕ} {P Y : Matrix (Fin n) (Fin n) ℝ} (hP : IsUnit P.det) (hY : Y.PosDef) :
    (Pᵀ * Y * P).PosDef := by
  have hinj : Function.Injective P.mulVec :=
    mulVec_injective_iff_isUnit.mpr ((isUnit_iff_isUnit_det _).mpr hP)
  simpa [conjTranspose_eq_transpose_of_trivial] using hY.conjTranspose_mul_mul_same hinj

theorem posDef_integral_congr {n : ℕ} (U : Matrix (Fin n) (Fin n) ℤ) (hU : IsUnit U.det)
    {Y : Matrix (Fin n) (Fin n) ℝ} (hY : Y.PosDef) : (congr U Y).PosDef := by
  have hDetRealUnit : IsUnit (U.map ((↑) : ℤ → ℝ)).det := by
    rw [det_int_cast_real]; simpa using hU.map (Int.castRingHom ℝ)
  exact posDef_congr_of_isUnit_det hDetRealUnit hY

def quadraticForm2 {n : ℕ} (Y : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℤ) : ℝ :=
  (fun i => (x i : ℝ)) ⬝ᵥ Y *ᵥ (fun i => (x i : ℝ))

theorem congr_diag_eq_column_quadratic {n : ℕ} (U : Matrix (Fin n) (Fin n) ℤ) (Y : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) :
    congr U Y i i = quadraticForm2 Y (fun k => U k i) := by
  simp only [congr, quadraticForm2, Matrix.mul_apply, transpose_apply, map_apply, dotProduct, mulVec,
    Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring

theorem exists_pos_quadratic_lower_bound {n : ℕ} (Y : Matrix (Fin n) (Fin n) ℝ) (hY : Y.PosDef) :
    ∃ m : ℝ, 0 < m ∧ ∀ x : Fin n → ℝ, m * ‖x‖ ^ 2 ≤ x ⬝ᵥ Y *ᵥ x := by
  have hc : Continuous fun x : Fin n → ℝ => x ⬝ᵥ Y *ᵥ x :=
    continuous_id.dotProduct (continuous_const.matrix_mulVec continuous_id)
  rcases isEmpty_or_nonempty (Fin n) with hn | hn
  · exact ⟨1, one_pos, fun x => by simp [Subsingleton.elim x 0]⟩
  · obtain ⟨x0, hx0, hMinimal⟩ := (isCompact_sphere (0 : Fin n → ℝ) 1).exists_isMinOn
      (NormedSpace.sphere_nonempty.mpr zero_le_one) hc.continuousOn
    have hNormEqOne : ‖x0‖ = 1 := by simpa using hx0
    have hX0NeZero : x0 ≠ 0 := fun h => by simp [h] at hNormEqOne
    have hpos : 0 < x0 ⬝ᵥ Y *ᵥ x0 := by simpa using hY.dotProduct_mulVec_pos hX0NeZero
    refine ⟨_, hpos, fun x => ?_⟩
    rcases eq_or_ne x 0 with rfl | hx
    · simp
    have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx
    have hu : ‖x‖⁻¹ • x ∈ Metric.sphere (0 : Fin n → ℝ) 1 := by
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hnx.ne']
    have h1 := isMinOn_iff.mp hMinimal _ hu
    have key : (‖x‖⁻¹ • x) ⬝ᵥ Y *ᵥ (‖x‖⁻¹ • x) = ‖x‖⁻¹ ^ 2 * (x ⬝ᵥ Y *ᵥ x) := by
      simp [Matrix.mulVec_smul, smul_eq_mul]; ring
    simp only [key] at h1
    calc (x0 ⬝ᵥ Y *ᵥ x0) * ‖x‖ ^ 2 ≤ ‖x‖⁻¹ ^ 2 * (x ⬝ᵥ Y *ᵥ x) * ‖x‖ ^ 2 :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = x ⬝ᵥ Y *ᵥ x := by field_simp

theorem exists_minimal_first_diagonal {n : ℕ} (Y : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (hY : Y.PosDef) :
    ∃ U : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ, IsUnit U.det ∧
      ∀ U' : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ, IsUnit U'.det → congr U Y 0 0 ≤ congr U' Y 0 0 := by
  obtain ⟨m, hm, hmProp⟩ := exists_pos_quadratic_lower_bound Y hY
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = congr 1 Y 0 0 := ⟨_, rfl⟩
  obtain ⟨K, hK⟩ : ∃ K : ℤ, K = ⌈1 + B / m⌉ := ⟨_, rfl⟩
  let s : Set (Fin (n + 1) → ℤ) :=
    {x | (∃ U : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ, IsUnit U.det ∧ (fun k => U k 0) = x) ∧ quadraticForm2 Y x ≤ B}
  have hfin : s.Finite := by
    refine (Fintype.piFinset fun _ => Finset.Icc (-K) K).finite_toSet.subset ?_
    intro x hx
    rw [Finset.mem_coe, Fintype.mem_piFinset]
    intro i
    rw [Finset.mem_Icc]
    have h1 : m * ‖(fun k => (x k : ℝ))‖ ^ 2 ≤ B := le_trans (hmProp _) hx.2
    have h2 : |(x i : ℝ)| ≤ ‖(fun k => (x k : ℝ))‖ := by
      have := norm_le_pi_norm (fun k => (x k : ℝ)) i
      simpa [Real.norm_eq_abs] using this
    have h3 : ‖(fun k => (x k : ℝ))‖ ^ 2 ≤ B / m := by
      rw [le_div_iff₀ hm]; linarith
    have h4 : |(x i : ℝ)| ≤ 1 + B / m := by
      nlinarith [abs_nonneg (x i : ℝ), norm_nonneg (fun k => (x k : ℝ))]
    have h5 : |(x i : ℝ)| ≤ (K : ℝ) := by rw [hK]; exact h4.trans (Int.le_ceil _)
    have hAbsLeK : |x i| ≤ K := by exact_mod_cast h5
    exact abs_le.mp hAbsLeK
  have hsNonempty : s.Nonempty :=
    ⟨fun k => (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ) k 0, ⟨1, by simp, rfl⟩,
      by rw [hB, congr_diag_eq_column_quadratic]⟩
  obtain ⟨a, ⟨⟨U, hU, rfl⟩, haCond⟩, hMinSpec⟩ := Set.exists_min_image s (quadraticForm2 Y) hfin hsNonempty
  refine ⟨U, hU, fun U' hU' => ?_⟩
  rw [congr_diag_eq_column_quadratic, congr_diag_eq_column_quadratic]
  by_cases h : quadraticForm2 Y (fun k => U' k 0) ≤ B
  · exact hMinSpec _ ⟨⟨U', hU', rfl⟩, h⟩
  · linarith [not_le.mp h]

def TriangularReductionInDimension (g : ℕ) : Prop :=
  ∀ Y : Matrix (Fin g) (Fin g) ℝ, Y.PosDef →
    ∃ U : Matrix (Fin g) (Fin g) ℤ, IsUnit U.det ∧
      ∃ (N : Matrix (Fin g) (Fin g) ℝ) (d : Fin g → ℝ), (∀ i, N i i = 1) ∧ (∀ i j, j < i → N i j = 0) ∧
        (∀ i j, i < j → |N i j| ≤ 1 / 2) ∧ (∀ i, 0 < d i) ∧
        (∀ i j : Fin g, (i : ℕ) + 1 = j → d i ≤ 2 * d j) ∧ congr U Y = Nᵀ * diagonal d * N

theorem triangular_reduction_zero : TriangularReductionInDimension 0 := by
  intro Y _
  refine ⟨1, by simp, 1, 0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0,
    fun i => i.elim0, ?_⟩
  ext i; exact i.elim0

theorem first_diagonal_eq_weight {g : ℕ} (N : Matrix (Fin g) (Fin g) ℝ) (d : Fin g → ℝ) (hN1 : ∀ i, N i i = 1)
    (hN2 : ∀ i j, j < i → N i j = 0) (j : Fin g) (hj : (j : ℕ) = 0) :
    (Nᵀ * diagonal d * N) j j = d j := by
  rw [Matrix.mul_apply, Finset.sum_eq_single j]
  · simp [mul_diagonal, hN1]
  · intro k _ hk
    have hlt : j < k := by
      rw [Fin.lt_def, hj]
      exact Nat.pos_of_ne_zero fun h => hk (Fin.ext (h.trans hj.symm))
    simp [mul_diagonal, hN2 k j hlt]
  · simp

theorem triangular_reduction_succ (g : ℕ) (ih : TriangularReductionInDimension g) : TriangularReductionInDimension (g + 1) := by
  intro Y hY
  obtain ⟨matU, hU2, hMinimal⟩ := exists_minimal_first_diagonal Y hY
  obtain ⟨congrY, hCongrDef⟩ : ∃ congrY, congrY = congr matU Y := ⟨_, rfl⟩
  have hCongrPosDef : congrY.PosDef := by rw [hCongrDef]; exact posDef_integral_congr matU hU2 hY
  obtain ⟨y, hyDef⟩ : ∃ y, y = congrY 0 0 := ⟨_, rfl⟩
  obtain ⟨r, hrDef⟩ : ∃ r : Fin g → ℝ, r = fun j => congrY 0 j.succ := ⟨_, rfl⟩
  obtain ⟨T, hTDef⟩ : ∃ T, T = congrY.submatrix Fin.succ Fin.succ := ⟨_, rfl⟩
  have hy : 0 < y := by rw [hyDef]; exact hCongrPosDef.diag_pos
  have hsym : ∀ i j, congrY j i = congrY i j := fun i j => by simpa using hCongrPosDef.isHermitian.apply i j
  have hCongrEq : congrY = borderedMatrix y r r T := by
    apply matrix_ext_zero_succ
    · simp [hyDef]
    · intro j; simp [hrDef]
    · intro i; simp [hrDef, hsym 0 i.succ]
    · intro i j; simp [hTDef]
  obtain ⟨S, hSDef⟩ : ∃ S : Matrix (Fin g) (Fin g) ℝ, S = T - vecMulVec (y⁻¹ • r) r := ⟨_, rfl⟩
  have hcan : y • (y⁻¹ • r) = r := smul_inv_smul₀ hy.ne' r
  have hSchurCongr : (borderedMatrix 1 (-(y⁻¹ • r)) 0 1)ᵀ * congrY * borderedMatrix 1 (-(y⁻¹ • r)) 0 1 = borderedMatrix y 0 0 S := by
    rw [hCongrEq, transpose_bordered, blockMatrix_mul2, blockMatrix_mul2]
    have hz : y • -(y⁻¹ • r) + r = 0 := by rw [smul_neg, hcan, neg_add_cancel]
    congr 1
    · simp
    · simp [smul_neg, hcan]
    · simp [smul_neg, hcan]
    · rw [hSDef]
      simp only [transpose_one, one_mulVec, smul_neg, hcan,
        neg_add_cancel, Matrix.mul_one, Matrix.one_mul]
      ext i j; simp [vecMulVec_apply]; ring
  have hPosDef3 : (borderedMatrix y 0 0 S).PosDef := by
    rw [← hSchurCongr]
    refine posDef_congr_of_isUnit_det ?_ hCongrPosDef
    rw [det_bordered_zero_column, det_one, mul_one]; exact isUnit_one
  have hS : S.PosDef := by simpa using hPosDef3.submatrix (Fin.succ_injective g)
  obtain ⟨V, hV, N', d', hIhFst, hIhSnd, hIhThird, hIhFourth, hIhFifth, hIhLast⟩ := ih S hS
  obtain ⟨vReal, hVr⟩ : ∃ vReal, vReal = V.map ((↑) : ℤ → ℝ) := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w, w = r ᵥ* vReal := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t : Fin g → ℤ, t = fun j => round (-(y⁻¹ * w j)) := ⟨_, rfl⟩
  obtain ⟨tr, htrDef⟩ : ∃ tr : Fin g → ℝ, tr = fun j => (t j : ℝ) := ⟨_, rfl⟩
  obtain ⟨n, hnDef⟩ : ∃ n : Fin g → ℝ, n = tr + y⁻¹ • w := ⟨_, rfl⟩
  have hn : ∀ j, |n j| ≤ 1 / 2 := by
    intro j
    have h := abs_sub_round (-(y⁻¹ * w j))
    have he : n j = -(-(y⁻¹ * w j) - (round (-(y⁻¹ * w j)) : ℝ)) := by
      simp [hnDef, htrDef, ht]
    rw [he, abs_neg]; exact h
  obtain ⟨W, hW⟩ : ∃ W : Matrix (Fin (g + 1)) (Fin (g + 1)) ℤ, W = borderedMatrix 1 t 0 V := ⟨_, rfl⟩
  have hWDetUnit : IsUnit W.det := by rw [hW, det_bordered_zero_column, one_mul]; exact hV
  have hProdDetUnit : IsUnit (matU * W).det := by rw [det_mul]; exact hU2.mul hWDetUnit
  have hWr : W.map ((↑) : ℤ → ℝ) = borderedMatrix 1 tr 0 vReal := by
    rw [hW, hVr, htrDef]
    apply matrix_ext_zero_succ <;> intros <;> simp
  obtain ⟨N, hN⟩ : ∃ N : Matrix (Fin (g + 1)) (Fin (g + 1)) ℝ, N = borderedMatrix 1 n 0 N' := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d : Fin (g + 1) → ℝ, d = Fin.cons y d' := ⟨_, rfl⟩
  have hQ : N'ᵀ * diagonal d' * N' = vRealᵀ * T * vReal - vecMulVec (y⁻¹ • w) w := by
    rw [← hIhLast, congr, ← hVr, hSDef, Matrix.mul_sub, Matrix.sub_mul, mul_vecMulVec, vecMulVec_mul,
      mulVec_transpose, hw]
    congr 2
    ext j; simp [vecMul, dotProduct, Finset.mul_sum, mul_assoc]
  have hNDNBlockEq : Nᵀ * diagonal d * N = borderedMatrix y (y • n) (y • n) (vecMulVec (y • n) n + N'ᵀ * diagonal d' * N') := by
    rw [hN, hd, diagonal_cons_eq_bordered, transpose_bordered, blockMatrix_mul2, blockMatrix_mul2]
    congr 1
    · simp
    · simp
    · simp
    · ext i j; simp [vecMulVec_apply]
  have hCongrEq2 : congr (matU * W) Y = Nᵀ * diagonal d * N := by
    rw [congr_mul2, ← hCongrDef, hNDNBlockEq]
    change (W.map ((↑) : ℤ → ℝ))ᵀ * congrY * W.map ((↑) : ℤ → ℝ) = _
    rw [hWr, hCongrEq, transpose_bordered, blockMatrix_mul2, blockMatrix_mul2, hQ]
    have hSmulNEq : y • n = y • tr + w := by rw [hnDef, smul_add, smul_inv_smul₀ hy.ne']
    congr 1
    · simp
    · rw [hSmulNEq, hw]; simp
    · rw [hSmulNEq, hw]; simp [mulVec_transpose]
    · rw [Matrix.add_mul, vecMulVec_mul, mulVec_transpose, ← hw]
      ext i j
      simp [vecMulVec_apply, hnDef]
      field_simp
      ring
  refine ⟨matU * W, hProdDetUnit, N, d, ?_, ?_, ?_, ?_, ?_, hCongrEq2⟩
  · intro i
    refine Fin.cases ?_ (fun i => ?_) i
    · simp [hN]
    · simp [hN, hIhFst]
  · intro i j
    refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j <;> intro hij
    · exact absurd hij (lt_irrefl _)
    · exact absurd hij (Fin.not_lt_zero _)
    · simp [hN]
    · simp only [hN, bordered_succ_succ]; exact hIhSnd i j (Fin.succ_lt_succ_iff.mp hij)
  · intro i j
    refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j <;> intro hij
    · exact absurd hij (lt_irrefl _)
    · simp only [hN, bordered_zero_succ]; exact hn j
    · exact absurd hij (Fin.not_lt_zero _)
    · simp only [hN, bordered_succ_succ]; exact hIhThird i j (Fin.succ_lt_succ_iff.mp hij)
  · intro i
    refine Fin.cases ?_ (fun i => ?_) i
    · simpa [hd] using hy
    · simpa [hd] using hIhFourth i
  · intro i j
    refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j <;> intro hij
    · simp at hij
    · have hj : (j : ℕ) = 0 := by simp [Fin.val_succ] at hij; omega
      have hle : congr matU Y 0 0 ≤ congr (matU * W) Y j.succ j.succ := by
        have h := hMinimal ((matU * W).submatrix id (Equiv.swap 0 j.succ)) (by
          rw [det_permute']; exact IsUnit.mul (by simp) hProdDetUnit)
        rw [congr_diag_eq_column_quadratic, congr_diag_eq_column_quadratic]      at h
        rw [congr_diag_eq_column_quadratic, congr_diag_eq_column_quadratic]
        simpa [Matrix.submatrix_apply, Equiv.swap_apply_left] using h
      rw [← hCongrDef, ← hyDef, hCongrEq2, hNDNBlockEq, bordered_succ_succ, Matrix.add_apply, vecMulVec_apply,
        first_diagonal_eq_weight N' d' hIhFst hIhSnd j hj] at hle
      have hnj := hn j
      have hsq : n j * n j ≤ 1 / 4 := by
        have := abs_mul_abs_self (n j)
        nlinarith [abs_nonneg (n j)]
      have hLeJ2 := hIhFourth j
      simp only [hd, Fin.cons_zero, Fin.cons_succ, Pi.smul_apply, smul_eq_mul] at hle ⊢
      nlinarith [mul_le_mul_of_nonneg_left hsq hy.le]
    · simp [Fin.val_succ] at hij
    · simp only [hd, Fin.cons_succ]
      exact hIhFifth i j (by simpa [Fin.val_succ] using hij)

theorem integral_triangular_reduction : ReducedDecompositionExists := by
  intro g
  induction g with
  | zero => exact triangular_reduction_zero
  | succ g ih => exact triangular_reduction_succ g ih

end PolynomialHeightBounds.levelReduction2
