/- Reading edition
Shows that applying a ℚ-linear functional ℝ → ℚ entrywise preserves invariance properties
of matrices under arithmetic group conjugation, via compatibility of the projection with
rational matrix products.
-/

import Mathlib
import P.Siegel.A.AtypicalAnalyticFrameworkAssembly
set_option autoImplicit false
noncomputable section
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

namespace Siegel2.AnalyticUniformization

private lemma map_linear_mul_rat_right {g : ℕ} (l : ℝ →ₗ[ℚ] ℚ) (M : MatrixFamily g ℝ) (N : MatrixFamily g ℚ) :
    (M * N.map (Rat.cast : ℚ → ℝ)).map l = M.map l * N := by
  ext i j
  simp only [Matrix.map_apply, Matrix.mul_apply, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [mul_comm, ← Rat.smul_def, map_smul, smul_eq_mul, mul_comm]

private lemma map_linear_rat_mul_left {g : ℕ} (l : ℝ →ₗ[ℚ] ℚ) (N : MatrixFamily g ℚ) (M : MatrixFamily g ℝ) :
    (N.map (Rat.cast : ℚ → ℝ) * M).map l = N * M.map l := by
  ext i j
  simp only [Matrix.map_apply, Matrix.mul_apply, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Rat.smul_def, map_smul, smul_eq_mul]

private lemma map_linear_smul_rat {g : ℕ} (l : ℝ →ₗ[ℚ] ℚ) (r : ℝ) (N : MatrixFamily g ℚ) :
    (r • N.map (Rat.cast : ℚ → ℝ)).map l = l r • N := by
  ext i j
  simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul]
  rw [mul_comm, ← Rat.smul_def, map_smul, smul_eq_mul, mul_comm]

private lemma castMatrix_real_eq_rat {g : ℕ} (γ : SubFamily g) :
    repMatrix ℝ γ = (repMatrix ℚ γ).map (Rat.cast : ℚ → ℝ) := by
  ext i j
  simp [repMatrix]

private lemma conj_real_eq_rat {g : ℕ} (γ : SubFamily g) (b : MatrixFamily g ℚ) :
    conjAction3 ℝ γ (b.map (Rat.cast : ℚ → ℝ)) = (conjAction3 ℚ γ b).map (Rat.cast : ℚ → ℝ) := by
  have h : ∀ X Y : MatrixFamily g ℚ, (X * Y).map (Rat.cast : ℚ → ℝ) =
      X.map (Rat.cast : ℚ → ℝ) * Y.map (Rat.cast : ℚ → ℝ) :=
    fun X Y => Matrix.map_mul (f := Rat.castHom ℝ)
  rw [conjAction3, conjAction3, castMatrix_real_eq_rat, castMatrix_real_eq_rat, h, h]

private lemma conj_sub_real_eq_rat {g : ℕ} (γ : SubFamily g) (b : MatrixFamily g ℚ) :
    conjAction3 ℝ γ (b.map (Rat.cast : ℚ → ℝ)) - b.map (Rat.cast : ℚ → ℝ) =
      (conjAction3 ℚ γ b - b).map (Rat.cast : ℚ → ℝ) := by
  rw [conj_real_eq_rat]
  ext i j
  simp

private lemma conj_one {g : ℕ} (R : Type) [CommRing R] (γ : SubFamily g) : conjAction3 R γ 1 = 1 := by
  have h : ∀ X Y : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ,
      (X * Y).map (Int.cast : ℤ → R) = X.map (Int.cast : ℤ → R) * Y.map (Int.cast : ℤ → R) :=
    fun X Y => Matrix.map_mul (f := Int.castRingHom R)
  have hγ : γ.1 * (γ⁻¹).1 = 1 := congrArg Subtype.val (mul_inv_cancel γ)
  rw [conjAction3, Matrix.mul_one, repMatrix, repMatrix, ← h, hγ]
  ext i j
  simp [Matrix.one_apply]

private lemma J_real_eq_rat (g : ℕ) :
    Matrix.J (Fin g) ℝ = (Matrix.J (Fin g) ℚ).map (Rat.cast : ℚ → ℝ) := by
  ext i j
  rcases i with i | i <;> rcases j with j | j <;>
    simp [Matrix.J, Matrix.one_apply, apply_ite]

theorem rational_projection_preserves_invariance : MultiplicityBound := by
  intro g Γ a l
  refine ⟨fun ⟨s, c, hs, h⟩ => ⟨s, fun γ => l (c γ), hs, fun b => ?_⟩, fun ha => ?_⟩
  ·
    have hsum : (∑ γ ∈ s, c γ) • (1 : MatrixFamily g ℝ) = 0 := by
      have h1 := h 1
      simp only [Matrix.mul_one, Matrix.one_mul, sub_self, conj_one] at h1
      rw [Finset.sum_smul, ← h1]
    have key : ∀ B : MatrixFamily g ℝ, a * B - B * a = ∑ γ ∈ s, c γ • (conjAction3 ℝ γ B - B) := by
      intro B
      have hB : ∑ γ ∈ s, c γ • B = 0 := by
        rw [← Finset.sum_smul, ← Matrix.mul_one B, ← Matrix.mul_smul, hsum, Matrix.mul_zero]
      simp only [smul_sub, Finset.sum_sub_distrib, hB, sub_zero]
      exact h B
    have hb := congrArg (fun M : MatrixFamily g ℝ => M.map l) (key (b.map (Rat.cast : ℚ → ℝ)))
    simp only [conj_sub_real_eq_rat] at hb
    have hMapEq12 : ∀ M N : MatrixFamily g ℝ, (M - N).map l = M.map l - N.map l := fun M N => by
      ext i j; simp
    have hMapSum : ∀ F : SubFamily g → MatrixFamily g ℝ, (∑ γ ∈ s, F γ).map l = ∑ γ ∈ s, (F γ).map l :=
      fun F => by ext i j; simp [Matrix.sum_apply]
    rw [hMapEq12, map_linear_mul_rat_right, map_linear_rat_mul_left, hMapSum] at hb
    simp only [map_linear_smul_rat] at hb
    have hRatCastId : ∀ M : MatrixFamily g ℚ, M.map (Rat.cast : ℚ → ℚ) = M := fun M => by ext i j; simp
    simpa [hRatCastId] using hb
  ·
    unfold IsSymplecticLieSubalgebra at ha ⊢
    have h0 := congrArg (fun M : MatrixFamily g ℝ => M.map l) ha
    rw [J_real_eq_rat] at h0
    have hMapEq12 : ∀ M N : MatrixFamily g ℝ, (M + N).map l = M.map l + N.map l := fun M N => by
      ext i j; simp
    rw [hMapEq12, map_linear_mul_rat_right, map_linear_rat_mul_left, Matrix.transpose_map] at h0
    rw [h0]
    exact Matrix.map_zero _ (map_zero l)

end Siegel2.AnalyticUniformization
