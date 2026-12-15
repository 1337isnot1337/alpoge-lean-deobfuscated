/- Reading edition
Combines real span facts, trace orthogonality for perfect subalgebras, and an elementary
power inequality to bound the lattice index of a normal perfect subalgebra polynomially in
the ambient index.
-/

import P.Siegel.R.ReductionAndMetricComparisonStatements
import P.Siegel.K.KillingFormProjectionBounds

set_option autoImplicit false
noncomputable section
namespace Siegel2
open Matrix
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

namespace LatticeIndexProof
variable {g : ℕ}

open scoped MatrixOrder in
theorem exists_transpose_mul_eq_of_posDef {n : Type} [Fintype n] [DecidableEq n] (Q : Matrix n n ℝ) (hQ : Q.PosDef) :
    ∃ P : Matrix n n ℝ, Pᵀ * P = Q := by
  obtain ⟨P, hP⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.1 hQ.posSemidef.nonneg
  exact ⟨P, by rw [hP, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]⟩

theorem toR_mul7 (A B : MatrixFamily g ℚ) : toR (A * B) = toR A * toR B := Matrix.map_mul (f := Rat.castHom ℝ)
theorem toR_sub3 (A B : MatrixFamily g ℚ) : toR (A - B) = toR A - toR B := by ext i j; simp [toR]
theorem toR_add (A B : MatrixFamily g ℚ) : toR (A + B) = toR A + toR B := by ext i j; simp [toR]
theorem toR_smul (a : ℚ) (A : MatrixFamily g ℚ) : toR (a • A) = (a : ℝ) • toR A := by ext i j; simp [toR]
theorem toR_zero : toR (0 : MatrixFamily g ℚ) = 0 := by ext i j; simp [toR]
theorem toR_intCast (A : MatrixFamily g ℤ) : toR (intToRat A) = A.map (Int.castRingHom ℝ) := by ext i j; simp [toR, intToRat]
theorem trace_to_real2 (A : MatrixFamily g ℚ) : (toR A).trace = (A.trace : ℚ) :=
  (AddMonoidHom.map_trace (Rat.castHom ℝ) A).symm
theorem to_real_mem_realSpan {𝔩 : Lie g} {A : MatrixFamily g ℚ} (h : A ∈ 𝔩) : toR A ∈ project2 𝔩 := Submodule.subset_span ⟨A, h, rfl⟩

theorem realSpan_le {𝔩 : Lie g} (W : Submodule ℝ (MatrixFamily g ℝ)) (h : ∀ A ∈ 𝔩, toR A ∈ W) : project2 𝔩 ≤ W :=
  Submodule.span_le.2 (by rintro _ ⟨A, hA, rfl⟩; exact h A hA)

theorem realSpan_isInfSymplectic {𝔩 : Lie g} (h : IsSymplecticLieSubalgebra 𝔩) : ∀ Y ∈ project2 𝔩, IsInfinitesimallySymplectic Y := by
  intro Y hY
  induction hY using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨A, hA, rfl⟩ := hx
    have h1 := congrArg toR (h A hA)
    have hJCast : toR (J (Fin g) ℚ) = J (Fin g) ℝ := by
      ext i j
      rcases i with i | i <;> rcases j with j | j <;> simp [toR, J, Matrix.one_apply, apply_ite]
    rw [toR_add, toR_mul7, toR_mul7, hJCast, toR_zero] at h1
    exact h1
  | zero => simp [IsInfinitesimallySymplectic]
  | add x y _ _ hx hy =>
    unfold IsInfinitesimallySymplectic at *
    rw [Matrix.transpose_add, Matrix.add_mul, Matrix.mul_add, add_add_add_comm, hx, hy, add_zero]
  | smul a x _ hx =>
    unfold IsInfinitesimallySymplectic at *
    rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, ← smul_add, hx, smul_zero]

theorem commutator_mem_of_le_normalizer {𝔥 𝔫 : Lie g} (h : 𝔥 ≤ 𝔫.normalizer) : ∀ a ∈ project2 𝔥, ∀ z ∈ project2 𝔫, a * z - z * a ∈ project2 𝔫 := by
  intro a ha z hz
  refine realSpan_le ((project2 𝔫).comap (LinearMap.mulRight ℝ z - LinearMap.mulLeft ℝ z)) (fun A hA => ?_) ha
  refine realSpan_le ((project2 𝔫).comap (LinearMap.mulLeft ℝ (toR A) - LinearMap.mulRight ℝ (toR A)))
    (fun B hB => ?_) hz
  change toR A * toR B - toR B * toR A ∈ project2 𝔫
  rw [← toR_mul7, ← toR_mul7, ← toR_sub3]
  exact to_real_mem_realSpan ((LieSubalgebra.mem_normalizer_iff _ A).1 (h hA) B hB)

theorem trace_orth_of_perfect {𝔫 : Lie g}
    (h : ∀ A ∈ 𝔫, A ∈ Submodule.span ℚ {C | ∃ A ∈ 𝔫, ∃ B ∈ 𝔫, C = A * B - B * A}) (y : MatrixFamily g ℝ)
    (hy : ∀ z ∈ project2 𝔫, ∀ z' ∈ project2 𝔫, (y * (z * z' - z' * z)).trace = 0) : ∀ w ∈ project2 𝔫, (y * w).trace = 0 := by
  intro w hw
  refine realSpan_le (LinearMap.ker (Matrix.traceLinearMap _ ℝ ℝ ∘ₗ LinearMap.mulLeft ℝ y)) (fun A hA => ?_) hw
  change (y * toR A).trace = 0
  have hA' := h A hA
  clear hA
  induction hA' using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨A, hA, B, hB, rfl⟩ := hx
    rw [toR_sub3, toR_mul7, toR_mul7]
    exact hy _ (to_real_mem_realSpan hA) _ (to_real_mem_realSpan hB)
  | zero => rw [toR_zero, Matrix.mul_zero, Matrix.trace_zero]
  | add x z _ _ hx hz => rw [toR_add, Matrix.mul_add, Matrix.trace_add, hx, hz, add_zero]
  | smul a x _ hx => rw [toR_smul, Matrix.mul_smul, Matrix.trace_smul, hx, smul_zero]

theorem bound (m N : ℕ) : (2 * ((4 * m + 1) * N ^ 2)) ^ m ≤ (N + 2) ^ ((8 * m + 4) * m) := by
  rw [pow_mul]
  refine Nat.pow_le_pow_left ?_ m
  have h1 : 8 * m + 2 ≤ (N + 2) ^ (8 * m + 2) :=
    Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (Nat.le_add_left 2 N) _)
  have h2 : N ^ 2 ≤ (N + 2) ^ 2 := Nat.pow_le_pow_left (Nat.le_add_right N 2) _
  calc 2 * ((4 * m + 1) * N ^ 2) = (8 * m + 2) * N ^ 2 := by ring
    _ ≤ (N + 2) ^ (8 * m + 2) * (N + 2) ^ 2 := Nat.mul_le_mul h1 h2
    _ = (N + 2) ^ (8 * m + 4) := by rw [← pow_add]

end LatticeIndexProof

open LatticeIndexProof in
theorem lattice_index_bound (h1 : coefficientNorm2) (h3 : hCoordBounds) (h5 : SpecialLieStructure) : LatticeIndexBound := by
  intro g
  refine ⟨(8 * Fintype.card (SymplecticIndex g × SymplecticIndex g) + 4) * Fintype.card (SymplecticIndex g × SymplecticIndex g), ?_⟩
  intro 𝔥 𝔫 τ N hSubalgebra hNe hle hBlockCompatibility hTauCond hN
  obtain ⟨hcc, -, hQ, hDetAux, -⟩ := (h1 g).1 τ hSubalgebra.1
  obtain ⟨P, hP⟩ := exists_transpose_mul_eq_of_posDef _ hQ
  have hDetPUnit : IsUnit P.det := by
    rw [← hP, Matrix.det_mul] at hDetAux
    exact IsUnit.of_mul_eq_one_right _ hDetAux
  obtain ⟨st, b, I, hst⟩ := exists_positiveInvolution_of_invertible P P⁻¹ (Matrix.mul_nonsing_inv P hDetPUnit) (Matrix.nonsing_inv_mul P hDetPUnit)
  rw [hP] at hst
  have hstab : ∀ 𝔩 : Lie g, TorsionMatrixCompatibility 𝔩 τ → ∀ x ∈ project2 𝔩, st x ∈ project2 𝔩 := by
    intro 𝔩 hLieCond x hx
    have hTransposeMulJ : xᵀ * J (Fin g) ℝ = -(J (Fin g) ℝ * x) := eq_neg_of_add_eq_zero_left (realSpan_isInfSymplectic hLieCond.2.1 x hx)
    have e : extendModuli τ * st x = extendModuli τ * (hcLe2 τ * x * hcLe2 τ) := by
      rw [hst, extendModuli, Matrix.mul_neg, ← Matrix.mul_assoc, hTransposeMulJ, Matrix.neg_mul, Matrix.neg_mul, neg_neg,
        Matrix.mul_assoc (hcLe2 τ) x, Matrix.mul_assoc _ (hcLe2 τ), ← Matrix.mul_assoc (hcLe2 τ) (hcLe2 τ), hcc,
        Matrix.neg_mul, Matrix.one_mul, Matrix.mul_neg, neg_neg, Matrix.mul_assoc]
    rw [hQ.isUnit.mul_left_cancel e]
    exact (h5 g 𝔩 τ hLieCond).1 x hx
  obtain ⟨-, -, -, hWitness, -, hpr⟩ := h5 g 𝔥 τ hSubalgebra
  obtain ⟨-, -, ⟨N₀, hN₀⟩, hv₀, -, hBaseSpec⟩ := h5 g 𝔫 τ hNe
  obtain ⟨v, hWitness⟩ := (hWitness N).1 hN
  obtain ⟨v₀, hv₀⟩ := (hv₀ N₀).1 hN₀
  obtain ⟨e1, e2, hVectorCond, -⟩ := hpr N v hWitness
  obtain ⟨p1, p2, hBaseVectorCond, -⟩ := hBaseSpec N₀ v₀ hv₀
  have he : IsScaledProjection (project2 𝔥) N (v.map (Int.castRingHom ℝ)) := ⟨e1, e2, hVectorCond⟩
  have hp₀ : IsScaledProjection (project2 𝔫) N₀ (v₀.map (Int.castRingHom ℝ)) := ⟨p1, p2, hBaseVectorCond⟩
  have hCastNZeroNeZero : (N₀ : ℝ) ≠ 0 := by exact_mod_cast hN₀.1.ne'
  have hp : IsScaledProjection (project2 𝔫) 1 ((N₀ : ℝ)⁻¹ • v₀.map (Int.castRingHom ℝ)) := by
    refine ⟨fun x => ?_, fun x hx => ?_, fun x y => ?_⟩
    · rw [tensorMatrixAction_smul]; exact Submodule.smul_mem _ _ (hp₀.mem x)
    · rw [tensorMatrixAction_smul, hp₀.id x hx, smul_smul, inv_mul_cancel₀ hCastNZeroNeZero]
    · rw [tensorMatrixAction_smul, tensorMatrixAction_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_smul, hp₀.sym]
  obtain ⟨D, hD, hDenBound, hB⟩ := I.den hN.1 he hp (hstab 𝔥 hSubalgebra) (hstab 𝔫 hNe)
    (realSpan_le _ fun A hA => to_real_mem_realSpan (hle hA)) (commutator_mem_of_le_normalizer hBlockCompatibility) (trace_orth_of_perfect hTauCond)
  refine ⟨D, hDenBound.trans (bound _ N), hD, fun A => ?_⟩
  obtain ⟨B, hB1, hBAction⟩ := hB A
  refine ⟨B, (((h3 g).2.2 𝔫).2.1 _).1 (by rwa [toR_intCast]), fun Y hY => ?_⟩
  have h := hBAction _ (to_real_mem_realSpan hY)
  rw [← toR_intCast, ← toR_intCast, ← Rat.cast_natCast, ← toR_smul, ← toR_sub3, ← toR_mul7, trace_to_real2] at h
  exact_mod_cast h

end Siegel2
