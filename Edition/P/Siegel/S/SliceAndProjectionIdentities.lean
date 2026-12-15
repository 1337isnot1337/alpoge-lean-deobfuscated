/- Reading edition
Establishes block-matrix identities for inclusion and quotient maps attached to Siegel
points, eigen-relations for the complexified structure, nilpotence of residues, and
deduces that eigen-tensors cut out the slice of a special domain.
-/

import Mathlib
import P.Siegel.Z.ZilberPinkFromThetaAndCountingInputs
import P.Siegel.R.ReductionAndMetricComparisonStatements
set_option autoImplicit false

noncomputable section
namespace Siegel2
open Matrix Complex
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

private lemma quotient_mul_inclusion2 (t u : CoordinateFamily g) : periodGraphQuotient t * periodGraphInclusion u = u - t := by
  simp [periodGraphQuotient, periodGraphInclusion, fromCols_mul_fromRows, sub_eq_add_neg]

private lemma inclusion_quotient_resolution (u D : CoordinateFamily g) (h₁ : D * D⁻¹ = 1) (h₂ : D⁻¹ * D = 1) :
    periodGraphInclusion (u + D) * D⁻¹ * periodGraphQuotient u - periodGraphInclusion u * D⁻¹ * periodGraphQuotient (u + D) = 1 := by
  have hl : ∀ X : CoordinateFamily g, D * (D⁻¹ * X) = X := fun X => by rw [← Matrix.mul_assoc, h₁, Matrix.one_mul]
  simp only [periodGraphInclusion, periodGraphQuotient]
  rw [Matrix.mul_assoc, Matrix.mul_assoc, mul_fromCols D⁻¹, mul_fromCols D⁻¹, fromRows_mul_fromCols,
    fromRows_mul_fromCols, sub_eq_add_neg, fromBlocks_neg, fromBlocks_add, ← fromBlocks_one, fromBlocks_inj]
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  · simp only [Matrix.mul_neg, Matrix.mul_add, Matrix.add_mul, Matrix.one_mul, Matrix.mul_one, h₁, h₂, hl]
    abel

private lemma inclusion_shift_identity_left (u D W s : CoordinateFamily g) (hD : D⁻¹ * D = 1) (hW : W * (D⁻¹ + s) = 1) :
    (1 + periodGraphInclusion u * s * periodGraphQuotient u) * periodGraphInclusion (u + D) = periodGraphInclusion (u + W) * (1 + s * D) := by
  have hWAddMulEqD : W + W * s * D = D := by
    calc W + W * s * D = W * (D⁻¹ + s) * D := by
          rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc W D⁻¹ D, hD, Matrix.mul_one]
      _ = D := by rw [hW, Matrix.one_mul]
  have hExpand17 : (u + W) * (1 + s * D) = u + D + u * s * D := by
    have h : (u + W) * (1 + s * D) = u + u * s * D + (W + W * s * D) := by
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.mul_assoc]; abel
    rw [h, hWAddMulEqD]; abel
  rw [Matrix.add_mul, Matrix.one_mul, Matrix.mul_assoc (periodGraphInclusion u * s), quotient_mul_inclusion2, add_sub_cancel_left]
  simp only [periodGraphInclusion, fromRows_mul, hExpand17, Matrix.one_mul]
  ext (i | i) j <;> simp [add_assoc]

private lemma quotient_shift_identity (u D W s : CoordinateFamily g) (hD : D * D⁻¹ = 1) (hW : (D⁻¹ + s) * W = 1) :
    periodGraphQuotient (u + D) * (1 - periodGraphInclusion u * s * periodGraphQuotient u) = (1 + D * s) * periodGraphQuotient (u + W) := by
  have hWEq14 : W + D * s * W = D := by
    calc W + D * s * W = D * (D⁻¹ + s) * W := by
          rw [Matrix.mul_add, Matrix.add_mul, hD, Matrix.one_mul]
      _ = D := by rw [Matrix.mul_assoc, hW, Matrix.mul_one]
  have hExpand17 : (1 + D * s) * (-(u + W)) = -(u + D) + D * s * (-u) := by
    have h : (1 + D * s) * (-(u + W)) = -(u + D * s * u) - (W + D * s * W) := by
      simp only [Matrix.mul_neg, Matrix.mul_add, Matrix.add_mul, Matrix.one_mul, Matrix.mul_assoc]; abel
    rw [h, hWEq14, Matrix.mul_neg]; abel
  have h1 : periodGraphQuotient (u + D) * (periodGraphInclusion u * s * periodGraphQuotient u) = -(D * s * periodGraphQuotient u) := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, quotient_mul_inclusion2, sub_add_cancel_left, Matrix.neg_mul,
      Matrix.neg_mul]
  rw [Matrix.mul_sub, Matrix.mul_one, h1, sub_neg_eq_add]
  simp only [periodGraphQuotient, mul_fromCols, hExpand17, Matrix.mul_one]
  ext i (j | j) <;> simp

private lemma inclusion_shift_identity_right (u D W s : CoordinateFamily g) (hD : D * D⁻¹ = 1) (hW : (D⁻¹ + s) * W = 1) :
    (1 - periodGraphInclusion u * s * periodGraphQuotient u) * periodGraphInclusion (u + W) = periodGraphInclusion (u + D) * (1 - s * W) := by
  have hWEq14 : W + D * s * W = D := by
    calc W + D * s * W = D * (D⁻¹ + s) * W := by
          rw [Matrix.mul_add, Matrix.add_mul, hD, Matrix.one_mul]
      _ = D := by rw [Matrix.mul_assoc, hW, Matrix.mul_one]
  have hExpand17 : (u + D) * (1 - s * W) = u + W - u * s * W := by
    have h : (u + D) * (1 - s * W) = u - u * s * W + (D - D * s * W) := by
      simp only [Matrix.mul_sub, Matrix.add_mul, Matrix.mul_one, Matrix.mul_assoc]; abel
    rw [h, sub_eq_of_eq_add hWEq14.symm]; abel
  rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc (periodGraphInclusion u * s), quotient_mul_inclusion2, add_sub_cancel_left]
  simp only [periodGraphInclusion, fromRows_mul, hExpand17, Matrix.one_mul]
  ext (i | i) j <;> simp [sub_eq_add_neg]

private lemma residue_sq_eq_zero (τ₀ s : CoordinateFamily g) : residue_partition_sum_mem τ₀ s * residue_partition_sum_mem τ₀ s = 0 := by
  simp only [residue_partition_sum_mem, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (periodGraphQuotient (conjugateTauMatrix τ₀)) (periodGraphInclusion (conjugateTauMatrix τ₀)), quotient_mul_inclusion2, sub_self]
  simp

private lemma complexStructure_eigen (τ : CoordinateFamily g) (hτ : (τ.map im).PosDef) (c : ℂ) (hc : c * c = -1) (z : CoordinateFamily g)
    (hz : z = (τ.map re).map ofReal + c • (τ.map im).map ofReal) :
    toC (hcLe2 τ) * periodGraphInclusion z = c • periodGraphInclusion z ∧ periodGraphQuotient z * toC (hcLe2 τ) = -c • periodGraphQuotient z := by
  set F : Matrix (Fin g) (Fin g) ℝ →+* CoordinateFamily g := (ofRealHom : ℝ →+* ℂ).mapMatrix
  have hF : ∀ A : Matrix (Fin g) (Fin g) ℝ, A.map ofReal = F A := fun _ => rfl
  have hMapDetUnit : IsUnit (τ.map im).det := (Matrix.isUnit_iff_isUnit_det _).1 hτ.isUnit
  have h₁ : F (τ.map im) * F (τ.map im)⁻¹ = 1 := by
    rw [← map_mul, Matrix.mul_nonsing_inv _ hMapDetUnit, map_one]
  have h₂ : F (τ.map im)⁻¹ * F (τ.map im) = 1 := by
    rw [← map_mul, Matrix.nonsing_inv_mul _ hMapDetUnit, map_one]
  have h₁' : ∀ M : CoordinateFamily g, F (τ.map im) * (F (τ.map im)⁻¹ * M) = M := fun M => by
    rw [← Matrix.mul_assoc, h₁, Matrix.one_mul]
  have h₂' : ∀ M : CoordinateFamily g, F (τ.map im)⁻¹ * (F (τ.map im) * M) = M := fun M => by
    rw [← Matrix.mul_assoc, h₂, Matrix.one_mul]
  have hcx : toC (hcLe2 τ) = fromBlocks (F (τ.map re) * F (τ.map im)⁻¹)
      (-(F (τ.map im) + F (τ.map re) * F (τ.map im)⁻¹ * F (τ.map re))) (F (τ.map im)⁻¹)
      (-(F (τ.map im)⁻¹ * F (τ.map re))) := by
    rw [toC, hcLe2, fromBlocks_map]
    simp only [hF, map_mul, map_add, map_neg]
  rw [hF, hF] at hz
  subst hz
  have hr : ∀ (A B : CoordinateFamily g), c • fromRows A B = fromRows (c • A) (c • B) := fun A B => by
    ext (i | i) j <;> simp
  have hl : ∀ (A B : CoordinateFamily g), -c • fromCols A B = fromCols (-c • A) (-c • B) := fun A B => by
    ext i (j | j) <;> simp
  refine ⟨?_, ?_⟩
  · rw [hcx, periodGraphInclusion, fromBlocks_mul_fromRows, hr]
    congr 1
    · simp only [mul_add, Matrix.mul_smul, Matrix.mul_assoc, h₂, Matrix.mul_one, smul_add, smul_smul,
        hc, neg_one_smul, neg_add]
      abel
    · simp only [mul_add, Matrix.mul_smul, h₂, Matrix.mul_one]
      abel
  · rw [hcx, periodGraphQuotient, fromCols_mul_fromBlocks, hl]
    congr 1
    · simp only [Matrix.one_mul, Matrix.neg_mul, add_mul, Matrix.smul_mul, h₁, neg_add, neg_smul]
      abel
    · simp only [Matrix.one_mul, Matrix.mul_neg, add_mul, Matrix.smul_mul, Matrix.mul_assoc,
        h₁', neg_neg, smul_add, smul_neg, smul_smul, hc, neg_smul, one_smul, neg_add, neg_mul]
      abel

private lemma eq_re_add_I_im3 (τ : CoordinateFamily g) : τ = (τ.map re).map ofReal + I • (τ.map im).map ofReal := by
  ext i j
  apply Complex.ext <;> simp

private lemma frobeniusLift_eq_re_sub_I_smul_im (τ : CoordinateFamily g) : conjugateTauMatrix τ = (τ.map re).map ofReal + (-I) • (τ.map im).map ofReal := by
  ext i j
  apply Complex.ext <;> simp [conjugateTauMatrix]

private lemma profile_mul_inclusion {τ : CoordinateFamily g} (hτ : τ ∈ siegelProof g) : segmentProfile τ * periodGraphInclusion τ = periodGraphInclusion τ := by
  rw [segmentProfile, Matrix.smul_mul, (complexStructure_eigen τ hτ.2 I I_mul_I τ (eq_re_add_I_im3 τ)).1, smul_smul]
  simp

private lemma profile_mul_conj_inclusion {τ : CoordinateFamily g} (hτ : τ ∈ siegelProof g) : segmentProfile τ * periodGraphInclusion (conjugateTauMatrix τ) = -periodGraphInclusion (conjugateTauMatrix τ) := by
  rw [segmentProfile, Matrix.smul_mul, (complexStructure_eigen τ hτ.2 (-I) (by simp) (conjugateTauMatrix τ) (frobeniusLift_eq_re_sub_I_smul_im τ)).1, smul_smul]
  simp

private lemma conj_quotient_mul_profile {τ : CoordinateFamily g} (hτ : τ ∈ siegelProof g) : periodGraphQuotient (conjugateTauMatrix τ) * segmentProfile τ = periodGraphQuotient (conjugateTauMatrix τ) := by
  rw [segmentProfile, Matrix.mul_smul, (complexStructure_eigen τ hτ.2 (-I) (by simp) (conjugateTauMatrix τ) (frobeniusLift_eq_re_sub_I_smul_im τ)).2, smul_smul]
  simp

private lemma residue_profile_relations {τ₀ : CoordinateFamily g} (hMem72 : τ₀ ∈ siegelProof g) (s : CoordinateFamily g) :
    residue_partition_sum_mem τ₀ s * segmentProfile τ₀ = residue_partition_sum_mem τ₀ s ∧ segmentProfile τ₀ * residue_partition_sum_mem τ₀ s = -residue_partition_sum_mem τ₀ s := by
  refine ⟨?_, ?_⟩
  · rw [residue_partition_sum_mem, Matrix.mul_assoc, conj_quotient_mul_profile hMem72]
  · simp only [residue_partition_sum_mem, ← Matrix.mul_assoc, profile_mul_conj_inclusion hMem72, Matrix.neg_mul]

private lemma tensor_defect_vanishes_of_cancels {τ₀ : CoordinateFamily g} (hMem72 : τ₀ ∈ siegelProof g) (hD : IsUnit (τ₀ - conjugateTauMatrix τ₀).det)
    (s : CoordinateFamily g) (hs : IsUnit ((τ₀ - conjugateTauMatrix τ₀)⁻¹ + s).det) (w : TensorMatrix g ℂ) (hw : PreservesPeriodFlag w (sliceToPoint τ₀ s)) :
    periodGraphQuotient τ₀ * (1 - residue_partition_sum_mem τ₀ s) * map_mem2 w (segmentProfile τ₀ + (2 : ℂ) • residue_partition_sum_mem τ₀ s) * (1 + residue_partition_sum_mem τ₀ s) * periodGraphInclusion τ₀ = 0 := by
  have hD1 : (τ₀ - conjugateTauMatrix τ₀) * (τ₀ - conjugateTauMatrix τ₀)⁻¹ = 1 := mul_nonsing_inv _ hD
  have hDiffInvMul : (τ₀ - conjugateTauMatrix τ₀)⁻¹ * (τ₀ - conjugateTauMatrix τ₀) = 1 := nonsing_inv_mul _ hD
  have hSumMulInv : ((τ₀ - conjugateTauMatrix τ₀)⁻¹ + s) * ((τ₀ - conjugateTauMatrix τ₀)⁻¹ + s)⁻¹ = 1 := mul_nonsing_inv _ hs
  have hSumInvMul : ((τ₀ - conjugateTauMatrix τ₀)⁻¹ + s)⁻¹ * ((τ₀ - conjugateTauMatrix τ₀)⁻¹ + s) = 1 := nonsing_inv_mul _ hs
  have hLiftAddDiff : conjugateTauMatrix τ₀ + (τ₀ - conjugateTauMatrix τ₀) = τ₀ := add_sub_cancel _ _
  have hξ : residue_partition_sum_mem τ₀ s = periodGraphInclusion (conjugateTauMatrix τ₀) * s * periodGraphQuotient (conjugateTauMatrix τ₀) := rfl
  have hτ : sliceToPoint τ₀ s = conjugateTauMatrix τ₀ + ((τ₀ - conjugateTauMatrix τ₀)⁻¹ + s)⁻¹ := rfl
  have hR := inclusion_shift_identity_left (conjugateTauMatrix τ₀) (τ₀ - conjugateTauMatrix τ₀) _ s hDiffInvMul hSumInvMul
  have hL := quotient_shift_identity (conjugateTauMatrix τ₀) (τ₀ - conjugateTauMatrix τ₀) _ s hD1 hSumMulInv
  have hR' := inclusion_shift_identity_right (conjugateTauMatrix τ₀) (τ₀ - conjugateTauMatrix τ₀) _ s hD1 hSumMulInv
  rw [hLiftAddDiff, ← hξ, ← hτ] at hR hL hR'
  have hProfileFactorization : segmentProfile τ₀ + (2 : ℂ) • residue_partition_sum_mem τ₀ s = (1 + residue_partition_sum_mem τ₀ s) * segmentProfile τ₀ * (1 - residue_partition_sum_mem τ₀ s) := by
    obtain ⟨h₁, h₂⟩ := residue_profile_relations hMem72 s
    rw [add_mul, Matrix.one_mul, h₁, mul_sub, Matrix.mul_one, add_mul, h₂, residue_sq_eq_zero, add_zero, two_smul]
    abel
  have hk : periodGraphQuotient (sliceToPoint τ₀ s) * (segmentProfile τ₀ + (2 : ℂ) • residue_partition_sum_mem τ₀ s) * periodGraphInclusion (sliceToPoint τ₀ s) = 0 := by
    rw [hProfileFactorization]
    simp only [Matrix.mul_assoc]
    rw [hR', ← Matrix.mul_assoc (segmentProfile τ₀), profile_mul_inclusion hMem72, ← Matrix.mul_assoc (1 + residue_partition_sum_mem τ₀ s), hR]
    simp only [← Matrix.mul_assoc, quotient_mul_inclusion2, sub_self, Matrix.zero_mul]
  have hk' := (hw _).1 hk
  rw [Matrix.mul_assoc _ (1 + residue_partition_sum_mem τ₀ s), hR, hL]
  calc _ = (1 + (τ₀ - conjugateTauMatrix τ₀) * s) * (periodGraphQuotient (sliceToPoint τ₀ s) * map_mem2 w (segmentProfile τ₀ + (2 : ℂ) • residue_partition_sum_mem τ₀ s) *
        periodGraphInclusion (sliceToPoint τ₀ s)) * (1 + s * (τ₀ - conjugateTauMatrix τ₀)) := by simp only [Matrix.mul_assoc]
    _ = 0 := by rw [hk', Matrix.mul_zero, Matrix.zero_mul]

private lemma tensorApply_add2 (v : TensorMatrix g ℂ) (Y Z : MatrixFamily g ℂ) : map_mem2 v (Y + Z) = map_mem2 v Y + map_mem2 v Z := by
  ext i j
  simp [map_mem2, mul_add, Finset.sum_add_distrib]

private lemma tensorApply_smul2 (v : TensorMatrix g ℂ) (c : ℂ) (Y : MatrixFamily g ℂ) : map_mem2 v (c • Y) = c • map_mem2 v Y := by
  ext i j
  simp [map_mem2, Finset.mul_sum, mul_left_comm]

private lemma tensorApply_sub (v : TensorMatrix g ℂ) (Y Z : MatrixFamily g ℂ) : map_mem2 v (Y - Z) = map_mem2 v Y - map_mem2 v Z := by
  ext i j
  simp [map_mem2, mul_sub, Finset.sum_sub_distrib]

private lemma tensor_toC_comm (v : TensorMatrix g ℤ) (Y : MatrixFamily g ℝ) :
    map_mem2 (v.map (Int.cast : ℤ → ℂ)) (toC Y) = toC (map_mem2 (v.map (Int.cast : ℤ → ℝ)) Y) := by
  ext i j
  simp [map_mem2, toC]

private lemma toC_mul7 (A B : MatrixFamily g ℝ) : toC (A * B) = toC A * toC B :=
  Matrix.map_mul (f := Complex.ofRealHom)

private lemma toC_sub2 (A B : MatrixFamily g ℝ) : toC (A - B) = toC A - toC B := by
  ext i j
  simp [toC]

private lemma toC_smul (r : ℝ) (A : MatrixFamily g ℝ) : toC (r • A) = (r : ℂ) • toC A := by
  ext i j
  simp [toC]

private lemma eq_toC_re_add_I_toC_im (Y : MatrixFamily g ℂ) : Y = toC (Y.map re) + I • toC (Y.map im) := by
  ext i j
  simp [toC, Complex.ext_iff]

private lemma eq_zero_of_block_relations {μ Q : MatrixFamily g ℂ} {a b : Matrix (SymplecticIndex g) (Fin g) ℂ} {a' b' : Matrix (Fin g) (SymplecticIndex g) ℂ}
    {E : CoordinateFamily g} (hμ : μ * μ = 1) (hQ : μ * Q - Q * μ = -((2 : ℂ) • Q)) (hb : μ * b = -b) (hb' : b' * μ = b')
    (h1 : a * E * b' - b * E * a' = 1) (ha : a' * Q * a = 0) : Q = 0 := by
  have hMuMulQ : μ * Q = Q * μ - (2 : ℂ) • Q := by rw [← sub_eq_zero, ← sub_add, hQ]; simp
  have hQMulMu : Q * μ = μ * Q + (2 : ℂ) • Q := by rw [hMuMulQ]; abel
  have e1 : μ * (Q * b) = (-3 : ℂ) • (Q * b) := by
    rw [← Matrix.mul_assoc, hMuMulQ, Matrix.sub_mul, Matrix.mul_assoc, hb, Matrix.smul_mul, Matrix.mul_neg]
    module
  have hQb : Q * b = 0 := by
    have hNineSmul : Q * b = (9 : ℂ) • (Q * b) := by
      calc Q * b = (μ * μ) * (Q * b) := by rw [hμ, Matrix.one_mul]
        _ = (9 : ℂ) • (Q * b) := by
          rw [Matrix.mul_assoc, e1, Matrix.mul_smul, e1, smul_smul]; norm_num
    have hEightSmul : (8 : ℂ) • (Q * b) = 0 := by
      rw [show (8 : ℂ) = 9 - 1 by norm_num, sub_smul, ← hNineSmul, one_smul, sub_self]
    exact (smul_eq_zero.1 hEightSmul).resolve_left (by norm_num)
  have e2 : b' * Q * μ = (3 : ℂ) • (b' * Q) := by
    rw [Matrix.mul_assoc, hQMulMu, Matrix.mul_add, ← Matrix.mul_assoc, hb', Matrix.mul_smul]
    module
  have hBPrimeMulQZero : b' * Q = 0 := by
    have hNineSmul : b' * Q = (9 : ℂ) • (b' * Q) := by
      calc b' * Q = b' * Q * (μ * μ) := by rw [hμ, Matrix.mul_one]
        _ = (9 : ℂ) • (b' * Q) := by
          rw [← Matrix.mul_assoc, e2, Matrix.smul_mul, e2, smul_smul]; norm_num
    have hEightSmul : (8 : ℂ) • (b' * Q) = 0 := by
      rw [show (8 : ℂ) = 9 - 1 by norm_num, sub_smul, ← hNineSmul, one_smul, sub_self]
    exact (smul_eq_zero.1 hEightSmul).resolve_left (by norm_num)
  have hBPrimeMulQXZero : ∀ X : MatrixFamily g ℂ, b' * (Q * X) = 0 := fun X => by rw [← Matrix.mul_assoc, hBPrimeMulQZero, Matrix.zero_mul]
  have hQMulBXZero : ∀ X : Matrix (Fin g) (SymplecticIndex g) ℂ, Q * (b * X) = 0 := fun X => by
    rw [← Matrix.mul_assoc, hQb, Matrix.zero_mul]
  have hAPrimeMulQAXZero : ∀ X : Matrix (Fin g) (SymplecticIndex g) ℂ, a' * (Q * (a * X)) = 0 := fun X => by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ha, Matrix.zero_mul]
  calc Q = (a * E * b' - b * E * a') * Q * (a * E * b' - b * E * a') := by
        rw [h1, Matrix.one_mul, Matrix.mul_one]
    _ = 0 := by simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc, hBPrimeMulQXZero, hQMulBXZero, hAPrimeMulQAXZero, Matrix.mul_zero,
        sub_self]

private lemma slice_membership_of_eigen_tensor (h1 : coefficientNorm2) (h3 : hCoordBounds) (h5 : SpecialLieStructure) (h7 : TangentSymplecticCorrespondence) {τ₀ : CoordinateFamily g}
    (hMem72 : τ₀ ∈ siegelProof g) (hD : IsUnit (τ₀ - conjugateTauMatrix τ₀).det) {𝔥 : Lie g} {N : ℕ} {v : TensorMatrix g ℤ}
    (hN : TorsionMatrixCompatibility 𝔥 τ₀) (hA : IsAdmissibleExtension 𝔥 τ₀) (hP : IsCellProjection 𝔥 N v) :
    map_mem2 (v.map (Int.cast : ℤ → ℂ)) (segmentProfile τ₀) = (N : ℂ) • segmentProfile τ₀ ∧ ∀ s : CoordinateFamily g, s.IsSymm →
      periodGraphQuotient τ₀ * (map_mem2 (v.map (Int.cast : ℤ → ℂ)) (residue_partition_sum_mem τ₀ s) - (N : ℂ) • residue_partition_sum_mem τ₀ s) * periodGraphInclusion τ₀ = 0 →
        s ∈ slice 𝔥 τ₀ := by
  obtain ⟨-, -, -, -, -, hProjectionSpec⟩ := h5 g 𝔥 τ₀ hN
  obtain ⟨heR, heN, -, hVSpec6⟩ := hProjectionSpec N v hP
  have hK : ∀ A : MatrixFamily g ℝ, map_mem2 (v.map (Int.cast : ℤ → ℂ)) (toC (hcLe2 τ₀) * toC A - toC A * toC (hcLe2 τ₀)) =
      toC (hcLe2 τ₀) * map_mem2 (v.map (Int.cast : ℤ → ℂ)) (toC A) -
        map_mem2 (v.map (Int.cast : ℤ → ℂ)) (toC A) * toC (hcLe2 τ₀) := by
    intro A
    rw [← toC_mul7, ← toC_mul7, ← toC_sub2, tensor_toC_comm, hVSpec6, tensor_toC_comm, toC_sub2, toC_mul7, toC_mul7]
  have hProfileCommMap : ∀ Y : MatrixFamily g ℂ, map_mem2 (v.map (Int.cast : ℤ → ℂ)) (segmentProfile τ₀ * Y - Y * segmentProfile τ₀) =
      segmentProfile τ₀ * map_mem2 (v.map (Int.cast : ℤ → ℂ)) Y - map_mem2 (v.map (Int.cast : ℤ → ℂ)) Y * segmentProfile τ₀ := by
    intro Y
    have hY := eq_toC_re_add_I_toC_im Y
    have key : toC (hcLe2 τ₀) * Y - Y * toC (hcLe2 τ₀) =
        (toC (hcLe2 τ₀) * toC (Y.map re) - toC (Y.map re) * toC (hcLe2 τ₀)) +
          I • (toC (hcLe2 τ₀) * toC (Y.map im) - toC (Y.map im) * toC (hcLe2 τ₀)) := by
      conv_lhs => rw [hY]
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, smul_sub]
      abel
    have hCastCommMap : map_mem2 (v.map (Int.cast : ℤ → ℂ)) (toC (hcLe2 τ₀) * Y - Y * toC (hcLe2 τ₀)) =
        toC (hcLe2 τ₀) * map_mem2 (v.map (Int.cast : ℤ → ℂ)) Y - map_mem2 (v.map (Int.cast : ℤ → ℂ)) Y * toC (hcLe2 τ₀) := by
      rw [key, tensorApply_add2, tensorApply_smul2, hK, hK]
      conv_rhs => rw [hY, tensorApply_add2, tensorApply_smul2]
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, smul_sub]
      abel
    simp only [segmentProfile, Matrix.smul_mul, Matrix.mul_smul]
    rw [← smul_sub, tensorApply_smul2, hCastCommMap, smul_sub]
  have hMapProfile : map_mem2 (v.map (Int.cast : ℤ → ℂ)) (segmentProfile τ₀) = (N : ℂ) • segmentProfile τ₀ := by
    rw [segmentProfile, tensorApply_smul2, tensor_toC_comm, heN _ hA.2.2, toC_smul, smul_comm, Complex.ofReal_natCast]
  refine ⟨hMapProfile, fun s hs h => ?_⟩
  have hProfileSqOne : segmentProfile τ₀ * segmentProfile τ₀ = 1 := by
    have hm1 : toC (-1 : MatrixFamily g ℝ) = -1 := by ext i j; simp [toC, Matrix.one_apply, apply_ite]
    rw [segmentProfile, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← toC_mul7, ((h1 g).1 τ₀ hMem72).1, hm1]
    simp
  obtain ⟨hξμ, hMuXi⟩ := residue_profile_relations hMem72 s
  have hProfileComm : segmentProfile τ₀ * residue_partition_sum_mem τ₀ s - residue_partition_sum_mem τ₀ s * segmentProfile τ₀ = (-2 : ℂ) • residue_partition_sum_mem τ₀ s := by
    rw [hMuXi, hξμ]; module
  have hMappedCommutator : segmentProfile τ₀ * map_mem2 (v.map (Int.cast : ℤ → ℂ)) (residue_partition_sum_mem τ₀ s) - map_mem2 (v.map (Int.cast : ℤ → ℂ)) (residue_partition_sum_mem τ₀ s) * segmentProfile τ₀ =
      (-2 : ℂ) • map_mem2 (v.map (Int.cast : ℤ → ℂ)) (residue_partition_sum_mem τ₀ s) := by
    rw [← hProfileCommMap, hProfileComm, tensorApply_smul2]
  have hQ : segmentProfile τ₀ * (map_mem2 (v.map (Int.cast : ℤ → ℂ)) (residue_partition_sum_mem τ₀ s) - (N : ℂ) • residue_partition_sum_mem τ₀ s) -
      (map_mem2 (v.map (Int.cast : ℤ → ℂ)) (residue_partition_sum_mem τ₀ s) - (N : ℂ) • residue_partition_sum_mem τ₀ s) * segmentProfile τ₀ =
        -((2 : ℂ) • (map_mem2 (v.map (Int.cast : ℤ → ℂ)) (residue_partition_sum_mem τ₀ s) - (N : ℂ) • residue_partition_sum_mem τ₀ s)) := by
    have e : segmentProfile τ₀ * (map_mem2 (v.map (Int.cast : ℤ → ℂ)) (residue_partition_sum_mem τ₀ s) - (N : ℂ) • residue_partition_sum_mem τ₀ s) -
        (map_mem2 (v.map (Int.cast : ℤ → ℂ)) (residue_partition_sum_mem τ₀ s) - (N : ℂ) • residue_partition_sum_mem τ₀ s) * segmentProfile τ₀ =
        (segmentProfile τ₀ * map_mem2 (v.map (Int.cast : ℤ → ℂ)) (residue_partition_sum_mem τ₀ s) - map_mem2 (v.map (Int.cast : ℤ → ℂ)) (residue_partition_sum_mem τ₀ s) * segmentProfile τ₀) -
          (N : ℂ) • (segmentProfile τ₀ * residue_partition_sum_mem τ₀ s - residue_partition_sum_mem τ₀ s * segmentProfile τ₀) := by
      simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, smul_sub]
      abel
    rw [e, hMappedCommutator, hProfileComm]
    module
  have hsplit : periodGraphInclusion τ₀ * (τ₀ - conjugateTauMatrix τ₀)⁻¹ * periodGraphQuotient (conjugateTauMatrix τ₀) - periodGraphInclusion (conjugateTauMatrix τ₀) * (τ₀ - conjugateTauMatrix τ₀)⁻¹ * periodGraphQuotient τ₀ = 1 := by
    have := inclusion_quotient_resolution (conjugateTauMatrix τ₀) (τ₀ - conjugateTauMatrix τ₀) (Matrix.mul_nonsing_inv _ hD) (Matrix.nonsing_inv_mul _ hD)
    have hb : conjugateTauMatrix τ₀ + (τ₀ - conjugateTauMatrix τ₀) = τ₀ := by abel
    rwa [hb] at this
  have hMapCorrection : map_mem2 (v.map (Int.cast : ℤ → ℂ)) (residue_partition_sum_mem τ₀ s) = (N : ℂ) • residue_partition_sum_mem τ₀ s :=
    sub_eq_zero.1 (eq_zero_of_block_relations hProfileSqOne hQ (profile_mul_conj_inclusion hMem72) (conj_quotient_mul_profile hMem72) hsplit h)
  have happ : map_mem2 (v.map (Int.cast : ℤ → ℂ)) (residue_partition_sum_mem τ₀ s) =
      toC (map_mem2 (v.map (Int.cast : ℤ → ℝ)) ((residue_partition_sum_mem τ₀ s).map re)) +
        I • toC (map_mem2 (v.map (Int.cast : ℤ → ℝ)) ((residue_partition_sum_mem τ₀ s).map im)) := by
    conv_lhs => rw [eq_toC_re_add_I_toC_im (residue_partition_sum_mem τ₀ s)]
    rw [tensorApply_add2, tensorApply_smul2, tensor_toC_comm, tensor_toC_comm]
  have hMapPartsEntry : ∀ i j, map_mem2 (v.map (Int.cast : ℤ → ℝ)) ((residue_partition_sum_mem τ₀ s).map re) i j = N * (residue_partition_sum_mem τ₀ s).map re i j ∧
      map_mem2 (v.map (Int.cast : ℤ → ℝ)) ((residue_partition_sum_mem τ₀ s).map im) i j = N * (residue_partition_sum_mem τ₀ s).map im i j := by
    intro i j
    have := congrFun (congrFun (happ.symm.trans hMapCorrection) i) j
    simp only [toC, Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul,
      Complex.ext_iff] at this
    simpa using this
  have hpos : (N : ℝ) ≠ 0 := by exact_mod_cast hP.1.ne'
  have hmem : ∀ X : MatrixFamily g ℝ, (∀ i j, map_mem2 (v.map (Int.cast : ℤ → ℝ)) X i j = N * X i j) → X ∈ project2 𝔥 := by
    intro X hX
    have hX' : X = (N : ℝ)⁻¹ • map_mem2 (v.map (Int.cast : ℤ → ℝ)) X := by
      ext i j
      rw [Matrix.smul_apply, hX, smul_eq_mul, inv_mul_cancel_left₀ hpos]
    rw [hX']
    exact Submodule.smul_mem _ _ (heR X)
  have hcs : residue_partition_sum_mem τ₀ s ∈ degreeBlock 𝔥 := by
    rw [eq_toC_re_add_I_toC_im (residue_partition_sum_mem τ₀ s)]
    exact (((h3 g).2.2 𝔥).1 _ _).2 ⟨hmem _ fun i j => (hMapPartsEntry i j).1, hmem _ fun i j => (hMapPartsEntry i j).2⟩
  exact (((h7 g τ₀ hMem72).2.2.2 𝔥 hN).2.1 s).2 ⟨hs, hcs⟩


theorem AnalyticInputs2.slice_and_projection_identities : coefficientNorm2 → hCoordBounds → SpecialLieStructure → SiegelCoordinateChart → TangentSymplecticCorrespondence → BlockLieProducts → SliceAndProjectionIdentities := by
  intro h1 h3 h5 hSelectionExists h7 hEleven g τ₀ hMem72
  obtain ⟨selection, hSelectionMem, hSelectionSpec, -⟩ := hSelectionExists g τ₀ hMem72
  have hD : IsUnit (τ₀ - conjugateTauMatrix τ₀).det := by
    have h0 : (0 : CoordinateFamily g) ∈ additional_joint_input_proof τ₀ := by rw [← hSelectionSpec]; exact (selection τ₀ hMem72).1
    have h := (hSelectionMem 0 h0).2.2
    rw [add_zero] at h
    exact isUnit_nonsing_inv_det_iff.1 (isUnit_iff_ne_zero.2 h)
  refine ⟨residue_profile_relations hMem72, fun s hs w hw =>
    tensor_defect_vanishes_of_cancels hMem72 hD s (isUnit_iff_ne_zero.2 (hSelectionMem s hs).2.2) w hw, ?_⟩
  intro 𝔥 N v hA hP
  exact slice_membership_of_eigen_tensor h1 h3 h5 h7 hMem72 hD ((hEleven g τ₀).2.1 𝔥 hA).1 hA hP

end Siegel2
