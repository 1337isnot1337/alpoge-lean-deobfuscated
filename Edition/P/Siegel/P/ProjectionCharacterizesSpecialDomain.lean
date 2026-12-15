/- Reading edition
Proves that a point lies in a special domain exactly when a projection tensor commutes
with its complex structure, comparing complex idempotent block conditions with real
commutation through explicit Cayley-type factorizations.
-/

import Mathlib
import P.Siegel.S.SiegelDomainLieStructureInputs
import P.Siegel.C.ComplexStructureOfSiegelPoints
import P.Siegel.T.TraceFormProjectionStructure
import P.Siegel.R.RealSpanAndSliceStructureOfLieDomains
set_option autoImplicit false

noncomputable section
namespace Siegel2
open Matrix Complex

variable {g : ℕ}

private lemma toC_mul7 (A B : MatrixFamily g ℝ) : toC (A * B) = toC A * toC B := by
  ext i j; simp [toC, Matrix.mul_apply]

private abbrev conjMatrixHom (g : ℕ) : MatrixFamily g ℂ →+* MatrixFamily g ℂ := (starRingEnd ℂ).mapMatrix

private lemma eq_of_double_eq {A B : MatrixFamily g ℂ} (h : A + A = B + B) : A = B := by
  have h2 : (2 : ℂ) • A = (2 : ℂ) • B := by rw [two_smul, two_smul, h]
  exact smul_right_injective _ two_ne_zero h2

private lemma eq_of_quadruple_eq {A B : MatrixFamily g ℂ} (h : A + A + A + A = B + B + B + B) : A = B :=
  eq_of_double_eq (eq_of_double_eq (by rw [show A + A + (A + A) = A + A + A + A by abel, h]; abel))

private lemma idempotent_complement_relations (L : MatrixFamily g ℂ) (hL : L * L = L + L) :
    L + (1 + 1 - L) = 1 + 1 ∧ (1 + 1 - L) * (1 + 1 - L) = (1 + 1 - L) + (1 + 1 - L) ∧
      L * (1 + 1 - L) = 0 ∧ (1 + 1 - L) * L = 0 := by
  refine ⟨by abel, ?_, by rw [mul_sub, mul_add, mul_one, hL, sub_self],
    by rw [sub_mul, add_mul, one_mul, hL, sub_self]⟩
  simp only [sub_mul, mul_sub, add_mul, mul_add, one_mul, mul_one, hL]
  abel

private lemma block_preservation_of_commute (L : MatrixFamily g ℂ) (E : MatrixFamily g ℂ →ₗ[ℂ] MatrixFamily g ℂ) (hL : L * L = L + L)
    (hE : ∀ X, E (L * X - X * L) = L * E X - E X * L) :
    (∀ X, L * X * (1 + 1 - L) = 0 → L * E X * (1 + 1 - L) = 0) ∧
    (∀ X, L * X = 0 → X * (1 + 1 - L) = 0 → L * E X = 0 ∧ E X * (1 + 1 - L) = 0) := by
  obtain ⟨-, -, hIdem14, -⟩ := idempotent_complement_relations L hL
  have hL' : ∀ Z : MatrixFamily g ℂ, L * (L * Z) = L * Z + L * Z := fun Z => by rw [← mul_assoc, hL, add_mul]
  set R : MatrixFamily g ℂ := 1 + 1 - L with hDecomp37
  have hA : ∀ Y : MatrixFamily g ℂ, L * Y * R + L * Y * R =
      (L * (L * Y - Y * L) - (L * Y - Y * L) * L) + (L * Y - Y * L) + (L * Y - Y * L) := by
    intro Y; rw [hDecomp37]
    simp only [mul_sub, sub_mul, mul_add, mul_one, mul_assoc, hL, hL']
    abel
  have hB : ∀ Y : MatrixFamily g ℂ, R * Y * L + R * Y * L =
      (L * (L * Y - Y * L) - (L * Y - Y * L) * L) - (L * Y - Y * L) - (L * Y - Y * L) := by
    intro Y; rw [hDecomp37]
    simp only [mul_sub, sub_mul, mul_add, add_mul, one_mul, mul_assoc, hL, hL']
    abel
  have hLXR : ∀ X, E (L * X * R) = L * E X * R := by
    intro X; apply eq_of_double_eq
    rw [← map_add, hA]
    simp only [map_add, hE]
    rw [hA]
  have hRXL : ∀ X, E (R * X * L) = R * E X * L := by
    intro X; apply eq_of_double_eq
    rw [← map_add, hB]
    simp only [map_sub, hE]
    rw [hB]
  refine ⟨fun X hX => by rw [← hLXR, hX, map_zero], fun X hX1 hX2 => ?_⟩
  have hXL : X * L = X + X := by
    have h := hX2
    rw [hDecomp37, mul_sub, mul_add, mul_one] at h
    exact (sub_eq_zero.1 h).symm
  have h4 : R * X * L = X + X + X + X := by
    rw [hDecomp37, mul_assoc, hXL]
    simp only [sub_mul, add_mul, one_mul, mul_add, hX1]
    abel
  have hFourE : E X + E X + E X + E X = R * E X * L := by
    rw [← hRXL, h4, map_add, map_add, map_add]
  constructor
  · apply eq_of_quadruple_eq
    rw [add_zero, add_zero, add_zero, ← mul_add, ← mul_add, ← mul_add, hFourE, ← mul_assoc,
      ← mul_assoc, hIdem14, zero_mul, zero_mul]
  · apply eq_of_quadruple_eq
    rw [add_zero, add_zero, add_zero, ← add_mul, ← add_mul, ← add_mul, hFourE, mul_assoc, hIdem14, mul_zero]

private lemma commute_of_block_preservation (L : MatrixFamily g ℂ) (E : MatrixFamily g ℂ →ₗ[ℂ] MatrixFamily g ℂ) (hL : L * L = L + L)
    (hConjL : conjMatrixHom g L = 1 + 1 - L) (hConjE : ∀ X, conjMatrixHom g (E X) = E (conjMatrixHom g X))
    (h0 : ∀ X, L * X * (1 + 1 - L) = 0 → L * E X * (1 + 1 - L) = 0)
    (h1 : ∀ X, L * X = 0 → X * (1 + 1 - L) = 0 → L * E X = 0 ∧ E X * (1 + 1 - L) = 0) :
    ∀ X, E (L * X - X * L) = L * E X - E X * L := by
  obtain ⟨hsum, hLSecond, hIdem14, hRLZero⟩ := idempotent_complement_relations L hL
  have hL' : ∀ Z : MatrixFamily g ℂ, L * (L * Z) = L * Z + L * Z := fun Z => by rw [← mul_assoc, hL, add_mul]
  set R : MatrixFamily g ℂ := 1 + 1 - L with hDecomp37
  have hR' : ∀ Z : MatrixFamily g ℂ, R * (R * Z) = R * Z + R * Z := fun Z => by rw [← mul_assoc, hLSecond, add_mul]
  have hLeftRightZero : ∀ Z : MatrixFamily g ℂ, L * (R * Z) = 0 := fun Z => by rw [← mul_assoc, hIdem14, zero_mul]
  have hRLZ : ∀ Z : MatrixFamily g ℂ, R * (L * Z) = 0 := fun Z => by rw [← mul_assoc, hRLZero, zero_mul]
  have hConjInvol : ∀ X, conjMatrixHom g (conjMatrixHom g X) = X := fun X => by ext i j; simp [conjMatrixHom]
  have hConjR : conjMatrixHom g R = L := by rw [hDecomp37, map_sub, map_add, map_one, hConjL, hDecomp37]; abel
  intro X
  have hp := h1 (R * X * L) (by rw [← mul_assoc, ← mul_assoc, hIdem14, zero_mul, zero_mul])
    (by rw [mul_assoc, hIdem14, mul_zero])
  have hS := h1 (R * conjMatrixHom g X * L) (by rw [← mul_assoc, ← mul_assoc, hIdem14, zero_mul, zero_mul])
    (by rw [mul_assoc, hIdem14, mul_zero])
  have hT : E (L * X * R) = conjMatrixHom g (E (R * conjMatrixHom g X * L)) := by
    rw [hConjE, map_mul (conjMatrixHom g), map_mul (conjMatrixHom g), hConjR, hConjL, hConjInvol]
  have hn1 : R * E (L * X * R) = 0 := by
    have h := congrArg (conjMatrixHom g) hS.1
    rw [map_mul, map_zero, hConjL] at h
    rw [hT, h]
  have hn2 : E (L * X * R) * L = 0 := by
    have h := congrArg (conjMatrixHom g) hS.2
    rw [map_mul, map_zero, hConjR] at h
    rw [hT, h]
  obtain ⟨X₀, hX0Def⟩ : ∃ X₀ : MatrixFamily g ℂ, X₀ = X + X + X + X - R * X * L - L * X * R := ⟨_, rfl⟩
  have hLR : L * X₀ * R = 0 := by
    rw [hX0Def]
    simp only [mul_sub, sub_mul, mul_add, add_mul, mul_assoc, hLSecond, hLeftRightZero, hL', zero_mul]
    abel
  have hRX0L : R * X₀ * L = 0 := by
    rw [hX0Def]
    simp only [mul_sub, sub_mul, mul_add, add_mul, mul_assoc, hL, hRLZ, hR', zero_mul]
    abel
  have hLEX0R : L * E X₀ * R = 0 := h0 X₀ hLR
  have hz2 : R * E X₀ * L = 0 := by
    have hc : conjMatrixHom g (R * X₀ * L) = L * conjMatrixHom g X₀ * R := by rw [map_mul, map_mul, hConjR, hConjL]
    have h := h0 (conjMatrixHom g X₀) (by rw [← hc, hRX0L, map_zero])
    rw [← hConjE] at h
    have h' := congrArg (conjMatrixHom g) h
    rwa [map_mul, map_mul, hConjL, hConjR, hConjInvol, map_zero] at h'
  have hz : L * E X₀ = E X₀ * L := by
    apply eq_of_double_eq
    calc L * E X₀ + L * E X₀ = L * E X₀ * (L + R) := by rw [hsum, mul_add, mul_one]
      _ = (L + R) * E X₀ * L := by rw [mul_add, hLEX0R, add_zero, add_mul, add_mul, hz2, add_zero]
      _ = E X₀ * L + E X₀ * L := by rw [hsum, add_mul, add_mul, one_mul]
  have hpL : E (R * X * L) * L = E (R * X * L) + E (R * X * L) := by
    calc E (R * X * L) * L = E (R * X * L) * (L + R) - E (R * X * L) * R := by rw [mul_add]; abel
      _ = _ := by rw [hsum, hp.2, mul_add, mul_one, sub_zero]
  have hLELXR : L * E (L * X * R) = E (L * X * R) + E (L * X * R) := by
    calc L * E (L * X * R) = (L + R) * E (L * X * R) - R * E (L * X * R) := by rw [add_mul]; abel
      _ = _ := by rw [hsum, hn1, add_mul, one_mul, sub_zero]
  have hsplit : R * X * L + L * X * R + X₀ = X + X + X + X := by rw [hX0Def]; abel
  have h4 : E X + E X + E X + E X = E (R * X * L) + E (L * X * R) + E X₀ := by
    have hFourE : E (X + X + X + X) = E X + E X + E X + E X := by simp only [map_add]
    rw [← hFourE, ← hsplit, map_add, map_add]
  have hI : E (L * X - X * L) + E (L * X - X * L) = E (L * X * R) - E (R * X * L) := by
    rw [← map_add, ← map_sub]
    congr 1
    rw [hDecomp37]
    simp only [mul_sub, sub_mul, mul_add, add_mul, mul_one, one_mul, mul_assoc]
    abel
  have step : L * (E X + E X + E X + E X) - (E X + E X + E X + E X) * L =
      (L * E X - E X * L) + (L * E X - E X * L) + (L * E X - E X * L) + (L * E X - E X * L) := by
    simp only [mul_add, add_mul]; abel
  apply eq_of_quadruple_eq
  rw [← step, h4, show E (L * X - X * L) + E (L * X - X * L) + E (L * X - X * L) +
      E (L * X - X * L) = (E (L * X - X * L) + E (L * X - X * L)) +
      (E (L * X - X * L) + E (L * X - X * L)) by abel, hI]
  simp only [mul_add, add_mul, hp.1, hpL, hLELXR, hn2, hz]
  abel

private lemma smul_fromCols (c : ℂ) (A B : Matrix (Fin g) (Fin g) ℂ) :
    c • fromCols A B = fromCols (c • A) (c • B) := by
  ext i (j | j) <;> simp

private lemma smul_fromRows2 (c : ℂ) (A B : Matrix (Fin g) (Fin g) ℂ) :
    c • fromRows A B = fromRows (c • A) (c • B) := by
  ext (i | i) j <;> simp

private lemma fromCols_eigen_left (X Y leftInv2 : Matrix (Fin g) (Fin g) ℂ) (s : ℂ) (hs : s * s = -1)
    (h : Y * leftInv2 = 1) :
    fromCols 1 (-(X + s • Y)) * fromBlocks (X * leftInv2) (-(Y + X * leftInv2 * X)) leftInv2 (-(leftInv2 * X)) =
      -s • fromCols 1 (-(X + s • Y)) := by
  have h' : ∀ Z : Matrix (Fin g) (Fin g) ℂ, Y * (leftInv2 * Z) = Z := fun Z => by
    rw [← mul_assoc, h, one_mul]
  refine (fromCols_mul_fromBlocks _ _ _ _ _ _).trans ?_
  rw [smul_fromCols]
  refine (fromCols_ext_iff _ _ _ _).2 ⟨?_, ?_⟩ <;>
    simp only [one_mul, add_mul, mul_add, neg_mul, mul_neg, smul_mul_assoc, mul_assoc, h, h',
      neg_add_rev, smul_neg, neg_smul, neg_neg, smul_add, smul_smul, hs] <;>
    module

private lemma fromRows_eigen_right (X Y leftInv2 : Matrix (Fin g) (Fin g) ℂ) (s : ℂ) (hs : s * s = -1)
    (h : leftInv2 * Y = 1) :
    fromBlocks (X * leftInv2) (-(Y + X * leftInv2 * X)) leftInv2 (-(leftInv2 * X)) * fromRows (X + s • Y) 1 =
      s • fromRows (X + s • Y) 1 := by
  have h' : ∀ Z : Matrix (Fin g) (Fin g) ℂ, leftInv2 * (Y * Z) = Z := fun Z => by
    rw [← mul_assoc, h, one_mul]
  refine (fromBlocks_mul_fromRows _ _ _ _ _ _).trans ?_
  rw [smul_fromRows2]
  refine (fromRows_ext_iff _ _ _ _).2 ⟨?_, ?_⟩ <;>
    simp only [mul_one, mul_add, mul_smul_comm, mul_assoc, h, neg_add_rev, smul_add,
      smul_smul, hs] <;>
    module

private lemma one_add_smul_blocks_factor (X Y leftInv2 : Matrix (Fin g) (Fin g) ℂ) (s : ℂ) (hs : s * s = -1)
    (h : Y * leftInv2 = 1) (h₂ : leftInv2 * Y = 1) :
    1 + s • fromBlocks (X * leftInv2) (-(Y + X * leftInv2 * X)) leftInv2 (-(leftInv2 * X)) =
      fromRows (X - s • Y) 1 * (fromCols (s • leftInv2) (-(s • (leftInv2 * (X + s • Y))))) := by
  have h' : ∀ Z : Matrix (Fin g) (Fin g) ℂ, Y * (leftInv2 * Z) = Z := fun Z => by
    rw [← mul_assoc, h, one_mul]
  rw [fromRows_mul_fromCols, ← fromBlocks_one, fromBlocks_smul, fromBlocks_add]
  congr 1 <;>
    simp only [one_mul, mul_one, mul_add, sub_mul, mul_neg, smul_mul_assoc,
      mul_smul_comm, mul_assoc, h, h', h₂, neg_add_rev, smul_neg, neg_smul, neg_neg, smul_add,
      smul_sub, smul_smul, hs] <;>
    module

private lemma quotient_inclusion_eigen (τ : CoordinateFamily g) (hτ : τ ∈ siegelProof g) :
    periodGraphQuotient τ * toC (hcLe2 τ) = -I • periodGraphQuotient τ ∧ toC (hcLe2 τ) * periodGraphInclusion τ = I • periodGraphInclusion τ ∧
    (∃ M : Matrix (SymplecticIndex g) (Fin g) ℂ, 1 + I • toC (hcLe2 τ) = M * periodGraphQuotient τ) ∧
    (∃ K : Matrix (Fin g) (SymplecticIndex g) ℂ, 1 - I • toC (hcLe2 τ) = periodGraphInclusion τ * K) := by
  set x := τ.map re
  set y := τ.map im
  have hDetUnit : IsUnit y.det := (Matrix.isUnit_iff_isUnit_det _).1 hτ.2.isUnit
  have hC : ∀ A B : Matrix (Fin g) (Fin g) ℝ, (A * B).map ofReal = A.map ofReal * B.map ofReal :=
    fun A B => Matrix.map_mul (f := ofRealHom)
  have h₁ : y.map ofReal * y⁻¹.map ofReal = 1 := by
    rw [← hC, mul_nonsing_inv _ hDetUnit, Matrix.map_one _ ofReal_zero ofReal_one]
  have h₂ : y⁻¹.map ofReal * y.map ofReal = 1 := by
    rw [← hC, nonsing_inv_mul _ hDetUnit, Matrix.map_one _ ofReal_zero ofReal_one]
  have hTauDecomp : τ = x.map ofReal + I • y.map ofReal := by
    ext i j; apply Complex.ext <;> simp [x, y]
  have hToC : toC (hcLe2 τ) = fromBlocks (x.map ofReal * y⁻¹.map ofReal)
      (-(y.map ofReal + x.map ofReal * y⁻¹.map ofReal * x.map ofReal)) (y⁻¹.map ofReal)
      (-(y⁻¹.map ofReal * x.map ofReal)) := by
    have hN : ∀ A : Matrix (Fin g) (Fin g) ℝ, (-A).map ofReal = -(A.map ofReal) := fun A => by
      ext; simp
    have hA : ∀ A B : Matrix (Fin g) (Fin g) ℝ, (A + B).map ofReal = A.map ofReal + B.map ofReal :=
      fun A B => by ext; simp
    simp only [toC, hcLe2, Matrix.fromBlocks_map, hN, hA, hC]
    rfl
  have hQ : periodGraphQuotient τ = fromCols 1 (-(x.map ofReal + I • y.map ofReal)) := by rw [periodGraphQuotient, ← hTauDecomp]
  have hP : periodGraphInclusion τ = fromRows (x.map ofReal + I • y.map ofReal) 1 := by rw [periodGraphInclusion, ← hTauDecomp]
  have hISq : I * I = -1 := I_mul_I
  have hNegIMulNegI : -I * -I = -1 := by rw [neg_mul_neg, I_mul_I]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hToC, hQ]; exact fromCols_eigen_left _ _ _ I hISq h₁
  · rw [hToC, hP]; exact fromRows_eigen_right _ _ _ I hISq h₂
  · refine ⟨fromRows (x.map ofReal - I • y.map ofReal) 1 * (I • y⁻¹.map ofReal), ?_⟩
    rw [hToC, one_add_smul_blocks_factor _ _ _ I hISq h₁ h₂, hQ, Matrix.mul_assoc]
    congr 1
    rw [mul_fromCols, mul_one, mul_neg, smul_mul_assoc]
  · refine ⟨fromCols (-I • y⁻¹.map ofReal)
      (-(-I • (y⁻¹.map ofReal * (x.map ofReal + -I • y.map ofReal)))), ?_⟩
    have := one_add_smul_blocks_factor (x.map ofReal) (y.map ofReal) (y⁻¹.map ofReal) (-I) hNegIMulNegI h₁ h₂
    rw [neg_smul, ← sub_eq_add_neg, neg_smul, sub_neg_eq_add] at this
    rw [hToC, this, hP]
    simp only [neg_smul]

private lemma projector_kernel_iff (Q : Matrix (Fin g) (SymplecticIndex g) ℂ) (P : Matrix (SymplecticIndex g) (Fin g) ℂ) (complexStructure4 : MatrixFamily g ℂ)
    (hQJ : Q * complexStructure4 = -I • Q) (hJP : complexStructure4 * P = I • P)
    (hL : ∃ M : Matrix (SymplecticIndex g) (Fin g) ℂ, 1 + I • complexStructure4 = M * Q)
    (hR : ∃ K : Matrix (Fin g) (SymplecticIndex g) ℂ, 1 - I • complexStructure4 = P * K) (W : MatrixFamily g ℂ) :
    (Q * W * P = 0 ↔ (1 + I • complexStructure4) * W * (1 - I • complexStructure4) = 0) ∧
    (Q * W = 0 ↔ (1 + I • complexStructure4) * W = 0) ∧ (W * P = 0 ↔ W * (1 - I • complexStructure4) = 0) := by
  obtain ⟨M, hM⟩ := hL
  obtain ⟨K, hK⟩ := hR
  have hQMul : Q * (1 + I • complexStructure4) = (2 : ℂ) • Q := by
    rw [Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul, hQJ, smul_smul, mul_neg, I_mul_I, neg_neg,
      one_smul, two_smul]
  have hPMul : (1 - I • complexStructure4) * P = (2 : ℂ) • P := by
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul, hJP, smul_smul, I_mul_I, neg_smul, one_smul,
      sub_neg_eq_add, two_smul]
  have h2 : (2 : ℂ) ≠ 0 := two_ne_zero
  refine ⟨⟨fun h => ?_, fun h => ?_⟩, ⟨fun h => ?_, fun h => ?_⟩, ⟨fun h => ?_, fun h => ?_⟩⟩
  · rw [hM, hK, show M * Q * W * (P * K) = M * (Q * W * P) * K by simp only [Matrix.mul_assoc], h,
      Matrix.mul_zero, Matrix.zero_mul]
  · have e : Q * ((1 + I • complexStructure4) * W * (1 - I • complexStructure4)) * P = (2 : ℂ) • (2 : ℂ) • (Q * W * P) := by
      rw [show Q * ((1 + I • complexStructure4) * W * (1 - I • complexStructure4)) * P = Q * (1 + I • complexStructure4) * W * ((1 - I • complexStructure4) * P) by
        simp only [Matrix.mul_assoc], hQMul, hPMul]
      simp only [Matrix.smul_mul, Matrix.mul_smul]
    rw [h, Matrix.mul_zero, Matrix.zero_mul] at e
    simpa [h2] using e.symm
  · rw [hM, Matrix.mul_assoc, h, Matrix.mul_zero]
  · have e : Q * ((1 + I • complexStructure4) * W) = (2 : ℂ) • (Q * W) := by
      rw [← Matrix.mul_assoc, hQMul, Matrix.smul_mul]
    rw [h, Matrix.mul_zero] at e
    simpa [h2] using e.symm
  · rw [hK, ← Matrix.mul_assoc, h, Matrix.zero_mul]
  · have e : W * (1 - I • complexStructure4) * P = (2 : ℂ) • (W * P) := by
      rw [Matrix.mul_assoc, hPMul, Matrix.mul_smul]
    rw [h, Matrix.zero_mul] at e
    simpa [h2] using e.symm

private def tensorLinearMap (v : TensorMatrix g ℂ) : MatrixFamily g ℂ →ₗ[ℂ] MatrixFamily g ℂ where
  toFun := map_mem2 v
  map_add' A B := by ext i j; simp [map_mem2, mul_add, Finset.sum_add_distrib]
  map_smul' c A := by ext i j; simp [map_mem2, Finset.mul_sum, mul_left_comm]

private lemma toC_sub2 (A B : MatrixFamily g ℝ) : toC (A - B) = toC A - toC B := by
  ext i j; simp [toC]

private lemma toC_injective2 : Function.Injective (toC : MatrixFamily g ℝ → MatrixFamily g ℂ) :=
  Matrix.map_injective ofReal_injective

private lemma eq_toC_re_add_I_im (X : MatrixFamily g ℂ) : X = toC (X.map re) + I • toC (X.map im) := by
  ext i j; apply Complex.ext <;> simp [toC]

private lemma tensorApply_intCast_toC (v : TensorMatrix g ℤ) (U : MatrixFamily g ℝ) :
    tensorLinearMap (v.map (Int.cast : ℤ → ℂ)) (toC U) = toC (map_mem2 (v.map (Int.cast : ℤ → ℝ)) U) := by
  ext i j; simp [tensorLinearMap, map_mem2, toC]

private lemma complex_commute_iff_real_commute (v : TensorMatrix g ℤ) (J : MatrixFamily g ℝ) :
    (∀ X, tensorLinearMap (v.map (Int.cast : ℤ → ℂ)) ((1 + I • toC J) * X - X * (1 + I • toC J)) =
      (1 + I • toC J) * tensorLinearMap (v.map (Int.cast : ℤ → ℂ)) X -
        tensorLinearMap (v.map (Int.cast : ℤ → ℂ)) X * (1 + I • toC J)) ↔
    ∀ Y, map_mem2 (v.map (Int.cast : ℤ → ℝ)) (J * Y - Y * J) =
      J * map_mem2 (v.map (Int.cast : ℤ → ℝ)) Y - map_mem2 (v.map (Int.cast : ℤ → ℝ)) Y * J := by
  have hCommId : ∀ X : MatrixFamily g ℂ,
      (1 + I • toC J) * X - X * (1 + I • toC J) = I • (toC J * X - X * toC J) := by
    intro X
    simp only [add_mul, mul_add, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, smul_sub]
    abel
  have hD : ∀ U : MatrixFamily g ℝ, toC J * toC U - toC U * toC J = toC (J * U - U * J) := by
    intro U; rw [toC_sub2, toC_mul7, toC_mul7]
  have hsplit : ∀ A B : MatrixFamily g ℂ,
      toC J * (A + I • B) - (A + I • B) * toC J = (toC J * A - A * toC J) + I • (toC J * B - B * toC J) := by
    intro A B
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_sub]
    abel
  simp only [hCommId, map_smul]
  constructor
  · intro h Y
    have h' := smul_right_injective (MatrixFamily g ℂ) I_ne_zero (h (toC Y))
    simp only [hD, tensorApply_intCast_toC] at h'
    exact toC_injective2 h'
  · intro h X
    congr 1
    rw [eq_toC_re_add_I_im X, hsplit, map_add, map_smul, map_add, map_smul, hD, hD, tensorApply_intCast_toC, tensorApply_intCast_toC,
      tensorApply_intCast_toC, tensorApply_intCast_toC, hsplit, hD, hD, h, h]

theorem projection_characterizes_domain : TorsionCriterion := by
  intro g 𝔩 N v τ₀ h₀ hP τ hτ
  set J := hcLe2 τ with hJDef2
  set E := tensorLinearMap (v.map (Int.cast : ℤ → ℂ)) with hEDef19
  set L : MatrixFamily g ℂ := 1 + I • toC J with hLDef
  have hJSq : J * J = -1 := ((complex_structure_properties g).1 τ hτ).1
  have hToCJSq : toC J * toC J = -1 := by
    rw [← toC_mul7, hJSq]; ext i j; simp [toC, Matrix.one_apply]; split_ifs <;> simp
  have hL2 : L * L = L + L := by
    simp only [hLDef, add_mul, mul_add, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, hToCJSq,
      smul_add, smul_smul, I_mul_I]
    module
  have hR : (1 + 1 - L : MatrixFamily g ℂ) = 1 - I • toC J := by rw [hLDef]; abel
  have hConjL : conjMatrixHom g L = 1 + 1 - L := by
    rw [hR]; ext i j; simp [hLDef, toC, conjMatrixHom, Matrix.one_apply]; ring
  have hConjE : ∀ X, conjMatrixHom g (E X) = E (conjMatrixHom g X) := by
    intro X; ext i j; simp [hEDef19, tensorLinearMap, map_mem2, conjMatrixHom]
  obtain ⟨hQJ, hJP, hM, hK⟩ := quotient_inclusion_eigen τ hτ
  have hf1 : ∀ W, (periodGraphQuotient τ * W * periodGraphInclusion τ = 0 ↔ L * W * (1 - I • toC J) = 0) :=
    fun W => (projector_kernel_iff _ _ _ hQJ hJP hM hK W).1
  have hf2 : ∀ W, (periodGraphQuotient τ * W = 0 ↔ L * W = 0) := fun W => (projector_kernel_iff _ _ _ hQJ hJP hM hK W).2.1
  have hKerIff : ∀ W, (W * periodGraphInclusion τ = 0 ↔ W * (1 - I • toC J) = 0) :=
    fun W => (projector_kernel_iff _ _ _ hQJ hJP hM hK W).2.2
  have hK0 : PreservesPeriodFlag (v.map (Int.cast : ℤ → ℂ)) τ ↔
      (∀ X, L * X * (1 + 1 - L) = 0 → L * E X * (1 + 1 - L) = 0) ∧
      (∀ X, L * X = 0 → X * (1 + 1 - L) = 0 → L * E X = 0 ∧ E X * (1 + 1 - L) = 0) := by
    rw [hR]
    simp only [PreservesPeriodFlag, hf1, hf2, hKerIff]
    exact ⟨fun h => ⟨fun X hX => (h X).1 hX, fun X h1 h2 => (h X).2 ⟨h1, h2⟩⟩,
      fun h X => ⟨h.1 X, fun hX => h.2 X hX.1 hX.2⟩⟩
  have h5 := (projection_structure_bounds g 𝔩 τ₀ h₀).2.2.2.2.2 N v hP
  rw [hK0]
  constructor
  · rintro ⟨h0, h1⟩
    have hc := (complex_commute_iff_real_commute v J).1 (commute_of_block_preservation L E hL2 hConjL hConjE h0 h1)
    refine ⟨hτ, h₀.2.1, fun A hA => ?_⟩
    have hY : toR A ∈ project2 𝔩 := Submodule.subset_span ⟨A, hA, rfl⟩
    have hN : (N : ℝ) ≠ 0 := by exact_mod_cast hP.1.ne'
    have hYProp := h5.2.1 _ hY
    have key : J * toR A - toR A * J =
        (N : ℝ)⁻¹ • map_mem2 (v.map (Int.cast : ℤ → ℝ)) (J * toR A - toR A * J) := by
      rw [hc, hYProp, mul_smul_comm, smul_mul_assoc, ← smul_sub, smul_smul, inv_mul_cancel₀ hN, one_smul]
    rw [key]
    exact Submodule.smul_mem _ _ (h5.1 _)
  · intro hN
    exact block_preservation_of_commute L E hL2 ((complex_commute_iff_real_commute v J).2 ((projection_structure_bounds g 𝔩 τ hN).2.2.2.2.2 N v hP).2.2.2)

end Siegel2
