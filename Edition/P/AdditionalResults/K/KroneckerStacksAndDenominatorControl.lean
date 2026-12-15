/- Reading edition
Stacks matrix families into tall matrices interacting with Kronecker products, builds
integral symplectic frames, and tracks powers of a denominator to show conjugated
congruence data becomes integral.
-/

import P.PureShimura.I.IntegralRationalMatrices

set_option autoImplicit false
noncomputable section
namespace TorsionPoints2.P.IntegralMatrixLifts
open Matrix PureShimura2.HasPermutationExpansion
open scoped Kronecker

section
variable {ι μ ν R : Type} [CommRing R]
def stackBlocks (φ : EightIndex → Matrix ι μ R) : Matrix (ι × EightIndex) μ R := of fun a c => φ a.2 a.1 c
theorem stack_mul [Fintype μ] (φ : EightIndex → Matrix ι μ R) (u : Matrix μ ν R) : stackBlocks φ * u = stackBlocks fun b => φ b * u := rfl
variable [Fintype ι]
theorem kron_one_mul_stack (x : Matrix ι ι R) (φ : EightIndex → Matrix ι μ R) : x ⊗ₖ (1 : Matrix EightIndex EightIndex R) * stackBlocks φ = stackBlocks fun b => x * φ b := by
  ext a c; simp only [stackBlocks, mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, of_apply, one_apply, mul_ite, ite_mul, mul_one, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
theorem stack_transpose_mul_stack (φ : EightIndex → Matrix ι μ R) (ψ : EightIndex → Matrix ι ν R) : (stackBlocks φ)ᵀ * stackBlocks ψ = ∑ b, (φ b)ᵀ * ψ b := by
  ext a c; simp only [stackBlocks, mul_apply, Fintype.sum_prod_type_right, transpose_apply, of_apply, Matrix.sum_apply]
variable [DecidableEq ι]
variable (ι) in
def stackedScalars (v : EightIndex → R) : Matrix (ι × EightIndex) ι R := stackBlocks fun b => v b • 1
theorem kron_one_mul_diagStack (x : Matrix ι ι R) (v : EightIndex → R) : x ⊗ₖ (1 : Matrix EightIndex EightIndex R) * stackedScalars ι v = stackedScalars ι v * x := by
  simp only [stackedScalars, kron_one_mul_stack, stack_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul]
theorem transpose_mul_kronecker_one (x : Matrix ι ι R) (v : EightIndex → R) : (stackedScalars ι v)ᵀ * x ⊗ₖ (1 : Matrix EightIndex EightIndex R) = x * (stackedScalars ι v)ᵀ := by
  have := congrArg transpose (kron_one_mul_diagStack xᵀ v)
  rwa [transpose_mul, transpose_mul, kronecker_transpose, transpose_transpose, transpose_one] at this
end

variable {ι : Type} [Fintype ι] [DecidableEq ι]
theorem exists_integral_symplectic_frame (S S' : Matrix ι ι ℚ) (z : Wi2 S) (h : Sᵀ = -S) (hi : S' * S = 1) :
    ∃ (G : ℕ) (Q : Matrix (ι × EightIndex) (Fin G ⊕ Fin G) ℚ) (Q' : Matrix (Fin G ⊕ Fin G) (ι × EightIndex) ℚ) (v w : EightIndex → ℚ),
      Q * Q' = 1 ∧ Q' * Q = 1 ∧ Qᵀ * (S ⊗ₖ (1 : Matrix EightIndex EightIndex ℚ)) * Q = J (Fin G) ℚ ∧
      (∀ x : Matrix ι ι ℚ, Wi2 x → Wi2 (S * x * S') → Wi2 (Q' * (x ⊗ₖ (1 : Matrix EightIndex EightIndex ℚ)) * Q)) ∧
      Wi2 Q' ∧ Wi2 (Q' * stackedScalars ι v) ∧ Wi2 ((stackedScalars ι w)ᵀ * Q) ∧ (stackedScalars ι w)ᵀ * stackedScalars ι v = (1 : Matrix ι ι ℚ) := by
  obtain ⟨n, hn, hnSpec⟩ := exists_nat_smul_is_integral S'
  obtain ⟨s, rfl⟩ : ∃ s, n = s + 1 := ⟨n - 1, by omega⟩
  obtain ⟨p₁, p₂, q₁, q₂, ⟨hTraceBounds, topGram, hRatioBound, derivFourthPow⟩, t1, t2, hAdTripleZero, hZilberPink, hAllStatements, hBothFinite, integralityData, -, t9⟩ := exists_integral_projection_system s
  generalize ((s + 1 : ℕ) : ℚ) = n at hnSpec hBothFinite integralityData
  have hi' : S * S' = 1 := mul_eq_one_comm.1 hi
  have a2 : S'ᵀ * S = -1 := by
    rw [← neg_eq_iff_eq_neg, ← mul_neg, ← h, ← transpose_mul, hi', transpose_one]
  have a3 : S' * Sᵀ = -1 := by rw [h, mul_neg, hi]
  obtain ⟨P, hP⟩ : ∃ P, P = S' ⊗ₖ p₁ + (1 : Matrix ι ι ℚ) ⊗ₖ p₂ := ⟨_, rfl⟩
  obtain ⟨P', hP'⟩ : ∃ P', P' = S ⊗ₖ q₁ + (1 : Matrix ι ι ℚ) ⊗ₖ q₂ := ⟨_, rfl⟩
  have d : ∀ x : Matrix ι ι ℚ, P' * (x ⊗ₖ (1 : Matrix EightIndex EightIndex ℚ)) * P = (S * x * S') ⊗ₖ q₁ + x ⊗ₖ p₂ := fun x => by
    simp only [hP, hP', add_mul, mul_add, ← mul_kronecker_mul, mul_one, one_mul, t1, t2, hAdTripleZero, hZilberPink, kronecker_zero,
      add_zero, zero_add]
  have d1 : P' * P = 1 := by
    have := d 1
    rwa [one_kronecker_one, mul_one, mul_one, hi', ← kronecker_add, hAllStatements, one_kronecker_one] at this
  have d2 : P * P' = 1 := mul_eq_one_comm.1 d1
  have e1 : Pᵀ * (S ⊗ₖ (1 : Matrix EightIndex EightIndex ℚ)) * P = (-1 * (n • S')) ⊗ₖ q₁ + (-1 : Matrix ι ι ℚ) ⊗ₖ (p₁ᵀ * p₂) +
      (1 : Matrix ι ι ℚ) ⊗ₖ (p₂ᵀ * p₁) + S ⊗ₖ (p₂ᵀ * p₂) := by
    simp only [hP, transpose_add, kronecker_transpose, transpose_one, add_mul, mul_add, ← mul_kronecker_mul, mul_one, one_mul, a2, hi', hBothFinite,
      kronecker_smul, smul_kronecker, mul_smul_comm]
    abel
  have e2 : P' * (S' ⊗ₖ (1 : Matrix EightIndex EightIndex ℚ)) * P'ᵀ = Sᵀ ⊗ₖ (q₁ * q₁ᵀ) + (1 : Matrix ι ι ℚ) ⊗ₖ (q₁ * q₂ᵀ) +
      (-1 : Matrix ι ι ℚ) ⊗ₖ (q₂ * q₁ᵀ) + (n • S') ⊗ₖ p₂ := by
    simp only [hP', transpose_add, kronecker_transpose, transpose_one, add_mul, mul_add, ← mul_kronecker_mul, mul_one, one_mul, a3, hi', integralityData,
      kronecker_smul, smul_kronecker]
    abel
  obtain ⟨G, R, R', r1, r2, hImageEq, hEvalFour, hRAux⟩ := exists_integral_symplectic_basis2 (Pᵀ * (S ⊗ₖ (1 : Matrix EightIndex EightIndex ℚ)) * P)
    (P' * (S' ⊗ₖ (1 : Matrix EightIndex EightIndex ℚ)) * P'ᵀ)
    (by rw [e1]; exact ((((is_integral_one.neg2.mul hnSpec).tensor2 hRatioBound).add (is_integral_one.neg2.tensor2 (hTraceBounds.translateWitt.mul topGram))).add
      (is_integral_one.tensor2 (topGram.translateWitt.mul hTraceBounds))).add (z.tensor2 (topGram.translateWitt.mul topGram)))
    (by rw [e2]; exact (((z.translateWitt.tensor2 (hRatioBound.mul hRatioBound.translateWitt)).add (is_integral_one.tensor2 (hRatioBound.mul derivFourthPow.translateWitt))).add
      (is_integral_one.neg2.tensor2 (derivFourthPow.mul hRatioBound.translateWitt))).add (hnSpec.tensor2 topGram))
    (by
      have : (-S) ⊗ₖ (1 : Matrix EightIndex EightIndex ℚ) = -(S ⊗ₖ (1 : Matrix EightIndex EightIndex ℚ)) := by ext i j; simp
      rw [transpose_mul, transpose_mul, transpose_transpose, kronecker_transpose, h, transpose_one, this, neg_mul, mul_neg, mul_assoc])
    (by
      rw [mul_assoc _ P'ᵀ, mul_assoc Pᵀ, ← mul_assoc P'ᵀ, ← transpose_mul, d2, transpose_one, one_mul, mul_assoc P',
        ← mul_assoc (S' ⊗ₖ _), ← mul_kronecker_mul, hi, mul_one, one_kronecker_one, one_mul, d1])
  have hIntegral : Wi2 (R' * P') := r2.mul (hP' ▸ (z.tensor2 hRatioBound).add (is_integral_one.tensor2 derivFourthPow))
  refine ⟨G, P * R, R' * P', fun b => p₂ b (.inr 0), q₂ (.inr 0), ?_, ?_, ?_, fun x x1 hxMem => ?_, hIntegral,
    hIntegral.mul fun a c => mul_mem (topGram _ _) (is_integral_one _ _), ?_, ?_⟩
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc R, hImageEq, one_mul, d2]
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc P', d1, Matrix.one_mul, hEvalFour]
  · rw [← hRAux, transpose_mul]; simp only [Matrix.mul_assoc]
  · have := (r2.mul ((hxMem.tensor2 hRatioBound).add (x1.tensor2 topGram))).mul r1
    rw [← d] at this; simpa only [Matrix.mul_assoc] using this
  · have e : (stackedScalars ι (q₂ (.inr 0)))ᵀ = ((1 : Matrix ι ι ℚ) ⊗ₖ q₂).submatrix (·, .inr 0) id := by
      ext a c; simp [stackedScalars, stackBlocks, one_apply, eq_comm]
    have f : (1 : Matrix ι ι ℚ) ⊗ₖ q₂ * P = (1 : Matrix ι ι ℚ) ⊗ₖ p₂ := by
      simp only [hP, mul_add, ← mul_kronecker_mul, hAdTripleZero, hZilberPink, kronecker_zero, zero_add, one_mul]
    rw [← Matrix.mul_assoc, e]
    exact ((f ▸ is_integral_one.tensor2 topGram : Wi2 ((1 : Matrix ι ι ℚ) ⊗ₖ q₂ * P)).scaleChain (·, .inr 0) id).mul r1
  · rw [stackedScalars, stackedScalars, stack_transpose_mul_stack]
    simp only [transpose_smul, transpose_one, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, smul_smul, ← Finset.sum_smul]
    rw [← hZilberPink, mul_apply] at t9
    simp only [mul_comm (p₂ _ _), t9, one_smul]

section
variable {a b c d : Type} {D : ℕ} {n m : ℤ}
def V (D : ℕ) (n : ℤ) (A : Matrix a b ℚ) : Prop := Wi2 ((D : ℚ) ^ n • A)
theorem zero_iff_integral {A : Matrix a b ℚ} : V D 0 A ↔ Wi2 A := by rw [V, zpow_zero, one_smul]
theorem V.sub2 {A B : Matrix a b ℚ} (h : V D n A) (k : V D n B) : V D n (A - B) := by rw [V, smul_sub]; exact Wi2.sub2 h k
theorem V.translateWitt {A : Matrix a b ℚ} (h : V D n A) : V D n Aᵀ := Wi2.translateWitt h
theorem V.scaleChain {A : Matrix a b ℚ} (h : V D n A) (e : c → a) (f : d → b) : V D n (A.submatrix e f) := Wi2.scaleChain h e f
theorem V.mul [Fintype b] (o : 0 < D) {A : Matrix a b ℚ} {B : Matrix b c ℚ} (h : V D n A) (k : V D m B) : V D (n + m) (A * B) := by
  have := Wi2.mul h k
  rwa [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← zpow_add₀ (Nat.cast_ne_zero.2 o.ne')] at this
theorem V.integral_of_nonpos (o : 0 < D) {A : Matrix a b ℚ} (h : V D n A) (l : n ≤ 0) : Wi2 A := by
  obtain ⟨k, rfl⟩ := Int.exists_eq_neg_ofNat l
  have := Wi2.smul h (D ^ k)
  rwa [smul_smul, Nat.cast_pow, ← zpow_natCast, ← zpow_add₀ (Nat.cast_ne_zero.2 o.ne'), add_neg_cancel, zpow_zero, one_smul] at this
theorem exists_denominator_clearing2 [Fintype a] [Fintype b] (A : Matrix a b ℚ) : ∃ n > 0, ∀ D, n ∣ D → V D 1 A := by
  obtain ⟨n, o, z⟩ := exists_nat_smul_is_integral A
  refine ⟨n, o, ?_⟩
  rintro _ ⟨k, rfl⟩
  have := z.smul k
  rwa [V, zpow_one, Nat.cast_mul, mul_comm, ← smul_smul]
theorem congruence_scaled_cast (o : 0 < D) {N : ℕ} (h : D ^ 3 ∣ N) {A B : Matrix a b ℤ} (k : ∀ i j, (N : ℤ) ∣ (A - B) i j) : V D (-3) (height_mul2 A - height_mul2 B) := fun i j => by
  obtain ⟨t, e⟩ := (Int.natCast_dvd_natCast.2 h).trans (k i j)
  refine ⟨t, ?_⟩
  have e' := congrArg (Int.cast : ℤ → ℚ) e
  have : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.2 o.ne'
  simp only [Matrix.sub_apply, Int.cast_sub, Int.cast_mul, Int.cast_natCast, Nat.cast_pow, Int.cast_pow] at e'
  simp only [Matrix.smul_apply, Matrix.sub_apply, height_mul2, map_apply, e', smul_eq_mul, eq_intCast]
  field_simp
def local_rules (A : Matrix a b ℚ) : Matrix a b ℝ := A.map (Rat.cast : ℚ → ℝ)
theorem ratCast_mul2 [Fintype b] (A : Matrix a b ℚ) (B : Matrix b c ℚ) : local_rules (A * B) = local_rules A * local_rules B := Matrix.map_mul (f := Rat.castHom ℝ)
theorem ratCast_one [DecidableEq a] : local_rules (1 : Matrix a a ℚ) = 1 := Matrix.map_one _ Rat.cast_zero Rat.cast_one
theorem rat_cast_diagStack (v : EightIndex → ℚ) : local_rules (stackedScalars ι v) = stackedScalars ι fun b => (v b : ℝ) := by
  ext i j; simp only [local_rules, stackedScalars, stackBlocks, map_apply, of_apply, Matrix.smul_apply, one_apply, smul_eq_mul]; split_ifs <;> simp
end

theorem deep {μ : Type} [Fintype μ] {D : ℕ} (o : 0 < D) {S S' r r' : Matrix ι ι ℚ} {Φ : Matrix (ι × EightIndex) μ ℚ} {Ψ : Matrix μ (ι × EightIndex) ℚ} {U : Matrix μ μ ℚ} {k : ℤ}
    (i : S * S' = 1) (j : Φ * Ψ = 1) (evalPoint2 : Wi2 S) (hWr2 : Wi2 r) (hW11 : Wi2 r') (vS : V D 1 S') (hV9 : V D 1 Ψ) (c1 : V D (-2) (Φ * U - r ⊗ₖ (1 : Matrix EightIndex EightIndex ℚ) * Φ))
    (c2 : V D (-3) (Uᵀ * (Φᵀ * S ⊗ₖ (1 : Matrix EightIndex EightIndex ℚ) * Φ) * U - k • (Φᵀ * S ⊗ₖ (1 : Matrix EightIndex EightIndex ℚ) * Φ))) (hInverse12 : V D (-3) (r * r' - 1)) :
    V D (-1) (Φ * U * Ψ - r ⊗ₖ (1 : Matrix EightIndex EightIndex ℚ)) ∧ Wi2 (S * r * S') := by
  have y : V D (-1) (Φ * U * Ψ - r ⊗ₖ (1 : Matrix EightIndex EightIndex ℚ)) := by
    have := c1.mul o hV9
    rwa [Matrix.sub_mul, Matrix.mul_assoc _ Φ, j, Matrix.mul_one] at this
  have x : V D (-1) ((Φ * U * Ψ)ᵀ * S ⊗ₖ (1 : Matrix EightIndex EightIndex ℚ) * (Φ * U * Ψ) - k • S ⊗ₖ (1 : Matrix EightIndex EightIndex ℚ)) := by
    have : V D (-1) _ := (hV9.translateWitt.mul o c2).mul o hV9
    have e : Ψᵀ * (Φᵀ * S ⊗ₖ (1 : Matrix EightIndex EightIndex ℚ) * Φ) * Ψ = S ⊗ₖ (1 : Matrix EightIndex EightIndex ℚ) := by
      rw [Matrix.mul_assoc, Matrix.mul_assoc, j, Matrix.mul_one, ← Matrix.mul_assoc, ← transpose_mul, j, transpose_one, Matrix.one_mul]
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, e] at this
    simpa only [transpose_mul, Matrix.mul_assoc] using this
  generalize Φ * U * Ψ = X at x y
  have hOneTensor := hWr2.tensor2 (is_integral_one (a := EightIndex))
  have hXIntegral : Wi2 X := sub_add_cancel X _ ▸ (y.integral_of_nonpos o (by omega)).add hOneTensor
  have hVZero : V D 0 _ := zero_iff_integral.2 (evalPoint2.tensor2 (is_integral_one (a := EightIndex)))
  have w := ((x.sub2 ((y.translateWitt.mul o hVZero).mul o (zero_iff_integral.2 hXIntegral))).sub2 (((zero_iff_integral.2 hOneTensor.translateWitt).mul o hVZero).mul o y)).scaleChain (·, .inr 0) (·, .inr 0)
  have e : Xᵀ * S ⊗ₖ (1 : Matrix EightIndex EightIndex ℚ) * X - k • S ⊗ₖ (1 : Matrix EightIndex EightIndex ℚ) - (X - r ⊗ₖ 1)ᵀ * S ⊗ₖ (1 : Matrix EightIndex EightIndex ℚ) * X -
      (r ⊗ₖ (1 : Matrix EightIndex EightIndex ℚ))ᵀ * S ⊗ₖ (1 : Matrix EightIndex EightIndex ℚ) * (X - r ⊗ₖ 1) = (rᵀ * S * r) ⊗ₖ (1 : Matrix EightIndex EightIndex ℚ) - k • S ⊗ₖ (1 : Matrix EightIndex EightIndex ℚ) := by
    rw [show (rᵀ * S * r) ⊗ₖ (1 : Matrix EightIndex EightIndex ℚ) = (r ⊗ₖ (1 : Matrix EightIndex EightIndex ℚ))ᵀ * S ⊗ₖ (1 : Matrix EightIndex EightIndex ℚ) * r ⊗ₖ (1 : Matrix EightIndex EightIndex ℚ) by
      simp only [kronecker_transpose, transpose_one, ← mul_kronecker_mul, mul_one], transpose_sub]
    noncomm_ring
  rw [e, show ((rᵀ * S * r) ⊗ₖ (1 : Matrix EightIndex EightIndex ℚ) - k • S ⊗ₖ (1 : Matrix EightIndex EightIndex ℚ)).submatrix (·, Sum.inr 0) (·, Sum.inr 0) = rᵀ * S * r - k • S by
    ext a b; simp only [submatrix_apply, Matrix.sub_apply, Matrix.smul_apply, kroneckerMap_apply, one_apply_eq, mul_one]] at w
  have hSmulIntegral : Wi2 (k • r'ᵀ) := fun a b => zsmul_mem (hW11 b a) k
  have := (((((zero_iff_integral.2 hW11.translateWitt).mul o w).mul o vS).integral_of_nonpos o (by omega)).add hSmulIntegral).sub2 ((((hInverse12.translateWitt.mul o (zero_iff_integral.2 evalPoint2)).mul o (zero_iff_integral.2 hWr2)).mul o vS).integral_of_nonpos o (by omega))
  refine ⟨y, ?_⟩
  convert this using 1
  rw [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, mul_assoc r'ᵀ S, i, mul_one, transpose_sub, transpose_mul, transpose_one]
  noncomm_ring

theorem exists_symplectic_conjugate_integral {E : Matrix ι ι ℚ} {h : ℕ} (hh : h = 4 * Fintype.card ι) {φ : Fin 8 → Matrix ι (Fin h ⊕ Fin h) ℤ} (hE : Eᵀ = -E) (hIndexJ : ∑ i, (height_mul2 (φ i))ᵀ * E * height_mul2 (φ i) = J (Fin h) ℚ) :
    ∃ α ∈ symplecticGroup (Fin h) ℚ, (∃ (a : Matrix (Fin h ⊕ Fin h) ι ℤ) (b : Matrix ι (Fin h ⊕ Fin h) ℤ), b * a = 1 ∧ ∀ (j : Matrix ι ι ℝ) (x y : Matrix (Fin h ⊕ Fin h) (Fin h ⊕ Fin h) ℝ),
      (∀ i, local_rules (height_mul2 (φ i)) * x = j * local_rules (height_mul2 (φ i))) → local_rules α * x = y * local_rules α → local_rules (height_mul2 a) * j = y * local_rules (height_mul2 a) ∧ local_rules (height_mul2 b) * y = j * local_rules (height_mul2 b)) ∧
    ∃ N₀ > 0, ∀ N : ℕ, N₀ ∣ N → ∀ (U : Matrix (Fin h ⊕ Fin h) (Fin h ⊕ Fin h) ℤ) (r r' : Matrix ι ι ℤ) (c : ℤ), (∀ i a b, (N : ℤ) ∣ (φ i * U - r * φ i) a b) →
      (∀ a b, (N : ℤ) ∣ (Uᵀ * J (Fin h) ℤ * U - c • J (Fin h) ℤ) a b) → (∀ a b, (N : ℤ) ∣ (r * r' - 1) a b) → Wi2 (α * height_mul2 U * α⁻¹) := by
  obtain ⟨m, m0, hmClear⟩ := exists_nat_smul_is_integral E
  have m0' : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.2 m0.ne'
  obtain ⟨S, hS⟩ : ∃ S, S = (m : ℚ) • (m : ℚ) • E := ⟨_, rfl⟩
  have evalPoint2 : Wi2 S := hS ▸ hmClear.smul m
  obtain ⟨e⟩ : Nonempty (EightIndex ≃ Fin 8) := ⟨finSumFinEquiv⟩
  obtain ⟨Φ, hΦ⟩ : ∃ Φ, Φ = (m : ℚ)⁻¹ • height_mul2 (stackBlocks fun b => φ (e b)) := ⟨_, rfl⟩
  have f1 : Φᵀ * S ⊗ₖ (1 : Matrix EightIndex EightIndex ℚ) * Φ = J _ ℚ := by
    rw [← hIndexJ, ← e.sum_comp, hΦ, hS]
    simp only [transpose_smul, smul_kronecker, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_assoc]
    rw [show height_mul2 (stackBlocks fun b => φ (e b)) = stackBlocks fun b => height_mul2 (φ (e b)) from rfl, kron_one_mul_stack, stack_transpose_mul_stack]
    convert one_smul ℚ _ using 2
    field_simp
  obtain ⟨Ψ, hΨ⟩ : ∃ Ψ, Ψ = -J (Fin h) ℚ * Φᵀ * S ⊗ₖ (1 : Matrix EightIndex EightIndex ℚ) := ⟨_, rfl⟩
  have f2 : Ψ * Φ = 1 := by rw [hΨ, Matrix.mul_assoc (-J _ ℚ), Matrix.mul_assoc (-J _ ℚ), f1, neg_mul, J_squared, neg_neg]
  have hPhiPsi : Φ * Ψ = 1 := (mul_eq_one_comm_of_equiv (Fintype.equivOfCardEq (by simp [hh]; ring))).1 f2
  obtain ⟨S', hSLeftInv⟩ : ∃ S' : Matrix ι ι ℚ, S' * S = 1 := ⟨(Φ * (-J (Fin h) ℚ * Φᵀ)).submatrix (·, .inr 0) (·, .inr 0), by
    rw [hΨ, ← Matrix.mul_assoc] at hPhiPsi
    generalize Φ * (-J (Fin h) ℚ * Φᵀ) = T at hPhiPsi
    ext a b
    simpa [mul_apply, Fintype.sum_prod_type, one_apply, -Fintype.sum_sum_type] using congrFun (congrFun hPhiPsi (a, .inr 0)) (b, .inr 0)⟩
  obtain ⟨G, Q, Q', v, w, hBoundedDef, hScalarsFormula, hAdEqNeg, fourCoordTensor, hJacobianDef, hBoundedEquiv, hMulBound, hBoundedApproach⟩ := exists_integral_symplectic_frame S S' evalPoint2 (by rw [hS, transpose_smul, transpose_smul, hE, smul_neg, smul_neg]) hSLeftInv
  obtain rfl : G = h := by
    have := trace_mul_comm Q Q'
    rw [hBoundedDef, hScalarsFormula, trace_one, trace_one, Nat.cast_inj] at this
    simp at this; omega
  have hQPhiPsiQ : Q' * Φ * (Ψ * Q) = 1 := by rw [Matrix.mul_assoc, ← Matrix.mul_assoc Φ, hPhiPsi, Matrix.one_mul, hScalarsFormula]
  refine ⟨Q' * Φ, SymplecticGroup.mem_iff'.2 ?_, ?_, ?_⟩
  · have : Q * (Q' * Φ) = Φ := by rw [← Matrix.mul_assoc, hBoundedDef, Matrix.one_mul]
    rw [← this, transpose_mul] at f1
    conv_lhs => rw [← hAdEqNeg]
    simpa only [Matrix.mul_assoc] using f1
  · obtain ⟨a, ha⟩ := hBoundedEquiv.ex
    obtain ⟨b, hb⟩ := hMulBound.ex
    refine ⟨a, b, cast_injective6 (by rw [cast_int_mul, ha, hb, cast_int_one, Matrix.mul_assoc, ← Matrix.mul_assoc Q, hBoundedDef, Matrix.one_mul, hBoundedApproach]), fun j x y hj s2 => ?_⟩
    have g1 : local_rules Φ * x = j ⊗ₖ (1 : Matrix EightIndex EightIndex ℝ) * local_rules Φ := by
      rw [show local_rules Φ = (m : ℝ)⁻¹ • stackBlocks fun b => local_rules (height_mul2 (φ (e b))) by rw [hΦ]; ext; simp [local_rules, height_mul2, stackBlocks], Matrix.smul_mul, Matrix.mul_smul, kron_one_mul_stack, stack_mul]
      simp only [hj]
    have g2 : y = local_rules Q' * (j ⊗ₖ (1 : Matrix EightIndex EightIndex ℝ) * local_rules Q) := by
      rw [← mul_one y, ← ratCast_one, ← hQPhiPsiQ, ratCast_mul2, ← mul_assoc, ← s2, ratCast_mul2, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc (local_rules Φ), g1, Matrix.mul_assoc,
        ← ratCast_mul2, ← Matrix.mul_assoc Φ, hPhiPsi, Matrix.one_mul]
    constructor
    · rw [g2, ha, Matrix.mul_assoc, Matrix.mul_assoc, ← ratCast_mul2, ← Matrix.mul_assoc Q, hBoundedDef, Matrix.one_mul, ratCast_mul2, rat_cast_diagStack, kron_one_mul_diagStack, Matrix.mul_assoc]
    · rw [g2, hb, ← Matrix.mul_assoc, ← ratCast_mul2, Matrix.mul_assoc _ Q, hBoundedDef, Matrix.mul_one, ratCast_mul2, show local_rules (stackedScalars ι w)ᵀ = (local_rules (stackedScalars ι w))ᵀ from rfl, rat_cast_diagStack,
        ← Matrix.mul_assoc, transpose_mul_kronecker_one, Matrix.mul_assoc]
  obtain ⟨n1, hOneLeN, v1⟩ := exists_denominator_clearing2 S'
  obtain ⟨denomPsi, hOneLeDenom2, v2⟩ := exists_denominator_clearing2 Ψ
  obtain ⟨denomQ, hOneLeCo, v3⟩ := exists_denominator_clearing2 Q
  obtain ⟨denomInv, hOneLeDenom, hClearedInt⟩ := exists_denominator_clearing2 ((m : ℚ)⁻¹ • (1 : Matrix (ι × EightIndex) (ι × EightIndex) ℚ))
  have o : 0 < n1 * denomPsi * denomQ * denomInv := by positivity
  refine ⟨_, pow_pos o 3, fun N hN U r r' c d1 d2 d3 => ?_⟩
  have c1 := (hClearedInt _ (Dvd.intro_left _ rfl)).mul o (congruence_scaled_cast o hN (A := (stackBlocks fun b => φ (e b)) * U) (B := r ⊗ₖ (1 : Matrix EightIndex EightIndex ℤ) * stackBlocks fun b => φ (e b)) fun a b => by
    rw [kron_one_mul_stack]; exact d1 (e a.2) a.1 b)
  rw [Matrix.smul_mul, Matrix.one_mul, smul_sub, cast_int_mul, cast_int_mul, ← Matrix.smul_mul, ← Matrix.mul_smul, ← hΦ,
    show height_mul2 (r ⊗ₖ (1 : Matrix EightIndex EightIndex ℤ)) = height_mul2 r ⊗ₖ (1 : Matrix EightIndex EightIndex ℚ) by rw [← cast_int_one]; ext; exact Int.cast_mul _ _] at c1
  have c2 := congruence_scaled_cast o hN d2
  rw [cast_int_mul, cast_int_mul, show height_mul2 (c • J (Fin G) ℤ) = c • height_mul2 (J (Fin G) ℤ) by ext; exact (Int.cast_mul _ _).trans (zsmul_eq_mul _ _).symm, cast_int_symplectic_form, ← f1] at c2
  have hInverse12 := congruence_scaled_cast o hN d3
  rw [cast_int_mul, cast_int_one] at hInverse12
  obtain ⟨y, z⟩ := deep o (mul_eq_one_comm.1 hSLeftInv) hPhiPsi evalPoint2 (is_integral_cast_int r) (is_integral_cast_int r') (v1 _ ⟨denomPsi * denomQ * denomInv, by ring⟩) (v2 _ ⟨n1 * denomQ * denomInv, by ring⟩) c1 c2 hInverse12
  have := ((((zero_iff_integral.2 hJacobianDef).mul o y).mul o (v3 _ ⟨n1 * denomPsi * denomInv, by ring⟩)).integral_of_nonpos o (by omega)).add (fourCoordTensor _ (is_integral_cast_int r) z)
  rw [Matrix.mul_sub, Matrix.sub_mul, sub_add_cancel] at this
  rw [inv_eq_right_inv hQPhiPsiQ]
  simpa only [Matrix.mul_assoc] using this
end TorsionPoints2.P.IntegralMatrixLifts
