/- Reading edition
Develops a predicate for rational matrices with integer entries, its closure under
algebraic operations, casting lemmas, and constructs integral symplectic normal forms and
Kronecker amplification witnesses.
-/

import P.PureShimura.I.IntegralSymplecticBasisExistence

set_option autoImplicit false
noncomputable section
namespace PureShimura2.HasPermutationExpansion
open Matrix
open scoped Kronecker
section
variable {a b c d : Type}
def Wi2 (A : Matrix a b ℚ) : Prop := ∀ i j, A i j ∈ (Int.castRingHom ℚ).range
def height_mul2 (A : Matrix a b ℤ) : Matrix a b ℚ := A.map (Int.cast : ℤ → ℚ)
theorem is_integral_cast_int (A : Matrix a b ℤ) : Wi2 (height_mul2 A) := fun i j => ⟨A i j, rfl⟩
theorem Wi2.ex {A : Matrix a b ℚ} (h : Wi2 A) : ∃ B, height_mul2 B = A := by
  choose B hB using h; exact ⟨Matrix.of B, by ext i j; exact hB i j⟩
theorem Wi2.add {A B : Matrix a b ℚ} (h : Wi2 A) (h' : Wi2 B) : Wi2 (A + B) := fun i j => add_mem (h i j) (h' i j)
theorem Wi2.sub2 {A B : Matrix a b ℚ} (h : Wi2 A) (h' : Wi2 B) : Wi2 (A - B) := fun i j => sub_mem (h i j) (h' i j)
theorem Wi2.neg2 {A : Matrix a b ℚ} (h : Wi2 A) : Wi2 (-A) := fun i j => neg_mem (h i j)
theorem Wi2.translateWitt {A : Matrix a b ℚ} (h : Wi2 A) : Wi2 Aᵀ := fun i j => h j i
theorem Wi2.scaleChain {A : Matrix a b ℚ} (h : Wi2 A) (e : c → a) (f : d → b) : Wi2 (A.submatrix e f) := fun _ _ => h _ _
theorem Wi2.smul {A : Matrix a b ℚ} (h : Wi2 A) (n : ℕ) : Wi2 ((n : ℚ) • A) := fun i j => mul_mem (natCast_mem _ n) (h i j)
theorem Wi2.mul [Fintype b] {A : Matrix a b ℚ} {B : Matrix b c ℚ} (h : Wi2 A) (h' : Wi2 B) : Wi2 (A * B) :=
  fun i j => sum_mem fun k _ => mul_mem (h i k) (h' k j)
theorem Wi2.tensor2 {A : Matrix a b ℚ} {B : Matrix c d ℚ} (h : Wi2 A) (h' : Wi2 B) : Wi2 (A ⊗ₖ B) :=
  fun _ _ => mul_mem (h _ _) (h' _ _)
theorem is_integral_zero : Wi2 (0 : Matrix a b ℚ) := fun _ _ => zero_mem _
theorem is_integral_one [DecidableEq a] : Wi2 (1 : Matrix a a ℚ) := fun i j => by
  rw [one_apply]; split_ifs
  exacts [one_mem _, zero_mem _]
theorem is_integral_from_blocks {A : Matrix a b ℚ} {B : Matrix a d ℚ} {C : Matrix c b ℚ} {D : Matrix c d ℚ} (h1 : Wi2 A) (h2 : Wi2 B)
    (h3 : Wi2 C) (h4 : Wi2 D) : Wi2 (fromBlocks A B C D) := by
  rintro (i | i) (j | j)
  exacts [h1 i j, h2 i j, h3 i j, h4 i j]
theorem exists_nat_smul_is_integral [Fintype a] [Fintype b] (A : Matrix a b ℚ) : ∃ n : ℕ, 0 < n ∧ Wi2 ((n : ℚ) • A) := by
  refine ⟨A.den, Nat.pos_of_ne_zero A.den_ne_zero, ?_⟩
  have h : (A.den : ℚ) ≠ 0 := by exact_mod_cast A.den_ne_zero
  rw [← (inv_smul_eq_iff₀ h).1 A.inv_denom_smul_num]; exact is_integral_cast_int _
theorem cast_int_mul [Fintype b] (A : Matrix a b ℤ) (B : Matrix b c ℤ) : height_mul2 (A * B) = height_mul2 A * height_mul2 B := by
  ext i j; simp [height_mul2, mul_apply]
theorem cast_int_one [DecidableEq a] : height_mul2 (1 : Matrix a a ℤ) = 1 := by ext i j; simp [height_mul2, one_apply]
theorem cast_int_add (A B : Matrix a b ℤ) : height_mul2 (A + B) = height_mul2 A + height_mul2 B := by ext i j; simp [height_mul2]
theorem cast_int_neg (A : Matrix a b ℤ) : height_mul2 (-A) = -height_mul2 A := by ext i j; simp [height_mul2]
theorem cast_int_nsmul (n : ℕ) (A : Matrix a b ℤ) : height_mul2 (n • A) = (n : ℚ) • height_mul2 A := by
  ext i j; rw [height_mul2, height_mul2, map_apply, Matrix.smul_apply, Matrix.smul_apply]; simp
theorem cast_injective6 {A B : Matrix a b ℤ} (h : height_mul2 A = height_mul2 B) : A = B := by
  ext i j; exact Int.cast_injective (congrFun (congrFun h i) j : (A i j : ℚ) = B i j)
theorem cast_int_symplectic_form [DecidableEq a] : height_mul2 (J a ℤ) = J a ℚ := by ext (i | i) (j | j) <;> simp [J, height_mul2, one_apply]
theorem kronecker_transpose {R : Type} [Mul R] (A : Matrix a b R) (B : Matrix c d R) : (A ⊗ₖ B)ᵀ = Aᵀ ⊗ₖ Bᵀ := rfl
end
variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem exists_integral_symplectic_basis2 (E E' : Matrix ι ι ℚ) (z : Wi2 E) (z' : Wi2 E') (h : Eᵀ = -E) (hi : E' * E = 1) :
    ∃ (G : ℕ) (P : Matrix ι (Fin G ⊕ Fin G) ℚ) (P' : Matrix (Fin G ⊕ Fin G) ι ℚ), Wi2 P ∧ Wi2 P' ∧
      P * P' = 1 ∧ P' * P = 1 ∧ Pᵀ * E * P = J (Fin G) ℚ := by
  obtain ⟨E, rfl⟩ := z.ex
  obtain ⟨E', rfl⟩ := z'.ex
  obtain ⟨G, P, P', a, b, c⟩ := exists_int_symplectic_basis E E' (cast_injective6 (by rw [cast_int_neg, ← h]; rfl)) (cast_injective6 (by rw [cast_int_mul, hi, cast_int_one]))
  exact ⟨G, height_mul2 P, height_mul2 P', is_integral_cast_int _, is_integral_cast_int _, by rw [← cast_int_mul, a, cast_int_one], by rw [← cast_int_mul, b, cast_int_one],
    by rw [← cast_int_symplectic_form, ← c, cast_int_mul, cast_int_mul]; rfl⟩

theorem exists_four_square_matrix (n : ℕ) : ∃ I : Matrix (Fin 4) (Fin 4) ℚ, Wi2 I ∧ Iᵀ * I = (n : ℚ) • 1 ∧ I * Iᵀ = (n : ℚ) • 1 := by
  obtain ⟨a, b, c, d, rfl⟩ := Nat.sum_four_squares n
  refine ⟨height_mul2 !![(a : ℤ), -b, -c, -d; b, a, -d, c; c, d, a, -b; d, -c, b, a], is_integral_cast_int _, ?_, ?_⟩ <;>
    ext i j <;> fin_cases i <;> fin_cases j <;> simp [height_mul2, mul_apply, Fin.sum_univ_four] <;> ring

abbrev EightIndex := Fin 4 ⊕ Fin 4
theorem exists_integral_projection_system (s : ℕ) : ∃ p₁ p₂ q₁ q₂ : Matrix EightIndex EightIndex ℚ, (Wi2 p₁ ∧ Wi2 p₂ ∧ Wi2 q₁ ∧ Wi2 q₂) ∧ q₁ * p₁ = q₁ ∧ q₁ * p₂ = 0 ∧
    q₂ * p₁ = 0 ∧ q₂ * p₂ = p₂ ∧ q₁ + p₂ = 1 ∧ p₁ᵀ * p₁ = ((s + 1 : ℕ) : ℚ) • q₁ ∧ q₂ * q₂ᵀ = ((s + 1 : ℕ) : ℚ) • p₂ ∧
    q₁ (.inr 0) (.inr 0) = 0 ∧ p₂ (.inr 0) (.inr 0) = 1 := by
  obtain ⟨I, z, hOneLeI, hAlphaLe⟩ := exists_four_square_matrix s
  refine ⟨fromBlocks 1 0 I 0, fromBlocks 0 0 0 1, fromBlocks 1 0 0 0, fromBlocks 0 0 (-I) 1,
    ⟨is_integral_from_blocks is_integral_one is_integral_zero z is_integral_zero, is_integral_from_blocks is_integral_zero is_integral_zero is_integral_zero is_integral_one, is_integral_from_blocks is_integral_one is_integral_zero is_integral_zero is_integral_zero,
      is_integral_from_blocks is_integral_zero is_integral_zero z.neg2 is_integral_one⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl, rfl⟩
  · simp [fromBlocks_multiply]
  · simp [fromBlocks_multiply]
  · simp [fromBlocks_multiply]
  · simp [fromBlocks_multiply]
  · simp [fromBlocks_add]
  · rw [fromBlocks_transpose, fromBlocks_multiply, fromBlocks_smul, hOneLeI]; simp [add_smul, add_comm]
  · rw [fromBlocks_transpose, fromBlocks_multiply, fromBlocks_smul, transpose_neg, neg_mul_neg, hAlphaLe]; simp [add_smul]

theorem base_witness_of_siegel_input (S S' : Matrix ι ι ℚ) (z : Wi2 S) (h : Sᵀ = -S) (hi : S' * S = 1) :
    ∃ (G : ℕ) (Q : Matrix (ι × EightIndex) (Fin G ⊕ Fin G) ℚ) (Q' : Matrix (Fin G ⊕ Fin G) (ι × EightIndex) ℚ),
      Q * Q' = 1 ∧ Q' * Q = 1 ∧ Qᵀ * (S ⊗ₖ (1 : Matrix EightIndex EightIndex ℚ)) * Q = J (Fin G) ℚ ∧
      (∀ x : Matrix ι ι ℚ, Wi2 x → Wi2 (S * x * S') → Wi2 (Q' * (x ⊗ₖ (1 : Matrix EightIndex EightIndex ℚ)) * Q)) ∧
      ∃ (p : Matrix ι (Fin G ⊕ Fin G) ℚ) (i : Matrix (Fin G ⊕ Fin G) ι ℚ), Wi2 p ∧ Wi2 i ∧
        (∀ x : Matrix ι ι ℚ, p * (Q' * (x ⊗ₖ (1 : Matrix EightIndex EightIndex ℚ)) * Q) * i = x) ∧
        ∃ (R : Matrix (ι × EightIndex) (Fin G ⊕ Fin G) ℚ) (R' : Matrix (Fin G ⊕ Fin G) (ι × EightIndex) ℚ) (q₁ p₂ : Matrix EightIndex EightIndex ℚ),
          (Wi2 R ∧ Wi2 R' ∧ Wi2 q₁ ∧ Wi2 p₂) ∧ ∀ x : Matrix ι ι ℚ,
            Q' * (x ⊗ₖ (1 : Matrix EightIndex EightIndex ℚ)) * Q = R' * ((S * x * S') ⊗ₖ q₁ + x ⊗ₖ p₂) * R := by
  obtain ⟨n, hn, hnSpec⟩ := exists_nat_smul_is_integral S'
  obtain ⟨s, rfl⟩ : ∃ s, n = s + 1 := ⟨n - 1, by omega⟩
  obtain ⟨p₁, p₂, q₁, q₂, ⟨hTraceBounds, hTopGram, hRatioBound, hDerivFour⟩, t1, t2, hAdSumZero, hZilberPink, hAllStatements, hBothFinite, hIntegrality, t8, t9⟩ := exists_integral_projection_system s
  generalize ((s + 1 : ℕ) : ℚ) = n at hnSpec hBothFinite hIntegrality
  have hi' : S * S' = 1 := mul_eq_one_comm.1 hi
  have a2 : S'ᵀ * S = -1 := by
    rw [← neg_eq_iff_eq_neg, ← mul_neg, ← h, ← transpose_mul, hi', transpose_one]
  have a3 : S' * Sᵀ = -1 := by rw [h, mul_neg, hi]
  obtain ⟨P, hP⟩ : ∃ P, P = S' ⊗ₖ p₁ + (1 : Matrix ι ι ℚ) ⊗ₖ p₂ := ⟨_, rfl⟩
  obtain ⟨P', hP'⟩ : ∃ P', P' = S ⊗ₖ q₁ + (1 : Matrix ι ι ℚ) ⊗ₖ q₂ := ⟨_, rfl⟩
  have d : ∀ x : Matrix ι ι ℚ, P' * (x ⊗ₖ (1 : Matrix EightIndex EightIndex ℚ)) * P = (S * x * S') ⊗ₖ q₁ + x ⊗ₖ p₂ := fun x => by
    simp only [hP, hP', add_mul, mul_add, ← mul_kronecker_mul, mul_one, one_mul, t1, t2, hAdSumZero, hZilberPink, kronecker_zero,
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
    simp only [hP', transpose_add, kronecker_transpose, transpose_one, add_mul, mul_add, ← mul_kronecker_mul, mul_one, one_mul, a3, hi', hIntegrality,
      kronecker_smul, smul_kronecker]
    abel
  obtain ⟨G, R, R', r1, r2, hImageEq, hEvalFour, hRAux⟩ := exists_integral_symplectic_basis2 (Pᵀ * (S ⊗ₖ (1 : Matrix EightIndex EightIndex ℚ)) * P)
    (P' * (S' ⊗ₖ (1 : Matrix EightIndex EightIndex ℚ)) * P'ᵀ)
    (by rw [e1]; exact ((((is_integral_one.neg2.mul hnSpec).tensor2 hRatioBound).add (is_integral_one.neg2.tensor2 (hTraceBounds.translateWitt.mul hTopGram))).add
      (is_integral_one.tensor2 (hTopGram.translateWitt.mul hTraceBounds))).add (z.tensor2 (hTopGram.translateWitt.mul hTopGram)))
    (by rw [e2]; exact (((z.translateWitt.tensor2 (hRatioBound.mul hRatioBound.translateWitt)).add (is_integral_one.tensor2 (hRatioBound.mul hDerivFour.translateWitt))).add
      (is_integral_one.neg2.tensor2 (hDerivFour.mul hRatioBound.translateWitt))).add (hnSpec.tensor2 hTopGram))
    (by
      have : (-S) ⊗ₖ (1 : Matrix EightIndex EightIndex ℚ) = -(S ⊗ₖ (1 : Matrix EightIndex EightIndex ℚ)) := by ext i j; simp
      rw [transpose_mul, transpose_mul, transpose_transpose, kronecker_transpose, h, transpose_one, this, neg_mul, mul_neg, mul_assoc])
    (by
      rw [mul_assoc _ P'ᵀ, mul_assoc Pᵀ, ← mul_assoc P'ᵀ, ← transpose_mul, d2, transpose_one, one_mul, mul_assoc P',
        ← mul_assoc (S' ⊗ₖ _), ← mul_kronecker_mul, hi, mul_one, one_kronecker_one, one_mul, d1])
  have f : ∀ x : Matrix ι ι ℚ, R' * P' * (x ⊗ₖ (1 : Matrix EightIndex EightIndex ℚ)) * (P * R) = R' * ((S * x * S') ⊗ₖ q₁ + x ⊗ₖ p₂) * R := fun x => by
    rw [← d]; simp only [Matrix.mul_assoc]
  refine ⟨G, P * R, R' * P', ?_, ?_, ?_, fun x x1 hx2 => ?_, R.submatrix (·, .inr 0) id, R'.submatrix id (·, .inr 0),
    r1.scaleChain _ _, r2.scaleChain _ _, fun x => ?_, R, R', q₁, p₂, ⟨r1, r2, hRatioBound, hTopGram⟩, f⟩
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc R, hImageEq, one_mul, d2]
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc P', d1, Matrix.one_mul, hEvalFour]
  · rw [← hRAux, transpose_mul]; simp only [Matrix.mul_assoc]
  · rw [f]; exact (r2.mul ((hx2.tensor2 hRatioBound).add (x1.tensor2 hTopGram))).mul r1
  · rw [f]
    change (R * (R' * ((S * x * S') ⊗ₖ q₁ + x ⊗ₖ p₂) * R) * R').submatrix (·, Sum.inr 0) (·, Sum.inr 0) = x
    rw [← Matrix.mul_assoc R, ← Matrix.mul_assoc R, hImageEq, one_mul, Matrix.mul_assoc, hImageEq, mul_one]
    ext i j; simp [t8, t9]

theorem localShiftPoint (O : Submodule ℤ (ι → ℤ)) (N : ℕ) (h : ∀ x, N • x ∈ O) : ∃ (n : ℕ) (B : Matrix ι (Fin n) ℤ)
    (C : Matrix (Fin n) ι ℤ), B * C = N • 1 ∧ C * B = N • 1 ∧ ∀ x, x ∈ O ↔ ∃ y, B *ᵥ y = x := by
  obtain ⟨n, ⟨b⟩⟩ := Submodule.nonempty_basis_of_pid (Pi.basisFun ℤ ι) O
  let φ := O.subtype ∘ₗ b.equivFun.symm.toLinearMap
  have inj : Function.Injective φ := O.injective_subtype.comp b.equivFun.symm.injective
  obtain ⟨B, hB⟩ : ∃ B : Matrix ι (Fin n) ℤ, ∀ y, B *ᵥ y = φ y :=
    ⟨LinearMap.toMatrix' φ, fun y => by rw [← Matrix.toLin'_apply, Matrix.toLin'_toMatrix']⟩
  have m : ∀ x, x ∈ O ↔ ∃ y, B *ᵥ y = x := fun x => ⟨fun a => ⟨b.equivFun ⟨x, a⟩, by
    rw [hB]; exact congrArg Subtype.val (b.equivFun.symm_apply_apply _)⟩, fun ⟨y, a⟩ => by
    rw [← a, hB]; exact (b.equivFun.symm y).2⟩
  choose C hC using fun j => (m _).1 (h (Pi.single j 1))
  have h1 : B * (Matrix.of C)ᵀ = N • 1 := by
    ext i j
    change (B *ᵥ C j) i = _
    rw [hC, Matrix.smul_apply, Pi.smul_apply, one_apply, Pi.single_apply]
  refine ⟨n, B, (Matrix.of C)ᵀ, h1, ?_, m⟩
  ext i j
  refine congrFun (inj (a₁ := fun k => ((Matrix.of C)ᵀ * B) k j) (a₂ := fun k => (N • 1 : Matrix (Fin n) (Fin n) ℤ) k j) ?_) i
  rw [← hB, ← hB]; ext l
  change (B * ((Matrix.of C)ᵀ * B)) l j = (B * (N • 1 : Matrix (Fin n) (Fin n) ℤ)) l j
  rw [← Matrix.mul_assoc, h1, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one]

end PureShimura2.HasPermutationExpansion
