/- Reading edition
Shows that an idempotent projector with bounded denominators commuting with the symplectic
and complex structures transports along Galois-compatible matrix sequences, including a
flattened version for column-block subspaces.
-/

import P.Siegel.T.TensorPowersOfThetaData
set_option autoImplicit false

noncomputable section
namespace Siegel2.GaloisActionOnDomainPoints
open Matrix Complex
variable {ι ρ : Type} [Fintype ι] [DecidableEq ι] [Fintype ρ] [DecidableEq ρ] {Ω : Matrix ι ι ℤ} {σ : ℂ ≃+* ℂ}
  {χ χ' : (ι → ℤ) → ℂ} {J J' : Matrix ι ι ℝ} {Θ thetaTwo2 : (ι → ℂ) → ℂ} {u : ℕ → Matrix ι ι ℤ} {κ : ℂ}
  {v v' : Matrix ι ρ ℂ} {s s' : Matrix ρ ρ ℂ} {B : ℕ → Matrix ι ρ ℤ} {C : ℕ → Matrix ρ ρ ℤ}

theorem ofReal_matrix_injective {X Y : Matrix ι ι ℝ} (h : local_rules X = local_rules Y) : X = Y := by
  ext i j; exact ofReal_injective (congrFun (congrFun h i) j)
theorem isAsymptoticallyIntegral_sub_one {X : ℕ → Matrix ι ι ℤ} (h : ∀ K, 0 < K → rho2 K (X K) = 1) : IsAsymptoticallyDivisible fun K => hMem8 (X K) - 1 :=
  (sub_of_congruent (B := fun _ => 1) fun K hK => congr_iff_limMatrix_eq.2 ((h K hK).trans (map_one _).symm)).congr fun _ _ => by
    rw [← map_one hMem8]; rfl
theorem IsAsymptoticallyDivisible.translateWitt {X : ℕ → Matrix ρ ρ ℂ} (h : IsAsymptoticallyDivisible X) : IsAsymptoticallyDivisible fun K => traceScalar (X K) := fun N hN =>
  let ⟨K₀, h0, h⟩ := h N hN
  ⟨K₀, h0, fun K p q => let ⟨Z, e⟩ := h K p q; ⟨traceScalar Z, by ext; simp [e, traceScalar, intToComplex3, trace, Finset.mul_sum]⟩⟩
theorem exists_transported_projector (D : ActionCompatibilityData Ω χ J Θ) (D' : ActionCompatibilityData Ω χ' J' thetaTwo2) (h : GaloisThetaTransport Ω σ Θ thetaTwo2 u) {π : Matrix ι ι ℂ}
    (hLinear11 : HasBoundedDenominator4 fun _ => π) (h1 : π * π = π) (h2 : πᵀ * hMem8 Ω = hMem8 Ω * π) (h3 : π * local_rules J = local_rules J * π) :
    ∃ (π' : Matrix ι ι ℂ) (A A' : Matrix ι ι ℤ) (d : ℕ), 0 < d ∧ Aᵀ * Ω * A = ((d : ℤ) ^ 2) • Ω ∧ realSquareMatrix A * J = J * realSquareMatrix A ∧
      A'ᵀ * Ω * A' = ((d : ℤ) ^ 2) • Ω ∧ (∀ N, 0 < N → sameValueAt N (u N * A) (A' * u N)) ∧
      π + π - 1 = (d : ℂ)⁻¹ • hMem8 A ∧ π' + π' - 1 = (d : ℂ)⁻¹ • hMem8 A' ∧ (HasBoundedDenominator4 fun _ => π') ∧ π' * π' = π' ∧
      π'ᵀ * hMem8 Ω = hMem8 Ω * π' ∧ π' * local_rules J' = local_rules J' * π' ∧ (IsAsymptoticallyDivisible fun K => hMem8 (u K) * π - π' * hMem8 (u K)) ∧
      π'.trace = π.trace ∧ ∀ X : Matrix ι ι ℂ, (HasBoundedDenominator4 fun _ => X) → (IsAsymptoticallyDivisible fun K => X * hMem8 (u K)) → X = 0 := by
  have b1 : HasBoundedDenominator4 fun _ : ℕ => (1 : Matrix ι ι ℂ) := by simpa using boundedDenom_intMatrixCast fun _ => (1 : Matrix ι ι ℤ)
  obtain ⟨d, hd, hA⟩ := (hLinear11.add hLinear11).sub2 b1
  obtain ⟨A, hA⟩ := hA 0
  replace hA : hMem8 A = (d : ℂ) • (π + π - 1) := hA.symm
  have h0 : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  have a1 : Aᵀ * Ω * A = ((d : ℤ) ^ 2) • Ω := complexCast_injective (by
    rw [map_mul, map_mul, intToComplex_transpose, hA, complexMatrix_smul]
    simp only [transpose_smul, transpose_sub, transpose_add, transpose_one, smul_mul_assoc, mul_smul_comm, sub_mul, add_mul,
      h2, one_mul]
    simp only [mul_sub, mul_add, mul_assoc, h1, mul_one]
    push_cast; module)
  have a2 : realSquareMatrix A * J = J * realSquareMatrix A := ofReal_matrix_injective (by
    simp only [map_mul, ofReal_realMatrix, hA, smul_mul_assoc, mul_smul_comm, sub_mul, add_mul, mul_sub, mul_add, h3, one_mul, mul_one])
  obtain ⟨A', a3, link, hLinkedMatrixCond⟩ := change_support_weight_bound D D D' D' h h hd a1 a2
  obtain ⟨w, -, hw⟩ := h.inv2 D'
  have hBlockUWSubOne : IsAsymptoticallyDivisible fun K => hMem8 (u K) * hMem8 (w K) - 1 :=
    (isAsymptoticallyIntegral_sub_one fun K hK => (map_mul _ _ _).trans (hw K hK).2).congr fun _ _ => by rw [map_mul]
  have hBlockWUSubOne : IsAsymptoticallyDivisible fun K => hMem8 (w K) * hMem8 (u K) - 1 :=
    (isAsymptoticallyIntegral_sub_one fun K hK => (map_mul _ _ _).trans (hw K hK).1).congr fun _ _ => by rw [map_mul]
  have can : ∀ X : Matrix ι ι ℂ, (HasBoundedDenominator4 fun _ => X) → (IsAsymptoticallyDivisible fun K => X * hMem8 (u K)) → X = 0 := fun X a b =>
    (((b.mul (boundedDenom_intMatrixCast w)).sub2 (a.mul_of_divisible hBlockUWSubOne)).congr fun _ _ => by noncomm_ring).eq_zero_of_const
  have sβ := scaled_similitude_preserves_form hd a3
  have cβ : (d : ℂ)⁻¹ • hMem8 A' * local_rules J' = local_rules J' * (d : ℂ)⁻¹ • hMem8 A' := by
    rw [smul_mul_assoc, mul_smul_comm, ← ofReal_realMatrix, ← map_mul, ← map_mul, hLinkedMatrixCond]
  have hScaledAApproach := (boundedDenom_intMatrixCast fun _ => A').isBetweenAt_of_affine hd
  have e₁ : IsAsymptoticallyDivisible fun K => hMem8 (u K) * (π + π - 1) - (d : ℂ)⁻¹ • hMem8 A' * hMem8 (u K) :=
    ((sub_of_congruent link).isBetweenAt_of_affine hd).congr fun K _ => by
      rw [← inv_smul_smul₀ h0 (π + π - 1), ← hA, intToComplex_mul, intToComplex_mul, smul_sub, mul_smul_comm, smul_mul_assoc]; rfl
  refine ⟨((2 : ℕ) : ℂ)⁻¹ • (1 + (d : ℂ)⁻¹ • hMem8 A'), A, A', d, hd, a1, a2, a3, link, by rw [hA, inv_smul_smul₀ h0], ?_⟩
  generalize (d : ℂ)⁻¹ • hMem8 A' = β at *
  have hBetaSq : β * β = 1 := sub_eq_zero.1 (can _ ((hScaledAApproach.mul hScaledAApproach).sub2 b1)
    (((hScaledAApproach.mul_of_divisible e₁).add (e₁.mul ((hLinear11.add hLinear11).sub2 b1))).neg2.congr fun K _ => by
      simp only [mul_sub, sub_mul, mul_add, add_mul, mul_assoc, h1, mul_one, one_mul]; abel))
  have hBetaTransposeOmega : βᵀ * hMem8 Ω = hMem8 Ω * β := by rw [← mul_one (βᵀ * _), ← hBetaSq, ← mul_assoc, sβ]
  have hSumBetween := (b1.add hScaledAApproach).isBetweenAt_of_affine two_pos
  have e : IsAsymptoticallyDivisible fun K => hMem8 (u K) * π - ((2 : ℕ) : ℂ)⁻¹ • (1 + β) * hMem8 (u K) := (e₁.isBetweenAt_of_affine two_pos).congr fun K _ => by
    simp only [smul_mul_assoc, mul_sub, mul_add, add_mul, mul_one, one_mul, Nat.cast_ofNat]; module
  refine ⟨by simp only [Nat.cast_ofNat]; module, hSumBetween, ?_, ?_, ?_, e, ?_, can⟩
  · simp only [smul_mul_assoc, mul_smul_comm, mul_add, add_mul, mul_one, one_mul, hBetaSq, Nat.cast_ofNat]; module
  · simp only [transpose_smul, transpose_add, transpose_one, smul_mul_assoc, mul_smul_comm, mul_add, add_mul, mul_one,
      one_mul, hBetaTransposeOmega]
  · simp only [smul_mul_assoc, mul_smul_comm, mul_add, add_mul, mul_one, one_mul, cβ]
  · generalize ((2 : ℕ) : ℂ)⁻¹ • (1 + β) = π' at *
    have := ((((hLinear11.mul_of_divisible hBlockWUSubOne).sub2 (e.mul (boundedDenom_intMatrixCast w))).sub2 (hSumBetween.mul_of_divisible hBlockUWSubOne)).translateWitt.congr (X' := fun _ => traceScalar (π' - π))
      fun K _ => by
        ext
        simp only [traceScalar, of_apply, mul_sub, sub_mul, trace_sub, mul_one, mul_assoc, trace_mul_comm (hMem8 (u K))]
        ring).eq_zero_of_const
    exact sub_eq_zero.1 ((trace_sub _ _).symm.trans (congrFun (congrFun this ()) ()))
theorem projector_reflection_identity {R : Type} [Ring R] {p r : R} (h1 : p * p = p) (h2 : p * r * p = 0) :
    (1 - r - (1 + r) * (p + p - 1)) * ((p + p - 1) * (1 + r)) + (4 : ℕ) • ((1 - p) * r) =
      (1 - p) * ((2 : ℕ) • ((1 - r * p) * ((p + p - 1) * (1 + r))) + (4 : ℕ) • r) * (1 - p) := by
  have a1 : ∀ z, p * (p * z) = p * z := fun z => by rw [← mul_assoc, h1]
  have a2 : ∀ z, p * (r * (p * z)) = 0 := fun z => by rw [← mul_assoc, ← mul_assoc, h2, zero_mul]
  have a3 : p * (r * p) = 0 := by rw [← mul_assoc, h2]
  simp only [smul_mul_assoc, mul_smul_comm, zero_mul, mul_add, add_mul, mul_sub, sub_mul, mul_assoc, one_mul, mul_one, h1, a1, a2, a3, mul_zero]
  abel
def transposedBlockMatrix {R : Type} [CommRing R] (ι : Type) [DecidableEq ι] (μ : Matrix ρ ρ R) : Matrix (ι × ρ) (ι × ρ) R :=
  Matrix.of fun p q => if p.1 = q.1 then μ q.2 p.2 else 0
omit [DecidableEq ρ] in
theorem flatten_mul_right_eq_kron_mul {R : Type} [CommRing R] (X : Matrix ι ρ R) (μ : Matrix ρ ρ R) : vectorize (X * μ) = transposedBlockMatrix ι μ * vectorize X := by
  ext ⟨i, j⟩ k; simp [vectorize, transposedBlockMatrix, mul_apply, Fintype.sum_prod_type, mul_comm]
theorem rightMul_commutes_leftMul {R : Type} [CommRing R] (X : Matrix ι ι R) (μ : Matrix ρ ρ R) : transposedBlockMatrix ι μ * blockDiag ρ X = blockDiag ρ X * transposedBlockMatrix ι μ := by
  ext ⟨i, j⟩ ⟨k, l⟩; simp [blockDiag, transposedBlockMatrix, mul_apply, Fintype.sum_prod_type, blockDiagonal_apply, mul_comm]
omit [DecidableEq ι] in
theorem blockDiag_mul_vectorize {R : Type} [CommRing R] (X : Matrix ι ι R) (Y : Matrix ι ρ R) : blockDiag ρ X * vectorize Y = vectorize (X * Y) := by
  ext ⟨i, j⟩ k; simp [blockDiag, vectorize, mul_apply, Fintype.sum_prod_type, blockDiagonal_apply]
omit [DecidableEq ι] [DecidableEq ρ] in
theorem vectorize_transpose_mul {R : Type} [CommRing R] (X Y : Matrix ι ρ R) : (vectorize X)ᵀ * vectorize Y = traceScalar (Xᵀ * Y) := by
  ext; simp [vectorize, traceScalar, mul_apply, trace, Fintype.sum_prod_type_right]
theorem exists_transported_flat_projector (D : ActionCompatibilityData Ω χ J Θ) (D' : ActionCompatibilityData Ω χ' J' thetaTwo2) (S : GaloisThetaSystem3 Ω σ Θ thetaTwo2 u κ) (l : AffineTransportCondition Ω σ Θ thetaTwo2 u κ v v' s s' B C)
    (hAdmissible44 : IsRealMatrix v) (hRegion3 : IsRealMatrix v') {π : Matrix (ι × ρ) (ι × ρ) ℂ} (hLinear11 : HasBoundedDenominator4 fun _ => π) (h1 : π * π = π)
    (h2 : πᵀ * blockDiag ρ (hMem8 Ω) = blockDiag ρ (hMem8 Ω) * π) (h3 : π * blockDiag ρ (local_rules J) = blockDiag ρ (local_rules J) * π) (h4 : π * vectorize v = vectorize v) :
    ∃ (π' : Matrix (ι × ρ) (ι × ρ) ℂ) (b₀ : Matrix ι ρ ℂ), (HasBoundedDenominator4 fun _ => π') ∧ (HasBoundedDenominator4 fun _ => b₀) ∧ π' * π' = π' ∧
      π'ᵀ * blockDiag ρ (hMem8 Ω) = blockDiag ρ (hMem8 Ω) * π' ∧ π' * blockDiag ρ (local_rules J') = blockDiag ρ (local_rules J') * π' ∧
      (IsAsymptoticallyDivisible fun K => blockDiag ρ (hMem8 (u K)) * π - π' * blockDiag ρ (hMem8 (u K))) ∧ π'.trace = π.trace ∧ vectorize b₀ = (1 - π') * vectorize v' ∧
      (IsAsymptoticallyDivisible fun K => vectorize b₀ - (1 - π') * vectorize (intToComplex3 (B K))) ∧ ∀ μ : Matrix ρ ρ ℤ, μ.IsSymm → π * transposedBlockMatrix ι (intToComplex3 μ) * π = 0 →
        (s * intToComplex3 μ).trace = 0 → π' * transposedBlockMatrix ι (intToComplex3 μ) * π' = 0 ∧
          IsAsymptoticallyDivisible fun K => traceScalar ((s' - intToComplex3 (C K) + b₀ᵀ * hMem8 Ω * (v' - intToComplex3 (B K))) * intToComplex3 μ) := by
  obtain ⟨π', A, A', d, hd, a1, a2, a3, link, hγ, hβ, hSumBetween, p1, p2, hProjectionCond, e, hMatrixAux, can⟩ :=
    exists_transported_projector D.pow D'.pow S.h.pow hLinear11 h1 (by rwa [intToComplex_blockDiag]) (by rwa [realToComplex_blockDiag])
  simp only [intToComplex_blockDiag, realToComplex_blockDiag] at p2 hProjectionCond e can
  choose! k hk using fun K (hK : 0 < K) => exists_galois_root_power σ hK
  have hZeroApproach : ∀ {a b : Type}, HasBoundedDenominator4 fun _ : ℕ => (0 : Matrix a b ℂ) := ⟨1, one_pos, fun _ => ⟨0, by ext; simp [intToComplex3]⟩⟩
  have b1 : HasBoundedDenominator4 fun _ : ℕ => (1 : Matrix (ι × ρ) (ι × ρ) ℂ) := by simpa using boundedDenom_intMatrixCast fun _ => (1 : Matrix (ι × ρ) _ ℤ)
  have m1 : intToComplex3 (1 : Matrix ρ ρ ℤ) = 1 := map_one hMem8
  have vp : ∀ (X : Matrix ι ρ ℂ) (μ : Matrix ρ ρ ℤ), vectorize (X * intToComplex3 (1 + μ)) = (1 + transposedBlockMatrix ι (intToComplex3 μ)) * vectorize X := fun X μ => by
    rw [castMatrix_add, m1, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.one_mul, ← flatten_mul_right_eq_kron_mul]; rfl
  have hFlattenMulOneSub : ∀ (X : Matrix ι ρ ℂ) (μ : Matrix ρ ρ ℤ), vectorize (X * intToComplex3 (1 - μ)) = (1 - transposedBlockMatrix ι (intToComplex3 μ)) * vectorize X := fun X μ => by
    rw [castMatrix_sub, m1, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul, ← flatten_mul_right_eq_kron_mul]; rfl
  have tr : ∀ (X : Matrix ρ ρ ℂ) (μ : Matrix ρ ρ ℤ), μ.IsSymm → traceScalar ((intToComplex3 (1 + μ))ᵀ * X * intToComplex3 (1 + μ)) =
      traceScalar ((intToComplex3 (1 - μ))ᵀ * X * intToComplex3 (1 - μ)) + (4 : ℂ) • traceScalar (X * intToComplex3 μ) := fun X μ h => by
    ext
    simp only [← castMatrix_transpose, transpose_add, transpose_sub, transpose_one, h.eq, castMatrix_add, castMatrix_sub, m1, traceScalar, of_apply, add_mul,
      mul_add, sub_mul, mul_sub, one_mul, mul_one, trace_add, trace_sub, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      trace_mul_comm (intToComplex3 μ) X]
    ring
  have hFlattenMulAdmissible : ∀ {X : Matrix ι ρ ℂ} (μ : Matrix ρ ρ ℤ), IsRealMatrix X → IsRealMatrix (vectorize (X * intToComplex3 μ)) := fun μ h p _ => by
    simp [vectorize, mul_apply, intToComplex3, h _]
  have main := fun (μ : Matrix ρ ρ ℤ) (hμ : μ.IsSymm) (h5 : π * transposedBlockMatrix ι (intToComplex3 μ) * π = 0) (hTraceZero7 : (s * intToComplex3 μ).trace = 0) =>
    transport_difference_asymptotic D.pow D.pow D'.pow D'.pow S.h.pow S.h.pow S.v.pow S.v.pow S.tensor_pow hd a1 a2 a3 link hγ hβ (hFlattenMulAdmissible _ hRegion3) (hFlattenMulAdmissible _ hAdmissible44)
      (hFlattenMulAdmissible _ hRegion3) hZeroApproach hZeroApproach (by
        rw [vp, hFlattenMulOneSub, add_zero, ← h4, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
        congr 1
        simp only [mul_add, add_mul, sub_mul, mul_one, one_mul, h1, h5]; abel)
      (fun m => by
        rw [tr s μ hμ, show traceScalar (s * intToComplex3 μ) = 0 by ext; exact hTraceZero7]; simp) hk (l.pull (1 + μ)).pow (l.pull (1 - μ)).pow
      fun _ => rfl
  have hZeroMatrixImage : transposedBlockMatrix ι (intToComplex3 (0 : Matrix ρ ρ ℤ)) = 0 := by ext; simp [transposedBlockMatrix, intToComplex3]
  have hCastFlattenMul : ∀ (X : Matrix ι ρ ℤ) (μ : Matrix ρ ρ ℤ), intToComplex3 (vectorize (X * μ)) = vectorize (intToComplex3 X * intToComplex3 μ) := fun X μ => by rw [← intToComplex_mul]; rfl
  have ε : IsAsymptoticallyDivisible fun K => (1 - π') * vectorize v' - (1 - π') * vectorize (intToComplex3 (B K)) :=
    ((main 0 isSymm_zero (by simp [hZeroMatrixImage]) (by simp [intToComplex3])).1.isBetweenAt_of_affine two_pos).congr fun K _ => by
      simp only [m1, Matrix.mul_one, show intToComplex3 (vectorize (B K)) = vectorize (intToComplex3 (B K)) from rfl, add_zero, sub_zero, Matrix.one_mul, Matrix.mul_zero, Matrix.sub_mul, Matrix.add_mul,
        Nat.cast_ofNat]
      module
  have hFlattenProductEstimate := boundedDenom_const_of_divisible_sub ε ((b1.sub2 hSumBetween).mul (boundedDenom_of_intMatrix fun K => vectorize (B K)))
  obtain ⟨b₀, hb⟩ : ∃ b₀, vectorize b₀ = (1 - π') * vectorize v' := ⟨Matrix.of fun i j => ((1 - π') * vectorize v' : Matrix _ Unit ℂ) (i, j) (), rfl⟩
  refine ⟨π', b₀, hSumBetween, (hb ▸ hFlattenProductEstimate).scaleChain (fun i j => (i, j)) fun _ _ => (), p1, p2, hProjectionCond, e, hMatrixAux, hb, hb ▸ ε,
    fun μ hμ h5 hTraceZero7 => ?_⟩
  have hMuImageApproach : HasBoundedDenominator4 fun _ : ℕ => transposedBlockMatrix ι (intToComplex3 μ) := ⟨1, one_pos, fun _ => ⟨transposedBlockMatrix ι μ, by ext; simp [transposedBlockMatrix, intToComplex3]⟩⟩
  have q : π' * transposedBlockMatrix ι (intToComplex3 μ) * π' = 0 := can _ ((hSumBetween.mul hMuImageApproach).mul hSumBetween)
    ((((e.mul hMuImageApproach).mul hLinear11).add ((hSumBetween.mul hMuImageApproach).mul_of_divisible e)).neg2.congr fun K _ => by
      rw [sub_mul, sub_mul, mul_assoc _ π, mul_assoc _ _ π, h5, mul_assoc π' (blockDiag _ _), ← rightMul_commutes_leftMul]
      noncomm_ring)
  have hMuTransposeOmega : (transposedBlockMatrix ι (intToComplex3 μ))ᵀ * blockDiag ρ (hMem8 Ω) = blockDiag ρ (hMem8 Ω) * transposedBlockMatrix ι (intToComplex3 μ) := by
    rw [← rightMul_commutes_leftMul]; congr 1; ext p q; simp [transposedBlockMatrix, intToComplex3, eq_comm, hμ.apply p.2 q.2]
  have hOmegaApproach : HasBoundedDenominator4 fun _ : ℕ => blockDiag ρ (hMem8 Ω) := by simpa only [intToComplex_blockDiag] using boundedDenom_intMatrixCast fun _ => blockDiag ρ Ω
  have bN := ((b1.sub2 (hMuImageApproach.mul hSumBetween)).mul (((hSumBetween.add hSumBetween).sub2 b1).mul (b1.add hMuImageApproach))).smul_int fun _ => 2
  have hScaledCongr := ((main μ hμ h5 hTraceZero7).2.isBetweenAt_of_affine two_pos).congr (X' := fun K => _) fun K _ =>
    (show ∀ X : Matrix Unit Unit ℂ, X = ((2 : ℕ) : ℂ)⁻¹ • (X + Xᵀ) from fun X => by ext; simp; ring) _
  refine ⟨q, (((((hFlattenProductEstimate.T.mul hOmegaApproach).mul (bN.add (hMuImageApproach.smul_int fun _ => 4))).mul_of_divisible ε).sub2 hScaledCongr).isBetweenAt_of_affine four_pos).congr fun K _ => ?_⟩
  have hCastCongruenceForm : ∀ ν : Matrix ρ ρ ℤ, intToComplex3 (traceScalar (νᵀ * C K * ν)) = traceScalar ((intToComplex3 ν)ᵀ * intToComplex3 (C K) * intToComplex3 ν) := fun ν => by
    rw [← castMatrix_transpose, ← intToComplex_mul, ← intToComplex_mul]; ext; simp [traceScalar, intToComplex3, trace]
  have t1 : traceScalar ((s' - intToComplex3 (C K) + b₀ᵀ * hMem8 Ω * (v' - intToComplex3 (B K))) * intToComplex3 μ) = traceScalar (s' * intToComplex3 μ) - traceScalar (intToComplex3 (C K) * intToComplex3 μ) +
      (vectorize b₀)ᵀ * blockDiag ρ (hMem8 Ω) * transposedBlockMatrix ι (intToComplex3 μ) * (vectorize v' - vectorize (intToComplex3 (B K))) := by
    rw [Matrix.mul_assoc (_ * _) (transposedBlockMatrix _ _), show vectorize v' - vectorize (intToComplex3 (B K)) = vectorize (v' - intToComplex3 (B K)) from rfl, ← flatten_mul_right_eq_kron_mul,
      Matrix.mul_assoc (vectorize b₀)ᵀ, blockDiag_mul_vectorize, vectorize_transpose_mul]
    ext; simp [traceScalar, add_mul, sub_mul, Matrix.mul_assoc]
  rw [t1, hb, hCastFlattenMul, hCastFlattenMul, vp, vp, hFlattenMulOneSub, hCastCongruenceForm, hCastCongruenceForm, tr _ _ hμ, tr _ _ hμ, intToComplex_blockDiag, ← Matrix.mul_sub, ← Matrix.mul_sub]
  have t2 := projector_reflection_identity p1 q
  generalize transposedBlockMatrix ι (intToComplex3 μ) = r at *
  generalize blockDiag ρ (hMem8 Ω) = O at *
  generalize vectorize v' - vectorize (intToComplex3 (B K)) = W
  have c1 : ((1 - π') * vectorize v')ᵀ * O = (vectorize v')ᵀ * O * (1 - π') := by
    simp only [transpose_mul, transpose_sub, transpose_one, Matrix.mul_assoc, sub_mul, mul_sub, p2, one_mul, mul_one]
  have c2 : ((1 - r) * vectorize v' - (π' + π' - 1) * ((1 + r) * vectorize v'))ᵀ * O =
      (vectorize v')ᵀ * O * (1 - r - (1 + r) * (π' + π' - 1)) := by
    have hIntertwine3 : ∀ z : Matrix _ (ι × ρ) ℂ, rᵀ * (O * z) = O * (r * z) := fun z => by rw [← mul_assoc, hMuTransposeOmega, mul_assoc]
    rw [← Matrix.mul_assoc (_ - 1), ← Matrix.sub_mul, transpose_mul, Matrix.mul_assoc, Matrix.mul_assoc]
    congr 1
    simp only [transpose_mul, transpose_sub, transpose_add, transpose_one, mul_assoc, sub_mul, mul_sub, add_mul, mul_add,
      p2, hMuTransposeOmega, hIntertwine3, one_mul, mul_one]
    abel
  have hMulCongr := congrArg (fun z => (vectorize v')ᵀ * O * z * W) t2
  rw [c1, c2]
  generalize π' + π' - 1 = β at *
  generalize 1 + r = r₁ at *
  generalize 1 - r - r₁ * β = a at *
  generalize 1 - π' = n at *
  generalize 1 - r * π' = z at *
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc, Matrix.mul_zero,
    Nat.cast_ofNat, Int.cast_ofNat] at hMulCongr ⊢
  linear_combination (norm := module) (1 / 4 : ℂ) • hMulCongr

end Siegel2.GaloisActionOnDomainPoints
