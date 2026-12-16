/- Reading edition
Establishes leveled large-prime versions of the projection bound and of the existence of
exponential normal forms for twisted Frobenius pairs, using the normalization conditions.
-/

import P.PureShimura.F.FrobeniusIterateDivisibility
import P.SpecialPoints.Q.QuantitativeReductionSizeBounds
import P.PureShimura.F.FrobeniusLiftStripStatements
import P.PureShimura.L.LargePrimeWeightStatementIntro
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PureShimuraBounds2.QuantitativeReduction.TenVarPoly]
set_option autoImplicit false
noncomputable section
namespace PureShimura2.LatticeModel.TriBits
open Matrix
open Transfer4 (WeightedLieData)
variable {n l p N M : ℕ} {H : WeightedLieData n l} {μ : Fin l → ℤ} {Λ : FiniteGrowthAlgebra.AuxVar2 l} {A B : Type} [CommRing A] [CommRing B]
  {g g' f k c G G' Γ Γ' : SquareMatrix n A} {Z : Vec2 n A} {φ : A →+* A}
namespace TaggedIndex
variable (E : TaggedIndex H μ A)
include E
end TaggedIndex
theorem leveled_pair_projection_bound (hOrderAux : PowerSeriesLiftProperties) : FrobeniusPairIterationProperties := PureShimura2.LatticeModel.forAllLargePrimesWeight.up ( leveled_of_normalized_primes fun p n _ H μ Λ _ hp _ E A _ φ N G G' γ P a => by
  have E := E A _ P.2 (Ideal.mem_span_singleton_self _)
  refine ⟨E.pair_double_level a, fun k _ h => ⟨weightLowerTriangular_of_mul_right h (isRegular_det_of_upper P.1 a.up), (isWeightTriangular_mul · h)⟩, ?_⟩
  rintro m ψ _ hPsiCondition _ w ⟨g₀, α, α', β, β', rfl, h, e1, e2, rfl, hRel, rfl⟩
  simp only [Set.forall_mem_insert, Set.forall_mem_singleton] at h
  obtain ⟨⟨a1, hOneLeIOne⟩, ⟨a2, hThreeLeTwoPowIOne⟩, ⟨a3, hOneLeCo⟩, hMulLeftLe, hKMulCoBound⟩ := h
  obtain ⟨⟨g, b, e⟩, g', b', rfl⟩ := a.wn
  obtain rfl := pScaling_mul_left_cancel P.1 e
  have o : ∀ M : SquareMatrix n A, (M.map MvPowerSeries.C).map (MvPowerSeries.constantCoeff : FormalCoordinateData m A →+* A) = M := fun M => rfl
  have hConstantMap := commutesWithCalc_map a.stabilizer_proj_eq_of_cond_indep MvPowerSeries.C (RingHom.ext w.2.2.2)
  have hMapPsiEq := congrArg (·.map ψ) e2
  have hMapConstantCoeffEq := congrArg (·.map MvPowerSeries.constantCoeff) hRel
  simp only [Intertwining2, Matrix.map_mul, pScaling_map, o, hThreeLeTwoPowIOne, hKMulCoBound, mul_one] at hRel hConstantMap hMapPsiEq hMapConstantCoeffEq
  refine ⟨⟨⟨⟨_, bounded_mul4 (bounded_mul4 (nonsing_inv (map_ringHom2 a3 ψ)) (map_ringHom2 b _)) a1, rfl⟩, _, bounded_mul4 (bounded_mul4 (map_ringHom2 b' MvPowerSeries.C) a2) (nonsing_inv hMulLeftLe), ?_⟩,
    by simpa using upper_mul (upper_zero_of_automorphism (p := p) hMulLeftLe) (upper_map a.up _), ?_⟩, ?_, hMapConstantCoeffEq, by rw [Matrix.map_mul, hKMulCoBound, o, one_mul]⟩
  · rw [← mul_assoc, ← mul_assoc, ← hRel, mul_nonsing_inv_cancel_right _ _ (bounded_det2 hMulLeftLe)]
  · rw [Intertwining2, ← mul_assoc, hRel, mul_assoc, e1, ← mul_assoc, hConstantMap, Matrix.map_mul, ← mul_assoc _ (hCofWeight p H μ _) (_ * α), mul_assoc (β'.map ψ),
      hMapPsiEq, mul_assoc _ (β.map ψ), mul_assoc (β.map ψ)⁻¹, mul_nonsing_inv_cancel_left _ _ (bounded_det2 (map_ringHom2 a3 ψ))]
    simp only [mul_assoc]
  · have : (β.map ψ).map MvPowerSeries.constantCoeff = 1 := by
      rw [← Matrix.map_one φ (map_zero φ) (map_one φ), ← hOneLeCo]
      exact Matrix.ext fun i j => DFunLike.congr_fun (lift_comp_constantCoeff hOrderAux hp w) _
    rw [Matrix.map_mul, Matrix.map_mul, Matrix.map_mul, pScaling_map, inv_map (bounded_det2 (map_ringHom2 a3 ψ)), this, inv_one, one_mul, o, hOneLeIOne, mul_one])
theorem leveled_pair_exp_normal_form : PairAdmitsTriangularCorrection := PureShimura2.LatticeModel.forAllLargePrimesWeight.up ( leveled_of_normalized_primes fun p n _ H μ Λ _ _ _ E B _ φ N G G' Γ P l r a u u' => by
  have E := E B _ P.2 (Ideal.mem_span_singleton_self _)
  obtain ⟨k, g, hKCondition, hKBound, g1, g2, c⟩ := E.exists_triangular_factorization2 P φ a.wn.1 u
  obtain ⟨k', g', k1', hKPrimeBound, hGPrimeCompat, hGPrimeBound, c'⟩ := E.exists_triangular_factorization2 P φ a.wn.2 u'
  have b : Pair p H μ Λ φ N _ _ (k' * Γ * k⁻¹) := ⟨⟨⟨g, g1, rfl⟩, g', hGPrimeCompat, rfl⟩, upper_conj_mul k1' a.up (nonsing_inv hKCondition),
    computable_nat_mul (commutesWithCalc_symm_inv c (bounded_det2 hKCondition)) (computable_nat_mul a.stabilizer_proj_eq_of_cond_indep c')⟩
  have e0 : frobTwist φ (hCofWeight p H μ B * g) (k' * Γ * k⁻¹) N * k = k'.map (φ ^ N : B →+* B) * frobTwist φ G Γ N := by
    rw [frobTwist, frobTwist, mul_assoc, iterate_conjugation_comm c, ← mul_assoc, ← Matrix.map_mul, nonsing_inv_mul_cancel_right _ _ (bounded_det2 hKCondition),
      Matrix.map_mul, mul_assoc]
  generalize k' * Γ * k⁻¹ = Δ at b e0
  obtain ⟨V, v, hV⟩ : ∃ V, ActiveKeysBounded H μ Λ V ∧ Δ *ᵥ E.h = (p : B) ^ N • E.h + V :=
    ⟨_, E.iterate_mulVec_h_sub_pow_supported P.1 b.up (E.isWeightTriangular_neg_of_commutesWithCalc P hGPrimeCompat g2 hGPrimeBound b.stabilizer_proj_eq_of_cond_indep (bounded_det2 g1)), (add_sub_cancel _ _).symm⟩
  obtain ⟨Y, -, y⟩ := E.exists_hCofWeight_mulVec_decomp P.1 g1 g2
  obtain ⟨Y', -, y'⟩ := E.exists_hCofWeight_mulVec_decomp P.1 hGPrimeCompat hGPrimeBound
  have e := congrArg (· *ᵥ E.h) b.stabilizer_proj_eq_of_cond_indep
  have y := y 1 0 fun _ e => (e rfl).elim
  have hφ : Δ.map φ *ᵥ E.h = (p : B) ^ N • E.h + φ ∘ V := by
    rw [← E.comp_eq2 φ E, map_mulVec_comp3, hV]; ext i; simp
  rw [one_smul, add_zero] at y
  simp only [← mulVec_mulVec E.h (_ * g'), ← mulVec_mulVec E.h (Δ.map φ)] at e
  rw [hV, y' _ _ v, y, mulVec_add, mulVec_smul, mulVec_smul, hφ] at e
  choose W hW using fun i => reduce2 l r (a := V i) ⟨((p : B) ^ N • Y' + g' *ᵥ V) i - (Δ.map φ *ᵥ ((1 : B) • Y + g *ᵥ 0)) i, P.1.left (by
    have := congrFun e i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Function.comp] at this ⊢
    linear_combination -this)⟩
  have it : ∀ j ≤ N, ∃ X, ActiveKeysBounded H μ Λ X ∧ iterate_shifted_ack_le φ (hCofWeight p H μ B * g') j *ᵥ Δ *ᵥ E.h = (p : B) ^ (N + j) • E.h + (p : B) ^ (2 * j + 1) • X :=
    fun j => by
    induction j with
    | zero => exact fun _ => ⟨W, fun i z => v i fun q => z (P.1.left.mul_left_eq_zero_iff.1 ((hW i).symm.trans q)), by
        rw [iterate_shifted_ack_le, one_mulVec, hV, show V = (p : B) • W from funext hW]; simp⟩
    | succ j ih =>
      intro h
      obtain ⟨X, x, e⟩ := ih (by omega)
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
      obtain ⟨Y, hYCondition, y⟩ := E.exists_hCofWeight_mulVec_decomp P.1 (map_ringHom2 hGPrimeCompat (φ ^ j)) (isWeightTriangular_map hGPrimeBound _)
      refine ⟨_, IsIrreducibleClosed.add (S := {s | s ⬝ᵥ μ = -1 ∧ s ∈ Λ}) (IsIrreducibleClosed.smul (S := {s | s ⬝ᵥ μ = -1 ∧ s ∈ Λ}) hYCondition ((p : B) ^ d)) (E.mulVec_preserves_supported (map_ringHom2 hGPrimeCompat (φ ^ j)) (isWeightTriangular_map hGPrimeBound _) x), ?_⟩
      rw [iterate_succ3, ← mulVec_mulVec, e, Matrix.map_mul, pScaling_map, y _ _ (IsIrreducibleClosed.smul (S := {s | s ⬝ᵥ μ = -1 ∧ s ∈ Λ}) x _), mulVec_smul]
      module
  obtain ⟨X, x, e⟩ := it N le_rfl
  have x' := IsIrreducibleClosed.neg2 (S := {s | s ⬝ᵥ μ = -1 ∧ s ∈ Λ}) x
  have x'' := IsIrreducibleClosed.smul x' (p : B)
  rw [mulVec_mulVec, iterate_conjugation_comm b.stabilizer_proj_eq_of_cond_indep, ← frobTwist] at e
  have U := (upper_mul (upper_zero_of_automorphism (E.exp_isLatticeAutomorphism x'')) (E.pair_double_level b).up).1 E.h
  rw [← mulVec_mulVec, e, mulVec_add, mulVec_smul, mulVec_smul, E.exp_mulVec_gradingElement x'', E.ex_lo_eq x'' x,
    show _ • (E.h + _) + _ = (p : B) ^ (0 + 2 * N) • E.h by module, L.ad_smul, smul_mul_assoc, E.ad_gradingElement] at U
  refine E.left P.1 (base_scale_input P) (map_ringHom2 k1' (φ ^ N)) (isWeightTriangular_map hKPrimeBound _) x' ?_
  rw [← e0, ← mul_assoc]
  refine isWeightTriangular_mul (fun i j h => ?_) hKBound
  have := congrFun₂ (smul_left_cancel_of_isRegular (P.1.pow _) U) i j
  obtain ⟨a1, a2⟩ := abs_le.1 (E.w i)
  obtain ⟨a3, hMulLeftLe⟩ := abs_le.1 (E.w j)
  rw [weightDiagonal2, mul_diagonal, diagonal_mul] at this
  generalize (ex H _ * frobTwist φ _ Δ N : SquareMatrix n B) i j = z at *
  generalize H.wt i ⬝ᵥ μ = s at *
  generalize H.wt j ⬝ᵥ μ = t at *
  have t2 := E.eq_zero_of_zsmul_eq_zero
  interval_cases s <;> interval_cases t <;> push_cast at this <;>
    first | linear_combination this | linear_combination Ring.inverse 2 * this - z * t2)
end PureShimura2.LatticeModel.TriBits
