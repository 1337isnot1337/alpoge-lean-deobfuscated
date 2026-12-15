/- Reading edition
Computes complex casts of block matrices with zero scalar part and shows specific block
matrices built from an infinitesimally symplectic element commuting with the period real
part lie in the evaluation kernel.
-/

import P.MixedShimura.C.ComplexSpanBlockMatrixAlgebra
set_option autoImplicit false
noncomputable section
namespace MixedShimura2.AnalyticUniformization.ThetaTensorPowerProperties
open Matrix Complex Filter Topology Metric Siegel2 Siegel2.AnalyticUniformization
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

theorem mem_mk_false_iff2 (m1 : LieBlockAlgebraStatement) {𝔫 : Lie g} {B : Submodule ℚ (IsPowerProductForm g r ℚ)} {L : Sub r} (h : IsSplitGadget 𝔫 B L) (A : MatrixFamily (g + r) ℚ) :
    A ∈ mk false 𝔫 B L ↔ ∃ a ∈ 𝔫, ∃ v ∈ B, ∃ S ∈ L, A = toSubmodule2 0 a v S := by
  rw [((m1 g r).2.2.2 false 𝔫 B L h).1]
  exact ⟨fun ⟨c, hc, h⟩ => hc rfl ▸ h, fun h => ⟨0, fun _ => rfl, h⟩⟩
theorem toC_blockMatrix_zero_scalar (a : MatrixFamily g ℚ) (v : IsPowerProductForm g r ℚ) (S : ReducedFourVertexData r ℚ) :
    MixedShimura2.toC (toSubmodule2 0 a v S) = toSubmodule2 0 (MixedShimura2.toC a) (v.map Rat.cast) (S.map Rat.cast) := by rw [toC_blockMatrix, Rat.cast_zero]
theorem ratCast_map_zero {m n : Type} : (0 : Matrix m n ℚ).map (Rat.cast : ℚ → ℂ) = 0 := Matrix.map_zero _ Rat.cast_zero
theorem toC_zero : MixedShimura2.toC (0 : MatrixFamily g ℚ) = 0 := ratCast_map_zero
theorem ev_sub2 {G : ℕ} (T : CoordinateFamily G) (x y : MatrixFamily G ℂ) : ev T (x - y) = ev T x - ev T y := by
  simp only [ev, Matrix.mul_sub, Matrix.sub_mul]

theorem ev_centralizer_block_eq_zero (m1 : LieBlockAlgebraStatement) (hHeightInput7 : ComplexStructureEquivariance) {T : CoordinateFamily (g + r)} (hT : T ∈ siegelBlockMatrices g r) {ζ : MatrixFamily g ℂ} (h1 : IsInfinitesimallySymplectic ζ)
    (h2 : ζ * local_rules (hcLe2 (tau2 T)) = local_rules (hcLe2 (tau2 T)) * ζ) :
    ev T (toSubmodule2 0 ζ (-(ζ * local_rules (lowerUnit T))) (-((2 : ℂ)⁻¹ • scaledBoxBudget (local_rules (lowerUnit T)) (ζ * local_rules (lowerUnit T))))) = 0 := by
  obtain ⟨k1_2, -, k2, -⟩ := hHeightInput7 g r T hT
  have hTransformedT : IsInfinitesimallySymplectic (local_rules (hcLe2 (tau2 T))) := realPart_isInfSymplectic hT.2.1
  rw [local_rules_mul2] at k2
  generalize local_rules (lowerUnit T) = u at *
  generalize local_rules (hcLe2 (tau2 T)) = j at *
  have h3 : scaledBoxBudget (ζ * u) (j * u) = 0 := by
    have h4 : scaledBoxBudget (ζ * u) (j * u) = -scaledBoxBudget (ζ * u) (j * u) := by
      conv_lhs => rw [pairing_infSymplectic_adjoint h1, ← Matrix.mul_assoc, h2, Matrix.mul_assoc, ← pairing_infSymplectic_adjoint hTransformedT, pairing_antisymm3]
    exact (smul_eq_zero.1 ((two_smul ℂ _).trans (add_eq_zero_iff_eq_neg.2 h4))).resolve_left two_ne_zero
  have h4 : toSubmodule2 0 ζ (-(ζ * u)) (-((2 : ℂ)⁻¹ • scaledBoxBudget u (ζ * u))) * inducedMap T =
      inducedMap T * toSubmodule2 0 ζ (-(ζ * u)) (-((2 : ℂ)⁻¹ • scaledBoxBudget u (ζ * u))) := by
    rw [← sub_eq_zero, k2, blockMatrix_commutator m1 h1 hTransformedT, ← lie_block_zero2]
    congr 1
    · rw [h2, sub_self]
    · rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_neg, ← Matrix.mul_assoc, ← Matrix.mul_assoc, h2]
      module
    · rw [pairing_antisymm3 u, ← pairing_bilin_apply (-(ζ * u)), map_sub, map_smul, map_neg, LinearMap.neg_apply, LinearMap.neg_apply,
        pairing_bilin_apply, pairing_bilin_apply, h3]
      module
  rw [ev_eq_zero_iff_sub_I_mul_mul_add_I k1_2, Matrix.sub_mul, ← h4, Matrix.smul_mul, Matrix.one_mul, ← Matrix.mul_one (I • _), Matrix.smul_mul,
    ← Matrix.mul_smul, ← Matrix.mul_sub, Matrix.mul_assoc, sub_I_mul_add_I_eq_zero k1_2, Matrix.mul_zero]

theorem graph_kernel_assembly_proof : EvaluationMatchFromInputs := by
  intro m1 hHeightInput7 hMemPow hIteratedContraction exists_integral_descent_generator g r 𝔫 B L T H hBlockDegree hN hLCondition hH hUp hM
  have hT : T ∈ siegelBlockMatrices g r := hN.1
  obtain ⟨n0, -, hNZeroCondition⟩ := ((hMemPow g r T hT).2.1 𝔫 B L hBlockDegree).2.1 hN
  have z0 : IsInfinitesimallySymplectic (0 : MatrixFamily g ℂ) := is_symplectic_lie_zero
  have hDegreeBlock : ∀ a ∈ MixedShimura2.degreeBlock 𝔫, IsInfinitesimallySymplectic a := fun a ha => infSymplectic_of_mem_complexSpan hBlockDegree.1 ha
  have hA1 : ∀ A ∈ mk false 𝔫 B L, ∀ x ∈ H, MixedShimura2.toC A * x - x * MixedShimura2.toC A ∈ H := fun A hA x hx => by
    obtain ⟨a, v, S, h1, h2, rfl, -⟩ := hUp x hx
    exact hM A hA H 0 a v S h1 h2 hH fun y hy => hH y hy _ hx
  have hA2 : ∀ a ∈ 𝔫, ∀ a' ∈ 𝔫, ∀ v ∈ B, toSubmodule2 0 (MixedShimura2.toC a * MixedShimura2.toC a' - MixedShimura2.toC a' * MixedShimura2.toC a)
      (MixedShimura2.toC a * v.map (Rat.cast : ℚ → ℂ)) 0 ∈ H := fun a ha a' ha' v hWitness => by
    have h1 := hM _ ((mem_mk_false_iff2 m1 hBlockDegree _).2 ⟨a, ha, 0, B.zero_mem, 0, L.zero_mem, rfl⟩) H 0 (MixedShimura2.toC a')
      (v.map Rat.cast) 0 (toC_isInfSymplectic (hBlockDegree.1 a' ha')) isSymm_zero hH fun x hx => by
        have h2 := H.neg_mem (hA1 _ ((mem_mk_false_iff2 m1 hBlockDegree _).2 ⟨a', ha', v, hWitness, 0, L.zero_mem, rfl⟩) x hx)
        rwa [neg_sub, toC_blockMatrix_zero_scalar, ratCast_map_zero] at h2
    rwa [toC_blockMatrix_zero_scalar, blockMatrix_commutator_scalar_zero m1 (toC_isInfSymplectic (hBlockDegree.1 a ha)) (toC_isInfSymplectic (hBlockDegree.1 a' ha')), ratCast_map_zero, Matrix.mul_zero, sub_zero,
      pairing_zero_left4] at h1
  obtain ⟨H0, hMemHZero⟩ : ∃ H0 : Submodule ℂ (MatrixFamily g ℂ), ∀ a, a ∈ H0 ↔ toSubmodule2 0 a (0 : IsPowerProductForm g r ℂ) 0 ∈ H :=
    ⟨H.comap (lieBlockLinearMap m1 ℂ ∘ₗ LinearMap.inr ℂ _ _ ∘ₗ LinearMap.inl ℂ _ _), fun _ => Iff.rfl⟩
  obtain ⟨N, hMemN⟩ : ∃ N : Submodule ℂ (IsPowerProductForm g r ℂ), ∀ x, x ∈ N ↔ toSubmodule2 0 0 x 0 ∈ H ∧
      ∀ y : IsPowerProductForm g r ℂ, (∀ a ∈ MixedShimura2.degreeBlock 𝔫, a * y = 0) → scaledBoxBudget x y = 0 :=
    ⟨H.comap (lieBlockLinearMap m1 ℂ ∘ₗ LinearMap.inr ℂ _ _ ∘ₗ LinearMap.inr ℂ _ _ ∘ₗ LinearMap.inl ℂ _ _) ⊓
      ⨅ (y : IsPowerProductForm g r ℂ) (_ : ∀ a ∈ MixedShimura2.degreeBlock 𝔫, a * y = 0), LinearMap.ker ((pairingBilin2 ℂ).flip y), fun x => by
        simp only [Submodule.mem_inf, Submodule.mem_iInf]; rfl⟩
  have hn : ∀ a ∈ MixedShimura2.degreeBlock 𝔫, toSubmodule2 0 a (0 : IsPowerProductForm g r ℂ) 0 ∈ H := fun a ha =>
    (hMemHZero a).1 (degreeBlock_le H0 (fun A hA => cast_mem_of_mem_span H0 (by
      rintro _ ⟨a, ha, a', ha', rfl⟩
      have h1 := hA2 a ha a' ha' 0 B.zero_mem
      rw [ratCast_map_zero, Matrix.mul_zero, ← toC_mul4, ← toC_mul4, ← to_complex_sub] at h1
      exact (hMemHZero _).2 h1) (hLCondition A hA)) ha)
  have hact : ∀ (ζ : MatrixFamily g ℂ) (v : IsPowerProductForm g r ℂ) (S : ReducedFourVertexData r ℂ), IsInfinitesimallySymplectic ζ →
      (∀ b ∈ MixedShimura2.degreeBlock 𝔫, ζ * b = b * ζ) → toSubmodule2 0 ζ v S ∈ H → ∀ a ∈ MixedShimura2.degreeBlock 𝔫, a * v ∈ N := by
    intro ζ v S h1 h2 h3 a ha
    have h4 := hH _ (hn a ha) _ h3
    rw [blockMatrix_commutator_scalar_zero m1 (hDegreeBlock a ha) h1, h2 a ha, sub_self, Matrix.mul_zero, sub_zero, pairing_zero_left4] at h4
    exact (hMemN _).2 ⟨h4, fun y hy => by rw [pairing_infSymplectic_adjoint (hDegreeBlock a ha), hy a ha, pairing_zero_right4, neg_zero]⟩
  have hst : ∀ a ∈ MixedShimura2.degreeBlock 𝔫, ∀ x ∈ N, a * x ∈ N := fun a ha x hx =>
    hact 0 x 0 z0 (fun _ _ => by rw [Matrix.zero_mul, Matrix.mul_zero]) ((hMemN x).1 hx).1 a ha
  have hPairMemH : ∀ x ∈ N, ∀ x' ∈ N, toSubmodule2 0 0 (0 : IsPowerProductForm g r ℂ) (scaledBoxBudget x x') ∈ H := fun x hx x' hx' => by
    have h1 := hH _ ((hMemN x).1 hx).1 _ ((hMemN x').1 hx').1
    rwa [blockMatrix_commutator_scalar_zero m1 z0 z0, sub_self, Matrix.zero_mul, Matrix.zero_mul, sub_self] at h1
  have hDecompose : ∀ h ∈ H, ∃ (n ζ : MatrixFamily g ℂ) (x y : IsPowerProductForm g r ℂ) (S : ReducedFourVertexData r ℂ),
      h = toSubmodule2 0 (n + ζ) (x + y) S ∧ n ∈ MixedShimura2.degreeBlock 𝔫 ∧ IsInfinitesimallySymplectic ζ ∧
      ζ * local_rules (hcLe2 (tau2 T)) = local_rules (hcLe2 (tau2 T)) * ζ ∧ (∀ b ∈ MixedShimura2.degreeBlock 𝔫, ζ * b = b * ζ) ∧
      (∀ z : MatrixFamily g ℂ, (∀ b ∈ MixedShimura2.degreeBlock 𝔫, z * b = b * z) → ζ * z = z * ζ) ∧
      (∀ y : IsPowerProductForm g r ℂ, (∀ a ∈ MixedShimura2.degreeBlock 𝔫, a * y = 0) → ζ * y = 0) ∧ x ∈ N ∧ (∀ a ∈ MixedShimura2.degreeBlock 𝔫, a * y = 0) ∧
      toSubmodule2 0 ζ y S ∈ H ∧ ∀ x ∈ N, ζ * x ∈ N := by
    intro h hh
    obtain ⟨a, v, S, h1, -, rfl, h2, h3⟩ := hUp h hh
    obtain ⟨ζ, k1_2, k2, hZetaLower, hZetaFirstTerm, hZetaMul, hZetaAux⟩ := exists_integral_descent_generator g 𝔫 _ a n0 h1 h2 h3
    have hZetaAnnihilates : ∀ y : IsPowerProductForm g r ℂ, (∀ a ∈ MixedShimura2.degreeBlock 𝔫, a * y = 0) → ζ * y = 0 := fun y hy => by
      ext i j
      exact congrFun (hZetaAux (fun k => y k j) fun b hb => funext fun i => congrFun (congrFun (hy b hb) i) j) i
    have h4 := H.sub_mem hh (hn _ k1_2)
    rw [lie_block_sub_lie_block m1, sub_self, sub_sub_cancel, sub_zero, sub_zero] at h4
    obtain ⟨y, hyMem16, y2⟩ := hIteratedContraction g r 𝔫 _ N v n0 fun b hb => ⟨hact ζ v S k2 hZetaFirstTerm h4 b hb, hst b hb⟩
    have h5 := H.sub_mem h4 ((hMemN _).1 hyMem16).1
    rw [lie_block_sub_lie_block m1, sub_self, sub_sub_cancel, sub_zero, sub_zero] at h5
    refine ⟨a - ζ, ζ, v - y, y, S, by rw [sub_add_cancel, sub_add_cancel], k1_2, k2, hZetaLower, hZetaFirstTerm, hZetaMul, hZetaAnnihilates, hyMem16, y2, h5,
      fun x hx => ?_⟩
    have hBracketMem := hH _ h5 _ ((hMemN x).1 hx).1
    rw [blockMatrix_commutator_scalar_zero m1 k2 z0, Matrix.mul_zero, Matrix.zero_mul, sub_self, Matrix.zero_mul, sub_zero, pairing_antisymm3,
      ((hMemN x).1 hx).2 y y2, neg_zero] at hBracketMem
    exact (hMemN _).2 ⟨hBracketMem, fun y hy => by rw [pairing_infSymplectic_adjoint k2, hZetaAnnihilates y hy, pairing_zero_right4, neg_zero]⟩
  have hw : ∀ (a : MatrixFamily g ℂ) (v : IsPowerProductForm g r ℂ) S, IsInfinitesimallySymplectic a →
      toSubmodule2 0 a v S * toSubmodule2 1 0 0 0 - toSubmodule2 1 0 0 0 * toSubmodule2 0 a v S = toSubmodule2 0 0 v ((2 : ℂ) • S) := fun a v S ha => by
    rw [blockMatrix_commutator m1 ha z0]; simp [pairing_zero_right4]
  obtain ⟨U, hU⟩ : ∃ U : Submodule ℂ (MatrixFamily (g + r) ℂ), ∀ z, z ∈ U ↔
      ∃ h ∈ H, h * toSubmodule2 1 0 (0 : IsPowerProductForm g r ℂ) 0 - toSubmodule2 1 0 0 0 * h = z :=
    ⟨H.map (LinearMap.mulRight ℂ (toSubmodule2 1 0 0 0) - LinearMap.mulLeft ℂ (toSubmodule2 1 0 0 0)), fun _ => Iff.rfl⟩
  intro A hA
  obtain ⟨h, hh, e⟩ := (hU _).1 (hM A hA U 1 0 0 0 z0 isSymm_zero (fun k hk z hz => by
    obtain ⟨h, hh, rfl⟩ := (hU z).1 hz
    obtain ⟨n, ζ, x, y, S, rfl, a1, a2, -, hDecompY, -, hBinaryProp, a7, hDecompB, hBinaryInv, -⟩ := hDecompose h hh
    obtain ⟨n', ζ', x', y', S', rfl, hNPrimeCondition, hZetaPrimeCondition, -, -, hDecompSPrime, hFirstBound, hSecondBound, hBBound, hCw, hDecompPrimeAux⟩ := hDecompose k hk
    have s1 : IsInfinitesimallySymplectic (n' + ζ') := (infSymplecticSubmodule g ℂ).add_mem (hDegreeBlock _ hNPrimeCondition) hZetaPrimeCondition
    rw [hw _ _ _ ((infSymplecticSubmodule g ℂ).add_mem (hDegreeBlock _ a1) a2), blockMatrix_commutator_scalar_zero m1 s1 z0]
    have h1 := hH _ hCw _ hBinaryInv
    rw [blockMatrix_commutator_scalar_zero m1 hZetaPrimeCondition a2, hDecompSPrime ζ hDecompY, sub_self, hFirstBound y hDecompB, hBinaryProp y' hBBound, sub_self] at h1
    refine (hU _).2 ⟨_, H.add_mem ((hMemN _).1 (N.add_mem (hst _ hNPrimeCondition x a7) (hDecompPrimeAux x a7))).1
      (H.smul_mem (2 : ℂ)⁻¹ (H.add_mem (hPairMemH x' hSecondBound x a7) h1)), ?_⟩
    rw [lie_block_add_lie_block m1, smul_lie_block2 m1, lie_block_add_lie_block m1]
    simp only [add_zero, mul_zero, smul_zero, zero_add]
    rw [hw _ _ _ z0, smul_inv_smul₀ two_ne_zero]
    congr 1
    · simp
    · simp [Matrix.mul_add, Matrix.add_mul, hFirstBound y hDecompB, hDecompB n' hNPrimeCondition]
    · rw [← pairing_bilin_apply (x' + y'), map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, pairing_bilin_apply, pairing_bilin_apply,
        pairing_bilin_apply, pairing_bilin_apply, pairing_antisymm3 y' x, ((hMemN x).1 a7).2 y' hBBound, ((hMemN x').1 hSecondBound).2 y hDecompB, neg_zero, add_zero,
        zero_add]) fun x hx => (hU _).2 ⟨x, hx, rfl⟩)
  obtain ⟨a, ha, v, hWitness, S, hS, rfl⟩ := (mem_mk_false_iff2 m1 hBlockDegree A).1 hA
  obtain ⟨n, ζ, x, y, S', rfl, a1, a2, a3, -, -, hBinaryProp, a7, -, hBinaryInv, hDecompAux⟩ := hDecompose h hh
  rw [toC_blockMatrix_zero_scalar, hw _ _ _ (toC_isInfSymplectic (hBlockDegree.1 a ha)), hw _ _ _ ((infSymplecticSubmodule g ℂ).add_mem (hDegreeBlock _ a1) a2)] at e
  obtain ⟨-, e1, e2⟩ := toSubmodule_injective2 m1 e
  have hCancelTwo := smul_right_injective _ (two_ne_zero (α := ℂ)) e2
  have hB : ∀ a ∈ 𝔫, ∀ a' ∈ 𝔫, MixedShimura2.toC a * (MixedShimura2.toC a' * local_rules (lowerUnit T)) ∈ N := fun a ha a' ha' => by
    have h1 := local_rules_mem_span (hNZeroCondition a' ha')
    rw [local_rules_mul2, toR, complexify_ratCast] at h1
    refine rationalSpan_le (N.comap (mulLeftLinearMap (Fin r) ℂ (MixedShimura2.toC a))) (fun w hw => (hMemN _).2 ⟨?_, fun y hy => ?_⟩) h1
    · have h2 := hA2 a ha 0 𝔫.zero_mem w hw
      rwa [toC_zero, Matrix.mul_zero, Matrix.zero_mul, sub_self] at h2
    · rw [mulLeftLinearMap_apply, pairing_infSymplectic_adjoint (toC_isInfSymplectic (hBlockDegree.1 a ha)), hy _ (toC_mem_complexSpan3 ha), pairing_zero_right4, neg_zero]
  obtain ⟨y₀, hyMem16, y2⟩ := hIteratedContraction g r 𝔫 _ N (local_rules (lowerUnit T)) n0 fun b hb => ⟨degreeBlock_le
    (N.comap (mulRightLinearMap (SymplecticIndex g) ℂ (local_rules (lowerUnit T)))) (fun A hA => cast_mem_of_mem_span _ (by
      rintro _ ⟨a, ha, a', ha', rfl⟩
      change MixedShimura2.toC (a * a' - a' * a) * local_rules (lowerUnit T) ∈ N
      rw [to_complex_sub, toC_mul4, toC_mul4, Matrix.sub_mul, Matrix.mul_assoc, Matrix.mul_assoc]
      exact N.sub_mem (hB a ha a' ha') (hB a' ha' a ha)) (hLCondition A hA)) hb, hst b hb⟩
  have h1 := hDecompAux _ hyMem16
  rw [Matrix.mul_sub, hBinaryProp y₀ y2, sub_zero] at h1
  have h2 := hPairMemH _ hyMem16 _ h1
  rw [← pairing_bilin_apply, map_sub, LinearMap.sub_apply, pairing_bilin_apply, pairing_bilin_apply, pairing_antisymm3 y₀, ((hMemN _).1 h1).2 y₀ y2, neg_zero,
    sub_zero] at h2
  refine ⟨_, H.sub_mem (H.add_mem (H.add_mem (hn _ (toC_mem_complexSpan3 ha)) ((hMemN x).1 a7).1) hBinaryInv)
    (H.add_mem ((hMemN _).1 h1).1 (H.smul_mem (2 : ℂ)⁻¹ h2)), ?_⟩
  rw [eq_comm, ← sub_eq_zero, ← ev_sub2, ← ev_centralizer_block_eq_zero m1 hHeightInput7 hT a2 a3, toC_blockMatrix_zero_scalar, smul_lie_block2 m1, lie_block_add_lie_block m1, lie_block_add_lie_block m1, lie_block_add_lie_block m1,
    lie_block_sub_lie_block m1, lie_block_sub_lie_block m1, ← e1, ← hCancelTwo]
  congr 2 <;> simp

end MixedShimura2.AnalyticUniformization.ThetaTensorPowerProperties
