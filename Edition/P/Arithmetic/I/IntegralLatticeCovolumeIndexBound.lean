/- Reading edition
Builds a basis of the mixed embedding of integral vectors via a Kronecker product matrix,
computes the lattice covolume as a discriminant power, and bounds lattice indices
accordingly.
-/

import P.Arithmetic.L.LatticeMinimaAndCovolumeReductions

noncomputable section
namespace ArithmeticCore.FixedDegree2
open NumberField NumberField.mixedEmbedding Matrix MeasureTheory
open ArithmeticCore.Roth2.Subspace2 (mixedEmbeddingCoords mixed_coordinates_apply)
open scoped Classical Kronecker

namespace MixedEmbeddingCovolumeBound

variable (F : Type) [Field F] [NumberField F] (n : ℕ)

def basisIndexEquiv : Module.Free.ChooseBasisIndex ℤ (𝓞 F) ≃ index F :=
  Fintype.equivOfCardEq (by
    rw [← Module.finrank_eq_card_chooseBasisIndex, RingOfIntegers.rank,
      ← NumberField.mixedEmbedding.finrank (K := F),
      Module.finrank_eq_card_basis (mixedEmbedding.stdBasis F)])

def stdBasisMatrix : Matrix (index F) (index F) ℝ :=
  (mixedEmbedding.stdBasis F).toMatrix ((latticeBasis F).reindex (basisIndexEquiv F))

theorem abs_det_stdBasis :
    |(stdBasisMatrix F).det| = (2⁻¹ : ℝ) ^ InfinitePlace.nrComplexPlaces F * Real.sqrt |(discr F : ℝ)| := by
  have h := ZSpan.measure_fundamentalDomain ((latticeBasis F).reindex (basisIndexEquiv F))
    volume (mixedEmbedding.stdBasis F)
  rw [ZSpan.fundamentalDomain_reindex, volume_fundamentalDomain_latticeBasis,
    volume_fundamentalDomain_stdBasis, mul_one] at h
  have h2 := congrArg ENNReal.toReal h
  rw [ENNReal.toReal_ofReal (abs_nonneg _)] at h2
  rw [stdBasisMatrix, ← Module.Basis.det_apply, ← h2, ENNReal.toReal_mul, ENNReal.toReal_pow,
    ENNReal.toReal_inv, ENNReal.toReal_ofNat, ENNReal.coe_toReal, Real.coe_sqrt, coe_nnnorm,
    Int.norm_eq_abs]

theorem stdBasisMatrix_det_ne_zero : (stdBasisMatrix F).det ≠ 0 := by
  intro h
  have h1 := abs_det_stdBasis F
  rw [h, abs_zero] at h1
  have hD : (0 : ℝ) < |(discr F : ℝ)| :=
    abs_pos.2 (by exact_mod_cast NumberField.discr_ne_zero (K := F))
  have h2 : 0 < (2⁻¹ : ℝ) ^ InfinitePlace.nrComplexPlaces F * Real.sqrt |(discr F : ℝ)| :=
    mul_pos (pow_pos (by norm_num) _) (Real.sqrt_pos.2 hD)
  linarith

def embeddedIntegralBasis (p : index F × Fin n) : index F × Fin n → ℝ :=
  mixedEmbeddingCoords F n (Pi.single p.2 (integralBasis F ((basisIndexEquiv F).symm p.1)))

theorem basisMatrix_eq_kronecker :
    Matrix.of (embeddedIntegralBasis F n) = (stdBasisMatrix F)ᵀ ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ) := by
  ext ⟨τ, k⟩ ⟨τ', k'⟩
  simp only [Matrix.of_apply, embeddedIntegralBasis, mixed_coordinates_apply, Matrix.kroneckerMap_apply,
    Matrix.transpose_apply, Matrix.one_apply, stdBasisMatrix, Module.Basis.toMatrix_apply,
    Module.Basis.reindex_apply, latticeBasis_apply, Pi.single_apply]
  by_cases h : k' = k
  · subst h
    simp
  · simp [h, Ne.symm h]

theorem det_blockMatrix_eq_pow : (Matrix.of (embeddedIntegralBasis F n)).det = (stdBasisMatrix F).det ^ n := by
  rw [basisMatrix_eq_kronecker, det_kronecker, det_transpose, det_one, one_pow, mul_one, Fintype.card_fin]

def embeddingBasis : Module.Basis (index F × Fin n) ℝ (index F × Fin n → ℝ) :=
  (Pi.basisFun ℝ _).map (Matrix.toLinearEquiv' (Matrix.of (embeddedIntegralBasis F n))ᵀ
    (Matrix.invertibleOfIsUnitDet _ (by
      rw [det_transpose, det_blockMatrix_eq_pow]
      exact (pow_ne_zero _ (stdBasisMatrix_det_ne_zero F)).isUnit)))

theorem basis_eq_matrix (p : index F × Fin n) : embeddingBasis F n p = embeddedIntegralBasis F n p := by
  rw [embeddingBasis, Module.Basis.map_apply, Pi.basisFun_apply]
  change Matrix.toLin' (Matrix.of (embeddedIntegralBasis F n))ᵀ (Pi.single p 1) = _
  rw [Matrix.toLin'_apply, Matrix.mulVec_single_one]
  simp

theorem covolume_span_eq_det_pow :
    ZLattice.covolume (Submodule.span ℤ (Set.range (embeddingBasis F n))) = |(stdBasisMatrix F).det| ^ n := by
  rw [ZLattice.covolume_eq_measure_fundamentalDomain _ volume
    (ZSpan.isAddFundamentalDomain (embeddingBasis F n) volume), ZSpan.volume_real_fundamentalDomain]
  have h : Matrix.of ⇑(embeddingBasis F n) = Matrix.of (embeddedIntegralBasis F n) := by
    ext p q
    rw [Matrix.of_apply, Matrix.of_apply, basis_eq_matrix]
  rw [h, det_blockMatrix_eq_pow, abs_pow]

def integerLatticeEmbedding : (Fin n → 𝓞 F) →ₗ[ℤ] (index F × Fin n → ℝ) :=
  ((mixedEmbeddingCoords F n).comp ((algebraMap (𝓞 F) F).toAddMonoidHom.compLeft (Fin n))).toIntLinearMap

theorem embed_eq_apply (y : Fin n → 𝓞 F) :
    integerLatticeEmbedding F n y = mixedEmbeddingCoords F n fun k => algebraMap (𝓞 F) F (y k) := rfl

omit [NumberField F] in
theorem algebraMap_single (k : Fin n) (x : 𝓞 F) :
    (fun j => algebraMap (𝓞 F) F ((Pi.single k x : Fin n → 𝓞 F) j)) =
      Pi.single k (algebraMap (𝓞 F) F x) := by
  funext j
  by_cases h : j = k
  · subst h; simp
  · simp [h]

theorem range_integer_embedding_eq_span :
    LinearMap.range (integerLatticeEmbedding F n) = Submodule.span ℤ (Set.range (embeddingBasis F n)) := by
  apply le_antisymm
  · rintro _ ⟨y, rfl⟩
    let integralBasis2 := Pi.basis fun _ : Fin n => RingOfIntegers.basis F
    rw [← integralBasis2.sum_repr y, map_sum]
    refine Submodule.sum_mem _ fun q _ => ?_
    rw [map_smul]
    refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨(basisIndexEquiv F q.2, q.1), ?_⟩)
    rw [basis_eq_matrix, embeddedIntegralBasis, embed_eq_apply, Pi.basis_apply, algebraMap_single,
      Equiv.symm_apply_apply, integralBasis_apply]
  · rw [Submodule.span_le]
    rintro _ ⟨p, rfl⟩
    refine ⟨Pi.single p.2 (RingOfIntegers.basis F ((basisIndexEquiv F).symm p.1)), ?_⟩
    rw [basis_eq_matrix, embeddedIntegralBasis, embed_eq_apply, algebraMap_single, integralBasis_apply]

theorem mixed_embedding_coords_injective : Function.Injective (mixedEmbeddingCoords F n) := by
  refine (injective_iff_map_eq_zero (mixedEmbeddingCoords F n)).2 fun z hz => ?_
  funext k
  have hIdentity2 : mixedEmbedding F (z k) = 0 := by
    apply (mixedEmbedding.stdBasis F).repr.injective
    ext τ
    have := congrFun hz (τ, k)
    simpa [mixed_coordinates_apply] using this
  simpa using (map_eq_zero_iff _ (mixedEmbedding F).injective).1 hIdentity2

theorem mixed_lattice_span_eq_map :
    (Submodule.span ℤ (Set.range (embeddingBasis F n))).toAddSubgroup =
      (integralVectorSubgroup F n).map (mixedEmbeddingCoords F n) := by
  rw [← range_integer_embedding_eq_span]
  ext y
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨fun k => algebraMap (𝓞 F) F (x k), fun k => (x k).isIntegral_coe, rfl⟩
  · rintro ⟨z, hz, rfl⟩
    exact ⟨fun k => ⟨z k, hz k⟩, rfl⟩

end MixedEmbeddingCovolumeBound

open MixedEmbeddingCovolumeBound in
theorem mixed_embedding_covolume_bound : MixedEmbeddingCovolumeBound := by
  intro F _ _ n Λ N hN hle hden
  set L₀ := Submodule.span ℤ (Set.range (embeddingBasis F n)) with hLogEstimate
  set L := (Λ.map (mixedEmbeddingCoords F n)).toIntSubmodule with hL
  have hSubfieldLe2 : L₀ ≤ L := by
    intro y hy
    have hy' : y ∈ L₀.toAddSubgroup := hy
    rw [hLogEstimate, mixed_lattice_span_eq_map] at hy'
    exact AddSubgroup.map_mono hle hy'
  have hmul : ∀ y ∈ L, (N : ℤ) • y ∈ L₀ := by
    rintro _ ⟨z, hz, rfl⟩
    have h : (N : ℤ) • mixedEmbeddingCoords F n z ∈ L₀.toAddSubgroup := by
      rw [hLogEstimate, mixed_lattice_span_eq_map, ← map_zsmul]
      refine ⟨(N : ℤ) • z, fun k => ?_, rfl⟩
      simpa [Pi.smul_apply, zsmul_eq_mul] using hden z hz k
    exact h
  have : DiscreteTopology L := by
    refine DiscreteTopology.of_continuous_injective
      (f := fun y : L => (⟨(N : ℤ) • (y : index F × Fin n → ℝ), hmul y y.2⟩ : L₀))
      ((continuous_const_smul _).comp continuous_subtype_val |>.subtype_mk _) ?_
    intro y y' h
    have h' : (N : ℤ) • (y : index F × Fin n → ℝ) = (N : ℤ) • (y' : index F × Fin n → ℝ) :=
      congrArg Subtype.val h
    exact Subtype.ext (smul_right_injective _ (by exact_mod_cast hN.ne') h')
  have : IsZLattice ℝ L := ⟨by
    refine eq_top_iff.2 ?_
    rw [← (IsZLattice.span_top : Submodule.span ℝ (L₀ : Set (index F × Fin n → ℝ)) = ⊤)]
    exact Submodule.span_mono hSubfieldLe2⟩
  refine ⟨L, inferInstance, inferInstance, ?_, ?_⟩
  · rintro _ ⟨z, hz, rfl⟩
    exact ⟨z, hz, rfl⟩
  · have hrel : L₀.toAddSubgroup.relIndex L.toAddSubgroup =
        ((integralVectorSubgroup F n).addSubgroupOf Λ).index := by
      rw [mixed_lattice_span_eq_map]
      exact AddSubgroup.relIndex_map_map_of_injective _ _ (mixed_embedding_coords_injective F n)
    have hcov := ZLattice.covolume_div_covolume_eq_relIndex L₀ L hSubfieldLe2
    rw [hrel, div_eq_iff (ZLattice.covolume_pos L volume).ne'] at hcov
    rw [mul_comm, ← hcov, covolume_span_eq_det_pow, abs_det_stdBasis]
    refine pow_le_pow_left₀ (by positivity) ?_ _
    exact mul_le_of_le_one_left (Real.sqrt_nonneg _) (pow_le_one₀ (by norm_num) (by norm_num))

end ArithmeticCore.FixedDegree2
