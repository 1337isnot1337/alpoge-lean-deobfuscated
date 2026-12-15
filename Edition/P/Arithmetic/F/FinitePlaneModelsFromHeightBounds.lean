/- Reading edition
Derives a finite list of irreducible plane equations representing function fields of fixed
genus with good reduction outside a prescribed finite set.
-/

module
public import P.Arithmetic.C.ChartTreeAssemblyForPlaneModelBounds
public import P.Arithmetic.F.FieldBaseChangeAndTranscendence
public import P.Arithmetic.F.FiniteBivariatePolynomialsOfBoundedHeight
public import P.Arithmetic.P.PrincipalKernelOfBivariateEvaluation
public import P.Arithmetic.F.FractionFieldPresentationByEvaluation

@[expose] public section

noncomputable section

namespace ArithmeticCore.FrobeniusProjectiveFiltration

open NumberField IsDedekindDomain IntermediateField Module

def FinitePlaneModelList : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (g : ℕ) (S : Finset (HeightOneSpectrum (𝓞 F))), 2 ≤ g →
    ∃ T : Finset (MvPolynomial (Fin 2) F),
      ∀ (K L : Type) [Field K] [Field L] [Algebra F K] [Algebra F L] [Algebra K L] [Algebra (AlgebraicClosure F) L]
        [IsScalarTower F K L] [IsScalarTower F (AlgebraicClosure F) L],
        Algebra.IsPushout F K (AlgebraicClosure F) L → coordinateData.V.hasGraphSizeBound (AlgebraicClosure F) L →
        coordinateData.V.genus2 (AlgebraicClosure F) L = g → (∀ l ∉ S, HasGoodFrobeniusReduction K (AlgebraicClosure F) L l) →
          ∃ G ∈ T, Irreducible G ∧ Nonempty (K ≃ₐ[F] FractionRing (MvPolynomial (Fin 2) F ⧸ Ideal.span {G}))

theorem exists_transcendental_generator {F K k L σ : Type} [Field F] [Field K] [Field k] [Field L]
    [Algebra F K] [Algebra F k] [Algebra K L] [Algebra k L] [Algebra F L] [IsScalarTower F K L]
    [IsScalarTower F k L] [Algebra.IsPushout F K k L] [coordinateData.V.hasGraphSizeBound k L] {z : σ → K}
    (hz : adjoin F (Set.range z) = ⊤) : ∃ i, Transcendental F (z i) := by
  by_contra! h
  have htop := adjoin_eq_top_base_change k L hz
  have hle : adjoin k (algebraMap K L '' Set.range z) ≤ algebraicClosure k L := by
    rw [adjoin_le_iff]
    rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
    exact mem_algebraicClosure_iff.mpr
      (((not_not.mp (h i)).algebraMap (A := L)).tower_top k)
  obtain ⟨t, ht, -⟩ := coordinateData.V.hasGraphSizeBound.ex (k := k) (F := L)
  have hmem : t ∈ algebraicClosure k L := hle (htop ▸ mem_top)
  exact ht (mem_algebraicClosure_iff.mp hmem)

theorem finite_models_of_plane_model_bound (h : UniformPlaneHeightBound) : FinitePlaneModelList := by
  intro F _ _ g S hg
  obtain ⟨A, hA⟩ := h g (finrank ℚ F) hg
  refine ⟨(finite_polynomials_of_degree_height_le F (8 * g - 8) (A * conductorSize2 F S)).toFinset, ?_⟩
  intro K L _ _ _ _ _ _ _ _ hp hf hgen hS
  obtain ⟨z, G, hz, hG, h0, hd, hh⟩ := hA F rfl K L hp hf hgen S hS
  refine ⟨G, (Set.Finite.mem_toFinset _).2 ⟨hd, hh⟩, hG, fraction_ring_equiv_of_generators hz ?_⟩
  exact ker_aeval_eq_span_irreducible
    (exists_transcendental_generator (k := AlgebraicClosure F) (L := L) hz) hG h0

theorem finite_models_of_local_estimate (h : LocalLogSumBound) : FinitePlaneModelList :=
  finite_models_of_plane_model_bound (plane_model_bound_of_local_estimate h)

end ArithmeticCore.FrobeniusProjectiveFiltration
