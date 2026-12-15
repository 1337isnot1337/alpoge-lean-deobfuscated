/- Reading edition
Represents iterated matrix words applied to vectors as multilinear maps and relates
operator products to coordinate vectors, then derives the data existence statement.
-/

import P.Varieties.A.AnalyticConstructionHypotheses
import P.Varieties.L.LinearExtensionAndHilbertEmbedding
set_option autoImplicit false

noncomputable section
open MvPolynomial Topology MeasureTheory UniformSpace
open Filter hiding map
open Matrix hiding vec
open scoped ContDiff ComplexOrder InnerProductSpace
open SmoothHypersurfaces2 SmoothHypersurfaces2.OperatorModel
namespace ProjectiveVarieties2.OperatorModel
theorem ThetaMatrices.exists_multilinear_of_matrix_word {A : Type} [AddCommGroup A] [Module ℂ A] {k : ℕ} (θ : A →ₗ[ℂ] Matrix (Fin k) (Fin k) ℂ)
    (ι : EuclideanSpace ℂ (Fin k) →ₗᵢ[ℂ] EllTwo) (x : Fin k → ℂ) (j : ℕ) : ∃ ϑ : MultilinearMap ℂ (fun _ : Fin j => A) EllTwo,
      ∀ ξ, ϑ ξ = ι (ev ((List.ofFn fun i => θ (ξ i)).prod *ᵥ x)) :=
  ⟨(ι.toLinearMap ∘ₗ (WithLp.linearEquiv 2 ℂ (Fin k → ℂ)).symm.toLinearMap ∘ₗ
    (Matrix.toLin' (R := ℂ)).toLinearMap.flip x).compMultilinearMap
      ((MultilinearMap.mkPiAlgebraFin ℂ j _).compLinearMap fun _ => θ), fun _ => rfl⟩

theorem ThetaMatrices.wordCoords {n r j : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] {G : FormFiberModel n V} {Z : KahlerManifold n} (K : SectionHilbertModel G Z)
    (b : Fin r → Completion K.S) (μ : Fin j → Z.M → E n →L[ℝ] E n) (Ω : Z.M → ℂ) {f : Fin j → Matrix (Fin r) (Fin r) ℂ}
    (h : ∀ i, f i = selfOpMatrix b (K.endoAction (μ i))) : (List.ofFn f).prod *ᵥ co b (K.top Ω) = K.wordCoords b (List.ofFn μ) Ω := by
  rw [SectionHilbertModel.wordCoords, List.map_ofFn, funext h]
  rfl

theorem data_existence_of_inputs : ProjectiveGeometryInputs → DeterminantFormLaws2 → lineFieldExistence → dataExistence := by
  intro o t1 hRhoInvMul σ J J'
  have om := o.modelsExist
  have hOField := o.FormFiber
  have hOStruct := o.cellDecomposition
  obtain ⟨m, ⟨Γ⟩⟩ := o.hOneLe11 (σ.r * σ.n)
  have h1 : ∀ G : J' → ComplexPolynomial σ.N', ∃ (Z : KahlerManifold (σ.r * σ.n)) (ε : Z.M → SquareMatrix σ.N'),
      (∃ (Z' : KahlerManifold (σ.r * σ.n)) (ε' : Z'.M → SquareMatrix σ.N'), IsProjectiveEmbedding σ.d' G Z' ε') → IsProjectiveEmbedding σ.d' G Z ε := fun G => by
    by_cases h : ∃ (Z' : KahlerManifold (σ.r * σ.n)) (ε' : Z'.M → SquareMatrix σ.N'), IsProjectiveEmbedding σ.d' G Z' ε'
    · exact h.imp fun _ h => h.imp fun _ h _ => h
    · exact ⟨@KahlerManifold.mk _ Empty _ _ _ (ChartedSpace.empty _ _) (fun x => x.elim) (fun x => x.elim) (fun x => x.elim) fun x => x.elim,
        fun _ => 0, fun q => (h q).elim⟩
  choose Z ε hDataZ using h1
  have K := fun G => (om _ _ Γ (Z G)).1.some
  choose b hb using fun G => ((om _ _ Γ (Z G)).2 (K G)).2
  have ι := fun r => (modelsInput.nonempty_isometry_to_lp (Fin r × Fin r)).some
  have ι' := fun r => (modelsInput.nonempty_isometry_to_lp (Fin r)).some
  have h2 : ∀ G, ∃ θ : (J' → ComplexPolynomial σ.N') →ₗ[ℂ] Matrix (Fin (K G).subspaceRank) (Fin (K G).subspaceRank) ℂ, IsProjectiveEmbedding σ.d' G (Z G) (ε G) →
      ∀ ξ μ, IsDeformationClass σ.d' G ξ (ε G) μ → θ ξ = selfOpMatrix (b G) ((K G).endoAction μ) := fun G => by
    by_cases h : IsProjectiveEmbedding σ.d' G (Z G) (ε G)
    swap
    · exact ⟨0, fun q => (h q).elim⟩
    have v := fun ξ => (hOStruct.1 _ _ _ J' G ξ _ _ h).2
    have f := fun ξ μ compositeMap μ' p q => hOField _ _ Γ _ (K G) _ _ (hb G) μ μ' ((v ξ).2 μ p).1 ((v compositeMap).2 μ' q).1
    refine (modelsInput.exists_linear_of_relation (fun ξ μ => IsDeformationClass σ.d' G ξ (ε G) μ) _ (v 0).1
      (fun a ξ μ compositeMap μ' p q => ⟨_, ((v ξ).2 μ p).2.2 a compositeMap μ' q, ?_⟩) fun μ μ' p q => ?_).imp fun _ h _ => h
    · rw [((f _ _ _ _ p q).1 a).2, map_add, map_smul]
    · exact (f _ _ _ _ p q).2.1 (((v 0).2 μ p).2.1 μ' q)
  choose θ hθ using h2
  have h3 : ∀ G' (P : PatchPolynomials σ ℂ), ∃ (Ω : (Z G').M → ℂ) (e : Fin σ.r → (Z G').M → SquareMatrix σ.N)
      (γ : Fin σ.r → (Z G').M → SquareMatrix (σ.r * σ.n)), IsProjectiveEmbedding σ.d' G' (Z G') (ε G') → ∀ G : J → ComplexPolynomial σ.N, IsCompatiblePatch G G' P →
        isTopFormRepresentation G' P (ε G') Ω ∧ isPushedLineField G' P (ε G') 1 e ∧ ∀ i, IsPulledBackFubiniStudy (e i) (γ i) := fun G' P => by
    by_cases h : IsProjectiveEmbedding σ.d' G' (Z G') (ε G') ∧ ∃ G : J → ComplexPolynomial σ.N, IsCompatiblePatch G G' P
    · obtain ⟨pj, G, hP⟩ := h
      obtain ⟨Ω, hOmega⟩ := (t1 σ J J' G G' P _ _ hP pj).1
      obtain ⟨⟨e, he⟩, hl⟩ := hRhoInvMul σ J J' G G' P _ _ hP pj 1 (by simp)
      choose γ hγ using fun i => o.PullbackMetricConstruction _ _ _ (e i) ((hl e he).1 i)
      exact ⟨Ω, e, γ, fun _ _ _ => ⟨hOmega, he, hγ⟩⟩
    · exact ⟨0, 0, 0, fun pj G hP => (h ⟨pj, G, hP⟩).elim⟩
  choose Ω e γ h3 using h3
  choose ϑ hThetaSpec16 using fun G' => ThetaMatrices.exists_multilinear_of_matrix_word (θ G') (ι' _)
  refine ⟨⟨m, Γ, Z, ε, K, Ω, e, γ, fun G' => ((√((K G').subspaceRank : ℝ) : ℝ) : ℂ)⁻¹ • ((ι _).toLinearMap ∘ₗ exists_bounded_bezout_coefficients ∘ₗ θ G'),
    fun G' P => ϑ G' (co (b G') ((K G').top (Ω G' P)))⟩, fun G' h => ⟨hDataZ G' h, ?_, fun G P => h3 G' P (hDataZ G' h) G⟩⟩
  rintro _ rfl
  refine ⟨b G', ι _, ι' _, hb G', fun ξ μ v => ?_, fun P j ξ μ v => (hThetaSpec16 G' _ j ξ).trans ?_⟩
  · exact congrArg (fun M => ((√((K G').subspaceRank : ℝ) : ℝ) : ℂ)⁻¹ • ι _ (exists_bounded_bezout_coefficients M)) (hθ G' (hDataZ G' h) ξ μ v)
  · exact congrArg (fun u => ι' (K G').subspaceRank (ev u)) (ThetaMatrices.wordCoords (K G') (b G') μ (Ω G' P) fun i => hθ G' (hDataZ G' h) _ _ (v i))

end ProjectiveVarieties2.OperatorModel
