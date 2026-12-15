/- Reading edition
Shows that point-count hypotheses descend along field embeddings and that point
construction commutes with embeddings, then applies the dimension ultraproduct hypothesis.
-/

import P.UniformPoints.Q.QuantitativeReductionFramework
import P.Hypersurfaces.F.FieldEmbeddingTransferOfCertificates
import P.AdditionalResults.R.RationalPointPropertyTransfer
import P.UniformPoints.I.ImplicitDerivativeAlgebraicity
import P.UniformPoints.C.CountableFieldAndBasisDescent

set_option autoImplicit false
noncomputable section
namespace UniformPoints2.FieldDescent
open MvPolynomial IntermediateField Set
open SmoothHypersurfaces2.Vojta (HasBoundedRationalExpression HasBoundedAlgebraicRelation)
open BoundContext (defectIdeal)

theorem point_count_hypotheses_of_map {K L : Type} [Field K] [Field L] (φ : K →+* L) {m C N s r : ℕ} {κ : Fin C → K} {ξ : Fin N → K} {η : Fin s ⊕ Fin r → K} {f : Option (Fin r) → K}
    (h : AdmissibleData2 m (φ ∘ κ) (φ ∘ ξ) (φ ∘ η) (φ ∘ f)) : AdmissibleData2 m κ ξ η f := by
  obtain ⟨a, b, c, d, e⟩ := h
  refine ⟨a, b, (map_ne_zero φ).1 c, fun o => ⟨(SmoothHypersurfaces2.Vojta.FieldEmbeddingTransfer.isAlgebraic_transfer φ _).1 ?_, (SmoothHypersurfaces2.Vojta.FieldEmbeddingTransfer.has_bounded_rational_expression_map_iff φ).1 ?_⟩, fun o => (SmoothHypersurfaces2.Vojta.FieldEmbeddingTransfer.has_bounded_rational_expression_map_iff φ).1 ?_⟩
  · rw [Sum.comp_elim]
    exact (d o).1
  · rw [Sum.comp_elim]
    exact (d o).2
  · rw [Sum.comp_elim]
    exact e o
theorem point_to_model_map {K L : Type} [Field K] [Field L] (φ : K →+* L) {C : ℕ} (N : ℕ) (κ : Fin C → K) (e : ℕ → K) (i : ℕ) : point2 N (φ ∘ κ) (φ ∘ e) i = φ ∘ point2 N κ e i :=
  funext fun j => by simp [point2]

theorem point_count_of_dimension_ultraproduct (up : UniformPoints2.DimensionUltraproduct) : UniformPoints2.coreWithoutComplexEmbedding := by
  rintro ⟨c, hc, H⟩
  refine ⟨c, hc, fun σ k _ _ _ K L _ _ _ _ j m C N s r κ ξ η f _ l hGen Ω _ _ ρ e heSpec id => ?_⟩
  obtain ⟨top, tb, ind, hy, hyRest⟩ := hGen
  obtain ⟨F, _, _, cl, hFCard, hFSub, hS⟩ := small ((countable_range κ).union (countable_range (ρ ∘ e)))
  obtain ⟨_, _⟩ := tow F k K
  obtain ⟨_, _⟩ := tow F k L
  choose coeffs17 hCoeffEq40 using fun i => hS (Or.inl (mem_range_self i))
  obtain ⟨Ω₀, _, hOmegaZero, ρ₀, e₀, hRhoZero⟩ := cut2 ρ (algebraMap F k) e fun n => hS (Or.inr (mem_range_self n))
  clear hS
  obtain rfl : κ = algebraMap F k ∘ coeffs17 := funext fun i => (hCoeffEq40 i).symm
  obtain ⟨K₀, _, _, iK, hKZeroGen, rfl, mem_of_basis_mem2, -⟩ := gen F η
  obtain ⟨L₀, _, _, iL, hLZeroGen, rfl, -, hGen2⟩ := gen F ξ
  have e1 : ∀ (W : IntermediateField F L) i, (algebraMap k L ∘ algebraMap F k ∘ coeffs17) i ∈ W := fun W i => by
    have := W.algebraMap_mem (coeffs17 i)
    rwa [IsScalarTower.algebraMap_apply F k L] at this
  obtain ⟨j₀, hj⟩ := exists_lift_of_generators_mem_field_range ((j.restrictScalars F).comp iK) iL mem_of_basis_mem2 fun o => mem_of_bounded_rational_expression (hy.2.2.2.1 o).2 _ (Sum.rec (e1 _) fun i => ⟨hLZeroGen i, rfl⟩)
  choose f₀ hfLift2 using fun o => mem_of_bounded_rational_expression (hy.2.2.2.2 o) ((j.restrictScalars F).comp iK).fieldRange (Sum.rec (e1 _) fun i => ⟨hKZeroGen i, rfl⟩)
  obtain rfl : f = iK ∘ f₀ := funext fun o => (j.injective (hfLift2 o)).symm
  have hy₀ : AdmissibleData2 m (algebraMap F L₀ ∘ coeffs17) hLZeroGen (j₀ ∘ hKZeroGen) (j₀ ∘ f₀) := point_count_hypotheses_of_map (iL : L₀ →+* L) (by
    rw [show (iL : L₀ →+* L) ∘ algebraMap F L₀ ∘ coeffs17 = algebraMap k L ∘ algebraMap F k ∘ coeffs17 from funext fun i => (iL.commutes _).trans (IsScalarTower.algebraMap_apply F k L _),
      show (iL : L₀ →+* L) ∘ j₀ ∘ hKZeroGen = j ∘ iK ∘ hKZeroGen from funext fun i => hj _, show (iL : L₀ →+* L) ∘ j₀ ∘ f₀ = j ∘ iK ∘ f₀ from funext fun i => hj _]
    exact hy)
  have hTransBasis : IsTranscendenceBasis F (hKZeroGen ∘ .inr) := transcendence_basis_of_alg_generators (algebraic_independent_of_map (K := k) iK tb.1) mem_of_basis_mem2 fun o =>
    is_algebraic_of_bounded_annihilator (y := Sum.elim (algebraMap F K₀ ∘ coeffs17) (hKZeroGen ∘ .inr)) ((SmoothHypersurfaces2.Vojta.FieldEmbeddingTransfer.isAlgebraic_transfer (j₀ : K₀ →+* L₀) _).1 (by
      rw [Sum.comp_elim, show (j₀ : K₀ →+* L₀) ∘ algebraMap F K₀ ∘ coeffs17 = algebraMap F L₀ ∘ coeffs17 from funext fun i => j₀.commutes _]
      exact (hy₀.2.2.2.1 o).1)) _ (Sum.rec (fun i => IntermediateField.algebraMap_mem _ (coeffs17 i)) fun i => subset_adjoin F _ (mem_range_self i))
  have fr : UniformBounds2.GridBoundary k iK := ⟨top_le_iff.1 (top ▸ adjoin.mono _ _ _ (range_comp_subset_range _ _)), tb.cardinalMk_eq_trdeg.symm.trans hTransBasis.cardinalMk_eq_trdeg⟩
  have hAlgIndep : AlgebraicIndependent F fun i => f₀ (some i) / f₀ none := algebraic_independent_of_map (K := k) iK (by
    rw [show (iK ∘ fun i => f₀ (some i) / f₀ none) = fun i => (iK ∘ f₀) (some i) / (iK ∘ f₀) none from funext fun i => map_div₀ iK _ _]
    exact ind)
  have : CharZero L₀ := charZero_of_injective_algebraMap (algebraMap F L₀).injective
  have : CharZero Ω₀ := hOmegaZero.charZero
  have e2 : ∀ i P, aeval (point2 N (algebraMap F k ∘ coeffs17) (ρ ∘ e) i) (map (algebraMap F k) P) = algebraMap F k (aeval (point2 N coeffs17 (ρ₀ ∘ e₀) i) P) := fun i P => by
    rw [hRhoZero, point_to_model_map]
    exact aeval_map_comp_embedding k (Algebra.ofId F k) _ P
  obtain ⟨n, hn, P, hPDeg, hPNe, hP⟩ := H σ F K₀ L₀ j₀ m C N s r coeffs17 hLZeroGen hKZeroGen f₀ (copyIndex L₀) l ⟨mem_of_basis_mem2, hTransBasis, hAlgIndep, hy₀, fun o p => hyRest o (up F k K K₀ iK cl fr _ _ m _ p)⟩ Ω₀ ρ₀ e₀
    (UniformBounds2.LangFieldBounds.hasPoints_of_algHom hOmegaZero.toRatAlgHom heSpec) fun i P p => (map_eq_zero (algebraMap F k)).1 ((e2 i P).symm.trans (id i (show aeval (iL ∘ hLZeroGen) (map (algebraMap F k) P) = 0 by
      rw [aeval_map_comp_embedding, show aeval hLZeroGen P = 0 from p, map_zero])))
  refine ⟨n, hn, map (algebraMap F k) P, fun p => hPDeg ((map_eq_zero iL).1 ((aeval_map_comp_embedding k iL hLZeroGen P).symm.trans p)), ?_, fun i p => (e2 i P).trans ?_⟩
  · exact (Finset.sup_mono (support_map_subset _ P)).trans hPNe
  · exact (map_eq_zero _).2 (hP i p)
end UniformPoints2.FieldDescent
