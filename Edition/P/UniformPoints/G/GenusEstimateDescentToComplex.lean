/- Reading edition
Shows admissible descent data over a large field restricts to a finitely generated
intermediate field, and uses an ultraproduct dimension input to reduce the general
statement to fields embeddable into ℂ.
-/

import P.UniformPoints.A.AdmissibleSetupCollisionAssembly
import P.UniformPoints.P.PointCountHypothesesUnderEmbeddings

set_option autoImplicit false
noncomputable section
namespace UniformPoints2.Proofs
open MvPolynomial IntermediateField Set UniformPoints2.FieldDescent
open SmoothHypersurfaces2.Vojta (HasBoundedRationalExpression HasBoundedAlgebraicRelation)
open BoundContext (defectIdeal)
variable {F k K L L₀ : Type} [Field F] [Field k] [Field K] [Field L] [Field L₀] [CharZero F] [IsAlgClosed F] [Algebra F k] [Algebra k K] [Algebra k L] [Algebra F L] [IsScalarTower F k L]
  [Algebra F L₀] (iL : L₀ →ₐ[F] L) {j : K →ₐ[k] L} {m C N s r : ℕ} {coeffs17 : Fin C → F} {points7 : Fin N → L₀} {f : Option (Fin r) → K}
omit [CharZero F] [IsAlgClosed F] in
theorem mapped_kappa_mem (W : IntermediateField F L) (i : Fin C) : (algebraMap k L ∘ algebraMap F k ∘ coeffs17) i ∈ W := by
  have := W.algebraMap_mem (coeffs17 i)
  rwa [IsScalarTower.algebraMap_apply F k L] at this
theorem exists_descent_along_embeddings (up : UniformPoints2.DimensionUltraproduct) [Algebra F K] [IsScalarTower F k K] {K₀ : Type} [Field K₀] [Algebra F K₀] (iK : K₀ →ₐ[F] K) (j₀ : K₀ →ₐ[F] L₀) (hj : ∀ a, iL (j₀ a) = j (iK a))
    {generators10 : Fin s ⊕ Fin r → K₀} (hAdjoinTop29 : adjoin F (range generators10) = ⊤) (hSpec69 : hRankMul m (algebraMap F k ∘ coeffs17) (iL ∘ points7) j (iK ∘ generators10) f) : ∃ f₀, hRankMul m coeffs17 points7 j₀ generators10 f₀ := by
  obtain ⟨top, tb, ind, hy, hBasis⟩ := hSpec69
  choose f₀ hfLift2 using fun o => mem_of_bounded_rational_expression (hy.2.2.2.2 o) ((j.restrictScalars F).comp iK).fieldRange (Sum.rec (mapped_kappa_mem _) fun i => ⟨generators10 i, rfl⟩)
  obtain rfl : f = iK ∘ f₀ := funext fun o => (j.injective (hfLift2 o)).symm
  have hy₀ : AdmissibleData2 m (algebraMap F L₀ ∘ coeffs17) points7 (j₀ ∘ generators10) (j₀ ∘ f₀) := point_count_hypotheses_of_map (iL : L₀ →+* L) (by
    rw [show (iL : L₀ →+* L) ∘ algebraMap F L₀ ∘ coeffs17 = algebraMap k L ∘ algebraMap F k ∘ coeffs17 from funext fun i => (iL.commutes _).trans (IsScalarTower.algebraMap_apply F k L _),
      show (iL : L₀ →+* L) ∘ j₀ ∘ generators10 = j ∘ iK ∘ generators10 from funext fun i => hj _, show (iL : L₀ →+* L) ∘ j₀ ∘ f₀ = j ∘ iK ∘ f₀ from funext fun i => hj _]
    exact hy)
  have hTransBasis : IsTranscendenceBasis F (generators10 ∘ .inr) := transcendence_basis_of_alg_generators (algebraic_independent_of_map (K := k) iK tb.1) hAdjoinTop29 fun o =>
    is_algebraic_of_bounded_annihilator (y := Sum.elim (algebraMap F K₀ ∘ coeffs17) (generators10 ∘ .inr)) ((SmoothHypersurfaces2.Vojta.FieldEmbeddingTransfer.isAlgebraic_transfer (j₀ : K₀ →+* L₀) _).1 (by
      rw [Sum.comp_elim, show (j₀ : K₀ →+* L₀) ∘ algebraMap F K₀ ∘ coeffs17 = algebraMap F L₀ ∘ coeffs17 from funext fun i => j₀.commutes _]
      exact (hy₀.2.2.2.1 o).1)) _ (Sum.rec (fun i => IntermediateField.algebraMap_mem _ (coeffs17 i)) fun i => subset_adjoin F _ (mem_range_self i))
  have fr : UniformBounds2.GridBoundary k iK := ⟨top_le_iff.1 (top ▸ adjoin.mono _ _ _ (range_comp_subset_range _ _)), tb.cardinalMk_eq_trdeg.symm.trans hTransBasis.cardinalMk_eq_trdeg⟩
  have hAlgIndep : AlgebraicIndependent F fun i => f₀ (some i) / f₀ none := algebraic_independent_of_map (K := k) iK (by
    rw [show (iK ∘ fun i => f₀ (some i) / f₀ none) = fun i => (iK ∘ f₀) (some i) / (iK ∘ f₀) none from funext fun i => map_div₀ iK _ _]
    exact ind)
  exact ⟨f₀, hAdjoinTop29, hTransBasis, hAlgIndep, hy₀, fun o p => hBasis o (up F k K K₀ iK inferInstance fr _ _ m _ p)⟩
theorem down2 (up : UniformPoints2.DimensionUltraproduct) {η : Fin s ⊕ Fin r → K} (hSpec69 : hRankMul m (algebraMap F k ∘ coeffs17) (iL ∘ points7) j η f) : ∃ (W : IntermediateField F L₀) (generators10 : Fin s ⊕ Fin r → W) (f₀ : Option (Fin r) → W),
    hRankMul m coeffs17 points7 W.val generators10 f₀ ∧ (∀ o, iL (generators10 o) = j (η o)) ∧ (∀ a ∈ W, ∃ b, j b = iL a) ∧ ∀ P, P ∈ defectIdeal F generators10 ↔ map (algebraMap F k) P ∈ defectIdeal k η := by
  obtain ⟨_, _⟩ := tow F k K
  choose η₁ e using fun o => mem_of_bounded_rational_expression (hSpec69.2.2.2.1.2.2.2.1 o).2 iL.fieldRange (Sum.rec (mapped_kappa_mem _) fun i => ⟨points7 i, rfl⟩)
  obtain ⟨W, generators10, rfl, hAdjoinTop29⟩ : ∃ (W : IntermediateField F L₀) (generators10 : Fin s ⊕ Fin r → W), η₁ = W.val ∘ generators10 ∧ adjoin F (range generators10) = ⊤ := by
    refine ⟨adjoin F (range η₁), fun t => ⟨η₁ t, subset_adjoin F _ (mem_range_self t)⟩, rfl, ?_⟩
    apply IntermediateField.map_injective (adjoin F (range η₁)).val
    rw [adjoin_map, ← range_comp, ← AlgHom.fieldRange_eq_map, fieldRange_val]
    rfl
  obtain ⟨iK, hj⟩ := exists_lift_of_generators_mem_field_range (iL.comp W.val) (j.restrictScalars F) hAdjoinTop29 fun o => ⟨η o, (e o).symm⟩
  obtain rfl : η = iK ∘ generators10 := funext fun o => j.injective ((e o).symm.trans (hj (generators10 o)).symm)
  obtain ⟨f₀, d⟩ := exists_descent_along_embeddings (j := j) iL up iK W.val (fun a => (hj a).symm) hAdjoinTop29 hSpec69
  refine ⟨W, generators10, f₀, d, e, fun a l => ⟨iK ⟨a, l⟩, hj ⟨a, l⟩⟩, fun P => ?_⟩
  change aeval generators10 P = 0 ↔ aeval (iK ∘ generators10) (map (algebraMap F k) P) = 0
  rw [aeval_map_comp_embedding, _root_.map_eq_zero iK]

theorem general_of_complex_embeddable (up : UniformPoints2.DimensionUltraproduct) : UniformPoints2.collideWithoutEmbedding := by
  rintro ⟨c, hc, H⟩
  refine ⟨c, hc, fun σ k _ _ _ L _ _ m C N s r ξ W κ η f _ l hSpec69 => ?_⟩
  obtain ⟨F, _, _, cl, hClosure, hCount, hS⟩ := small (countable_range fun p : Fin (c σ + 1) × Fin C => κ p.1 p.2)
  obtain ⟨_, _⟩ := tow F k L
  choose coeffs17 hCoeffEq40 using fun i t => hS (mem_range_self (i, t))
  clear hS
  obtain rfl : κ = fun i => algebraMap F k ∘ coeffs17 i := funext fun i => funext fun t => (hCoeffEq40 i t).symm
  obtain ⟨L₀, _, _, iL, points7, rfl, -, hGen⟩ := gen F ξ
  choose W₀ generators10 f₀ d₀ e₁ e₂ e₃ using fun i => down2 iL up (hSpec69 i)
  have : CharZero L₀ := charZero_of_injective_algebraMap (algebraMap F L₀).injective
  obtain ⟨i, j, n, e, q⟩ := H σ F L₀ m C N s r points7 W₀ coeffs17 generators10 f₀ (copyIndex L₀) l d₀
  have le : ∀ {i j}, W₀ i = W₀ j → W i ≤ W j := fun {i j} e x h => by
    have u : adjoin k (range (η i)) ≤ (W j).comap (W i).val := adjoin_le_iff.2 (range_subset_iff.2 fun o => by
      obtain ⟨b, p⟩ := e₂ j _ (e.le (generators10 i o).2)
      exact (show (W i).val (η i o) ∈ W j from p.trans (e₁ i o) ▸ b.2))
    exact u (x := ⟨x, h⟩) ((hSpec69 i).1.ge mem_top)
  refine ⟨i, j, n, le_antisymm (le e) (le e.symm), q.imp (fun h o => (e₁ i o).symm.trans ((congrArg iL (h o)).trans (e₁ j o))) fun h p => h (Ideal.ext fun P => ?_)⟩
  rw [e₃, e₃, p]
end UniformPoints2.Proofs
