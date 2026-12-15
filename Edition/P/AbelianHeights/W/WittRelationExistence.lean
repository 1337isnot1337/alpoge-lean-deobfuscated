/- Reading edition
Shows relation presentations exist, that coefficients vanishing against all p-derivations
at an invertible Jacobian frame must be zero, and combines these to produce atlas relation
families from the transfer hypothesis.
-/

module
public import P.AbelianHeights.W.WittMorphismTransferProof

@[expose] public section

noncomputable section
namespace ArithmeticCore.AbelianHeights2.VectorFiltrationSystem
open SlotRelation Matrix

namespace transferImpliesExistence

variable {k E : Type} [Field k] {𝒮 : ProductCompatibility k}

theorem exists_wittRelationPresentation (p : ℕ) [Fact p.Prime] [CharP k p] {T : Type} [CommRing T] [Nontrivial T]
    [Algebra k T] (M : ImportedModel 𝒮 T) (η : E → Fin 𝒮.dim → M.Red2) : ∃ P₀ P, isWittRelationPresentation M p η P₀ P := by
  obtain ⟨_, δ, basePoint9, ϖ, hδ, hϖ, -⟩ := imported_model_assembly smooth_pderivation_lift jacobian_delta_correction pDerivationFrame_exists p k 𝒮 T M
  exact ⟨fun l f e => frameCombination M p l (η e) (basePoint9 f), fun l f e i => frameCombination M p l (η e) (ϖ f i), δ, basePoint9, ϖ, hδ, hϖ,
    fun _ _ _ => ⟨rfl, fun _ => rfl⟩⟩

theorem coeffs_eq_zero_of_vanishing_on_derivations (p : ℕ) [Fact p.Prime] [CharP k p] {T : Type} [CommRing T] [Nontrivial T]
    [Algebra k T] (M : ImportedModel 𝒮 T) (f : 𝒮.Frame) (hIndexJ : IsUnit (M.coord (𝒮.red (𝒮.jacobian f)))) (c₀ : T)
    (c : 𝒮.Coord → T) (h : ∀ δ ϖ, IsPDerivation p M.dualNumberDatum.base 1 δ → M.dualNumberDatum.FrobeniusFrameCondition p 1 δ ϖ →
      c₀ + ∑ i, c i * δ (algebraMap _ _ (𝒮.frame f i)) = 0) : c₀ = 0 ∧ ∀ i, c i = 0 := by
  have : CharP T p := charP_of_injective_algebraMap' k p
  have : CharP M.Total p := charP_of_injective_algebraMap M.dualNumberDatum.injective p
  obtain ⟨_, δ, -, -, hδ, -, -⟩ := imported_model_assembly smooth_pderivation_lift jacobian_delta_correction pDerivationFrame_exists p k 𝒮 T M
  obtain ⟨hb, hbAux, hbf, hpf, -⟩ := jacobian_delta_correction p M.Red2 T 𝒮.Coord
    (fun i => algebraMap 𝒮.Base M.Red2 (𝒮.frame f i)) _ (M.polynomialJacobianCoords f) M.dualNumberDatum.base δ hδ
  obtain ⟨J, hJ'⟩ := hIndexJ
  set ι : T := (↑J⁻¹ : T) ^ p
  have hι : ι * M.dualNumberDatum.base (algebraMap 𝒮.Base M.Red2 (𝒮.jacobian f)) ^ p = 1 := by
    rw [M.hBaseCoord, ← hJ', ← mul_pow, Units.inv_mul, one_pow]
  have hConstMul := hb.const_mul2 ι
  rw [hι] at hConstMul
  obtain ⟨basePoint9, hIrred7⟩ := pDerivationFrame_exists p _ _ _ _ _ _ _ _ M.dualNumberDatum 1 _ hConstMul
  have h₀ := h _ basePoint9 hConstMul hIrred7
  simp only [hbf, mul_zero, Finset.sum_const_zero, add_zero] at h₀
  refine ⟨h₀, fun j => ?_⟩
  have hAdd := (hb.add (hbAux j)).const_mul2 ι
  rw [add_zero, hι] at hAdd
  obtain ⟨ϖ, hϖ⟩ := pDerivationFrame_exists p _ _ _ _ _ _ _ _ M.dualNumberDatum 1 _ hAdd
  have hj := h _ ϖ hAdd hϖ
  simpa [hbf, hpf, h₀, mul_ite, hι] using hj

end transferImpliesExistence

open transferImpliesExistence in
public theorem transferImpliesExistence_holds : transferImpliesExistence := by
  intro param p _ k E Θ _ _ _ _ _ _ 𝒮 𝒜 Λ η _
  show ∃ P₀ P, isAtlasPolynomialFamily η p P₀ P
  have : CharP 𝒜.Gen p := charP_of_injective_algebraMap' k p
  obtain ⟨genMap, hgGen, hg⟩ := exists_wittRelationPresentation p 𝒜.gen η.gen.η
  have hloc : ∀ a, ∃ localCoord2 localPolys, isWittRelationPresentation (𝒜.loc a) p (η.loc a).η localCoord2 localPolys := fun a =>
    have : Nontrivial (𝒜.Loc a) := (𝒜.res a).onBase2.domain_nontrivial
    exists_wittRelationPresentation p (𝒜.loc a) (η.loc a).η
  choose localCoord2 localPolys ha using hloc
  have hcmp : ∀ a l f e, (𝒜.res a).onBase2 (localCoord2 a l f e) = genMap l f e ∧
      ∀ i, (𝒜.res a).onBase2 (localPolys a l f e i) = hgGen l f e i := by
    intro a l f e
    have hbase : 𝒜.gen.dualNumberDatum.base.comp (𝒜.res a).onBase = (𝒜.res a).onBase2.comp (𝒜.loc a).dualNumberDatum.base :=
      RingHom.ext (𝒜.res a).toLiftedMorphism.base_onBase
    have hc := coeffs_eq_zero_of_vanishing_on_derivations p 𝒜.gen f (𝒜.hJacobianUnit f)
      ((𝒜.res a).onBase2 (localCoord2 a l f e) - genMap l f e) (fun i => (𝒜.res a).onBase2 (localPolys a l f e i) - hgGen l f e i)
      fun δ hDelta hδ hDeltaLast => by
        have h₁ := param p k E (𝒜.Loc a) 𝒜.Gen 𝒮 (𝒜.loc a) 𝒜.gen (𝒜.res a).toMorphism2 (η.loc a).η η.gen.η 1 1 1
          (localCoord2 a) (localPolys a) (fun b => δ ((𝒜.res a).onBase b)) hDelta (ha a) (𝒜.res a).compatible
          (fun e => by simpa only [one_mul] using η.res a e) (hbase ▸ hδ.comp (𝒜.res a).onBase)
          (hDeltaLast.comap2 (𝒜.res a).toLiftedMorphism) l f e
        have h₂ := param p k E 𝒜.Gen 𝒜.Gen 𝒮 𝒜.gen 𝒜.gen (DifferentialReductionData.Morphism2.refl2 _) η.gen.η η.gen.η 1 1 1 genMap hgGen δ hDelta hg
          ⟨fun j => by simp [DifferentialReductionData.Morphism2.refl2], fun l ω => by rw [DifferentialReductionData.Morphism2.push_refl]; simp [DifferentialReductionData.Morphism2.refl2]⟩
          (fun e => by simp [DifferentialReductionData.Morphism2.refl2]) hδ hDeltaLast.refl2 l f e
        simp only [(𝒜.res a).onBase_algebraMap, (𝒜.res a).coord_act, one_pow, one_mul] at h₁
        simp only [DifferentialReductionData.Morphism2.refl2, RingHom.id_apply, one_pow, one_mul] at h₂
        simp only [sub_mul, Finset.sum_sub_distrib]
        linear_combination h₁ - h₂
    exact ⟨sub_eq_zero.1 hc.1, fun i => sub_eq_zero.1 (hc.2 i)⟩
  choose Q₀ hQ3 using fun l f e => 𝒜.exists_lp_coordinate_of_cells (genMap l f e) fun a => ⟨_, (hcmp a l f e).1⟩
  choose Q hQ using fun l f e i => 𝒜.exists_lp_coordinate_of_cells (hgGen l f e i) fun a => ⟨_, (hcmp a l f e).2 i⟩
  refine ⟨Q₀, Q, ?_, fun a => ?_⟩
  · simp only [hQ3, hQ]
    exact hg
  · have h₀ : ∀ l f e, (𝒜.loc a).coord (Q₀ l f e) = localCoord2 a l f e := fun l f e =>
      (𝒜.res a).injective4 (by rw [(𝒜.res a).coord_act, hQ3, (hcmp a l f e).1])
    have h₁ : ∀ l f e i, (𝒜.loc a).coord (Q l f e i) = localPolys a l f e i := fun l f e i =>
      (𝒜.res a).injective4 (by rw [(𝒜.res a).coord_act, hQ, (hcmp a l f e).2 i])
    simp only [h₀, h₁]
    exact ha a

end ArithmeticCore.AbelianHeights2.VectorFiltrationSystem
