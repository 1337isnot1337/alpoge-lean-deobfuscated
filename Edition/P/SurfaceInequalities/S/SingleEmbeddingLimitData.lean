/- Reading edition
Shows a ring embedding compatible with constants sends a generating set into the
adjunction of its image, giving trivial-ultrafilter limit data and the tensor extension
step for curve valuations.
-/

import P.SurfaceInequalities.U.UltraproductTransferInterface

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.HasBoundedFibers

open ValuedFunctionFields IntermediateField

namespace EmbeddingExtension2

theorem exists_finset_adjoin_eq_top (k₀ F₀ : Type) [Field k₀] [Field F₀] [Algebra k₀ F₀]
    [IsCurveFunctionField k₀ F₀] : ∃ z : Finset F₀, adjoin k₀ (z : Set F₀) = ⊤ := by
  classical
  obtain ⟨x, -, hfin⟩ := IsCurveFunctionField.exists_transcendental5 (k := k₀) (F := F₀)
  have : IsNoetherian (adjoin k₀ {x}) F₀ := IsNoetherian.iff_fg.mpr hfin
  obtain ⟨t, ht⟩ := (⊤ : IntermediateField (adjoin k₀ {x}) F₀).fg_of_noetherian
  refine ⟨insert x t, ?_⟩
  rw [Finset.coe_insert, Set.insert_eq, ← adjoin_adjoin_left, ht, restrictScalars_top]

theorem map_mem_adjoin_image_of_adjoin_eq_top {k₀ F₀ k F : Type} [Field k₀] [Field F₀] [Algebra k₀ F₀] [Field k] [Field F]
    [Algebra k F] (φ : k₀ →+* k) (Φ : F₀ →+* F)
    (hc : ∀ c, Φ (algebraMap k₀ F₀ c) = algebraMap k F (φ c)) {z : Set F₀}
    (hz : adjoin k₀ z = ⊤) (y : F₀) : Φ y ∈ adjoin k (Φ '' z) := by
  have hy : y ∈ adjoin k₀ z := hz ▸ mem_top
  induction hy using adjoin_induction with
  | mem x hx => exact subset_adjoin _ _ (Set.mem_image_of_mem _ hx)
  | algebraMap x => rw [hc]; exact IntermediateField.algebraMap_mem _ _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | inv x _ hx => rw [map_inv₀]; exact inv_mem hx
  | mul x y _ _ hx hy => rw [map_mul]; exact mul_mem hx hy

theorem tagged_limit_of_ring_hom {k₀ F₀ k F : Type} [Field k₀] [Field F₀] [Algebra k₀ F₀] [Field k] [Field F]
    [Algebra k F] (φ : k₀ →+* k) (Φ : F₀ →+* F)
    (hc : ∀ c, Φ (algebraMap k₀ F₀ c) = algebraMap k F (φ c)) (z : Finset F₀)
    (hz : adjoin k (Φ '' (z : Set F₀)) = ⊤) :
    EventuallyGeneratingHom (pure () : Ultrafilter Unit) (F := fun _ => F) (fun _ => φ) fun _ => Φ where
  const := EventuallyRingHom2.of_ringHom _ fun _ => φ
  hom := EventuallyRingHom2.of_ringHom _ fun _ => Φ
  comm c := .of_forall fun _ => hc c
  gen := ⟨z, .of_forall fun _ => hz⟩

end EmbeddingExtension2

theorem tensor_extension_step : BaseChangeReduction := by
  intro hL k₀ F₀ _ _ _ _
  obtain ⟨z, hz⟩ := EmbeddingExtension2.exists_finset_adjoin_eq_top k₀ F₀
  refine ⟨fun k _ _ i => ?_, fun i j hj => ?_⟩
  · let _ : Algebra k₀ k := i.toAlgebra
    obtain ⟨F, _, _, _, _, _, _, hF, htop, -⟩ := hL.auxD k₀ F₀ k
    have hc : ∀ c, algebraMap F₀ F (algebraMap k₀ F₀ c) = algebraMap k F (i c) := fun c => by
      rw [← IsScalarTower.algebraMap_apply, IsScalarTower.algebraMap_apply k₀ k F]
      rfl
    refine ⟨F, _, _, hF, algebraMap F₀ F, EmbeddingExtension2.tagged_limit_of_ring_hom i _ hc z ?_⟩
    rw [eq_top_iff, ← htop, adjoin_le_iff]
    rintro _ ⟨y, rfl⟩
    exact EmbeddingExtension2.map_mem_adjoin_image_of_adjoin_eq_top i _ hc hz y
  · refine EmbeddingExtension2.tagged_limit_of_ring_hom i j.toRingHom hj z ?_
    rw [eq_top_iff]
    intro y _
    obtain ⟨x, rfl⟩ := j.surjective y
    exact EmbeddingExtension2.map_mem_adjoin_image_of_adjoin_eq_top i j.toRingHom hj hz x

end ArithmeticCore.BogomolovMiyaokaYauTheory.HasBoundedFibers
