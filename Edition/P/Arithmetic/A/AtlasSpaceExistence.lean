/- Reading edition
Shows rationals lie in every local ring of a model, that a centre condition pulls back
along morphisms compatible on stalks, and proves existence of an atlas space from the
chart ring bundle.
-/

import P.Arithmetic.G.GluedChartRingsAndProjectiveCoords
import P.Arithmetic.V.VarietyModelsAndCharts

namespace ArithmeticCore.Pipeline
open CategoryTheory AlgebraicGeometry SmoothCurveData VarietyModels

namespace AtlasSpace

theorem rat_mem {F : Type} [Field F] [CharZero F] (M : ProperIntegralModel F) (y : M.X) (q : ℚ) : (q : F) ∈ M.CoordPolynomial y := by
  obtain ⟨h1, h2, -⟩ := regular_functions_and_affine_centres ℚ M.X M.b ⊤ trivial
  exact ⟨_, (h2 _).1 (h1 q) y trivial, eq_ratCast (M.ι.comp (constants2 M.b)) q⟩

theorem center_comap_of_stalk_compatible {F F' : Type} [Field F] [Field F'] (i : F →+* F') {M : ProperIntegralModel F} {M' : ProperIntegralModel F'}
    (π : M'.X ⟶ M.X) {y : M'.X}
    (h : ∀ a, VarietyModels.compare_of_coordinate_dependence M' y (π.stalkMap y a) = i (VarietyModels.compare_of_coordinate_dependence M (π y) a)) {W : ValuationSubring F'}
    (hW : HasCenter M' W y) : HasCenter M (W.comap i) (π y) := by
  refine ⟨fun x hx => ?_, fun x hx h1 => ?_⟩ <;> obtain ⟨a, rfl⟩ := (mem_local_ring_iff_exists_stalk_element M).1 hx
  · exact hW.1 ((mem_local_ring_iff_exists_stalk_element M').2 ⟨_, h a⟩)
  · have h2 := valuation_map_eq_one_of_comap W i h1
    obtain ⟨a', ha'⟩ := (mem_local_ring_iff_exists_stalk_element M').1 (hW.2 _ ((mem_local_ring_iff_exists_stalk_element M').2 ⟨_, h a⟩) h2)
    have h0 : i (VarietyModels.compare_of_coordinate_dependence M (π y) a) ≠ 0 := fun e => by simp [e] at h2
    have hu : IsUnit (π.stalkMap y a) := .of_mul_eq_one a' (stalkToField_injective M' y (by
      rw [map_mul, ha', h, mul_inv_cancel₀ h0, map_one]))
    obtain ⟨u, hu⟩ := (isUnit_of_map_unit (π.stalkMap y).hom a hu).exists_right_inv
    refine (mem_local_ring_iff_exists_stalk_element M).2 ⟨u, eq_inv_of_mul_eq_one_right ?_⟩
    rw [← map_mul, hu, map_one]

end AtlasSpace
open AtlasSpace

theorem atlas_space_of_chart_ring (h : HypChartRing) : AtlasSpaceExistence := by
  intro K L _ _ _ _ _ _ m Q d k A
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap K L).injective
  obtain ⟨j₀, hjMem, -⟩ := A.cover ⊤ fun _ => trivial
  obtain ⟨T, V, hV, -⟩ := (h.projective K).1 _ A.ρ (Function.ne_iff.2 ⟨j₀, (A.ne j₀ hjMem).1⟩)
  obtain ⟨X, U, hU, -⟩ := (h.projective L).1 _ (scaledAtlasGenerator A) (Function.ne_iff.2 ⟨_, coord_ne_zero5 A hjMem false⟩)
  replace hV := fun j hj => hV j (A.ne j hj).1
  replace hU : ∀ j ∈ A.J, ∀ b, X.IsAffineChart (U (j, ⟨j, .inr b⟩)) ((A.Δ j).ring (wittForm A.ρ j) b) := fun j hj b =>
    ratio_subring_coord_eq_ring A hj b ▸ hU _ (coord_ne_zero5 A hj b)
  choose W hW using exists_valuation_with_center X
  have hExistsChart (y : X.X) : ∃ j ∈ A.J, ∃ b, (A.Δ j).ring (wittForm A.ρ j) b ≤ (W y).toSubring := by
    obtain ⟨j, hj, le⟩ := A.cover ((W y).comap (algebraMap K L)) fun q => by
      rw [ValuationSubring.mem_comap, map_ratCast]
      exact (hW y).1 (rat_mem X y q)
    exact ⟨j, hj, ring_le_of_generators (A.good j hj) _ le⟩
  obtain ⟨π, hπ, compat⟩ := ((h.projective K).2 T).2 L (algebraMap K L) X fun y => by
    obtain ⟨j, hj, b, le⟩ := hExistsChart y
    refine ⟨_, _, hV j hj, ?_⟩
    rintro _ ⟨a, ha, rfl⟩
    exact ((hU j hj b).2.2.2 y).1 ((hW y).mem_hom_iff_intertwines (hU j hj b) le) (algebraMap_mem_gen ha)
  have dom (y : X.X) := center_comap_of_stalk_compatible (algebraMap K L) π (compat y) (hW y)
  refine ⟨⟨X, T, π, V, fun j b => U (j, ⟨j, .inr b⟩), fun j hj => ⟨hV j hj, hU j hj, ?_⟩, fun t => ?_, compat,
    fun y => ?_⟩⟩
  · have back (b) : U (j, ⟨j, .inr b⟩) ≤ π ⁻¹ᵁ V j := fun y hy =>
      (dom y).mem_hom_iff_intertwines (hV j hj) fun a ha => (hW y).1 (((hU j hj b).2.2.2 y).1 hy (algebraMap_mem_gen ha))
    refine le_antisymm (fun y hy => ?_) (sup_le (back _) (back _))
    obtain ⟨b, le⟩ := ring_le_of_generators (A.good j hj) (W y) fun a ha => (dom y).1 (((hV j hj).2.2.2 _).1 hy ha)
    have := (hW y).mem_hom_iff_intertwines (hU j hj b) le
    cases b
    · exact .inl this
    · exact .inr this
  · obtain ⟨W', hW'⟩ := exists_valuation_with_center T t
    obtain ⟨j, hj, le⟩ := A.cover W' fun q => hW'.1 (rat_mem T t q)
    exact ⟨j, hj, hW'.mem_hom_iff_intertwines (hV j hj) le⟩
  · obtain ⟨j, hj, b, le⟩ := hExistsChart y
    obtain ⟨c, hc, le'⟩ := exists_imported_chart_ring_le (A.good j hj) _ le
    obtain ⟨O, hO, hOpenAux⟩ := ((h.projective L).2 X).1 _ _ (hU j hj b) _ (val_denominator_mem_ring (A.good j hj) hc)
      ((A.good j hj).chart2 b c hc).2.1.ne
    rw [closure_insert_inv_h_eq_chart_ring (A.good j hj) hc] at hOpenAux
    exact ⟨j, hj, b, c, hc, O, (hW y).mem_hom_iff_intertwines hOpenAux le', hO, hOpenAux⟩

end ArithmeticCore.Pipeline
