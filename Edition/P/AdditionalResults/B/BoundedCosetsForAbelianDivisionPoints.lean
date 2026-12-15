/- Reading edition
Uses homogeneous equations for closed subsets and finite relation families to transfer
boundary-free coset bounds to representatives of abelian division points.
-/

import P.AdditionalResults.C.CosetRepresentativeTransferCriteria
import P.AdditionalResults.A.AbelianHeightBoundsOffInfiniteCosets
import P.AdditionalResults.G.GenericPointsAndReducedDivisorBounds
import P.AdditionalResults.C.CommonArithmeticSizeBound
import P.AdditionalResults.N.NumberFieldTowerHeightTransfer

namespace AbelianSetting2

open CategoryTheory AlgebraicGeometry MonObj NumberField Module MvPolynomial ArithmeticResults.LogCotangent2

open AbelianHeightBoundTransfer HomogeneousGenericPoints DivisionCosetBoundTransfer in
theorem division_coset_bound_of_boundary_free : DivisionCosetBoundTransfer := by
  classical
  intro hProjModel cut presentation closed_locus_and_inclusion_properties finite_bounded_points α h K _ A r c X hX
  obtain ⟨n', σ, hSigmaHalf, hσ⟩ := cut K A r c X hX
  obtain ⟨n, ρ, ω, G, f, hρ, span, closed, hΛ, hf⟩ := exists_group_law_of_expansion hProjModel presentation c
  obtain ⟨g, θ, hData4, hGrowthAux3, hSizeBound28⟩ := exists_projective_height_bound ω G σ
  have hirr := irreducible_zero_locus_empty closed_locus_and_inclusion_properties hρ hΛ hf
  obtain ⟨ValuedField, _, _, o, ξ, hXiBase, hXiSpan, hadj, hξ⟩ := exists_limit_of_approx (E := Algebraic2) hρ hirr
  have hgen := generic_torus_is_generic_point (ω := ω) hρ hΛ hXiBase hXiSpan hadj fun q m hq =>
    generic_aeval_zero_iff_vanishes hρ hirr hXiBase hξ hq
  refine ⟨g, fun d => (finite_bounded_points K r (Fin n) ρ ω G (α (g + d)) Algebraic2).toFinset.image (renameWittVariables f),
    fun F _ hLeAux3 P m z hP hm hz => ?_⟩
  let : Algebra K F := (IntermediateField.inclusion hLeAux3).toRingHom.toAlgebra
  have : IsScalarTower K F Algebraic2 := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsAlgClosure F Algebraic2 := ⟨inferInstance, Algebra.IsAlgebraic.tower_top (K := ℚ) F⟩
  have hmP : (m • f (.ofMul P)).Has2 fun l => algebraMap F Algebraic2 (z l) := by
    rw [← map_nsmul, ← ofMul_pow]
    exact (hf _ _).2 hz
  obtain ⟨H, Q, F', _, y, hH, hQ, hPQ, hGrowth6, hdeg, hHeight⟩ := h g K θ r (Fin n) (Fin n') ρ hρ ω G span closed hΛ
    hData4 hGrowthAux3 ValuedField o ξ hgen σ hSigmaHalf hSizeBound28 F Algebraic2 (f (.ofMul P)) m z ((on_iff_fixed_by_preserving_maps hf hσ P).2 hP) hm hmP
  obtain ⟨F'', _, y'', hyLift3, hTransformed, hrank, hHeightBound4⟩ := exists_ground_extension_same_height F' y
  have hQAux5 : f (.ofMul (f.symm Q).toMul) = Q := f.apply_symm_apply Q
  refine ⟨renameWittVariables f H, Finset.mem_image.2 ⟨H, by simpa using hH, rfl⟩, (f.symm Q).toMul, F'', ‹_›, y'',
    hyLift3, (hf _ _).1 ?_, ?_, fun b hb => ?_, ?_, ?_⟩
  · rw [hQAux5]
    simpa only [hTransformed] using hQ
  · rw [mem_pulled_back_subgroup_iff, ofMul_mul, map_add, ofMul_inv, map_neg, hQAux5, neg_add_eq_sub]
    exact hPQ
  · rw [← on_iff_fixed_by_preserving_maps hf hσ, ofMul_mul, map_add, hQAux5]
    exact hGrowth6 _ ((mem_pulled_back_subgroup_iff f H b).1 hb)
  · rw [hrank, mul_comm]
    exact Nat.mul_le_mul_right _ hdeg
  · rw [hHeightBound4]
    exact hHeight

end AbelianSetting2
