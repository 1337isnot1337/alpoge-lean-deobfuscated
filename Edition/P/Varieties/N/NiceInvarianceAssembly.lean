/- Reading edition
Combines substitution, saturation, generator, field extension, move, canonical transfer
and smooth invariance laws to show the nice property of ideals is invariant under the
relevant transformations.
-/

import P.Varieties.P.ProjectiveIdealSaturationAndSmoothness
import P.Varieties.H.HomogeneousDescentAlongFieldExtension

set_option autoImplicit false
namespace ProjectiveVarieties2
open MvPolynomial SmoothHypersurfaces2

theorem nice_invariance : SmoothHypersurfaces2.SubstitutionLaws → SaturationLaws → GeneratorLaws → FieldExtensionLaws → MoveLaws → CanonicalMoveTransfer → SmoothMoveInvariance → NiceInvariance := by
  intro sixteenSymplecticForm subAddSingle gb fb mv complexMatrix scaleChain N n d a b K J _ _ G ⟨weightedColumnBlocks, hHeightBound, lin, top⟩
  refine ⟨fun L _ φ => ?_, fun G' g e => ?_⟩
  · let _ := φ.toAlgebra
    obtain ⟨e1, -, -, hGenMap⟩ := (gb N K J G).2.2.2 L φ
    have e2 : hom_isSaturated (gen (quarterMin φ G)) = (hom_isSaturated (gen G)).map (map (algebraMap K L)) := (congrArg hom_isSaturated e1).trans (fb N K L (gen G)).2.1
    have hFieldBase := (fb N K L (hom_isSaturated (gen G))).2.2
    refine ⟨hGenMap n d a b weightedColumnBlocks, ?_, ?_, ?_⟩
    · rw [e1]
      exact ((subAddSingle N K (gen G)).2.2.2.2.2.2 L φ).2.2.2.1 hHeightBound
    · rw [e2]
      exact HomogeneousBaseChangeDescent.exists_linear_factor_after_base_change hFieldBase lin
    · rw [e2]
      exact HomogeneousBaseChangeDescent.mem_span_map_of_mem_map_homogeneous hFieldBase top
  · obtain ⟨-, -, -, hMul, hStep, -, -, hSecondBound, -⟩ := mv N K (gen G) g
    obtain ⟨-, hLower, -, -, -, -, -, -, hFinal⟩ := mv N K (hom_isSaturated (gen G)) g
    have e1 : gen G' = move g (gen G) := by
      rw [← hStep J G]
      exact (Submodule.span_span_of_tower K (Poly2 N K) _).symm.trans
        ((congrArg (fun S : Submodule K (Poly2 N K) => Submodule.span (Poly2 N K) (S : Set (Poly2 N K))) e).trans (Submodule.span_span_of_tower K (Poly2 N K) _))
    have h : ∀ j, (G' j).IsHomogeneous d := fun j => by
      have l : Submodule.span K (Set.range fun j => subst g.val (G j)) ≤ homogeneousSubmodule (Fin N) K d :=
        Submodule.span_le.2 (Set.range_subset_iff.2 fun j => (sixteenSymplecticForm N K (G j)).2.2.1 g.val d (weightedColumnBlocks.1 j))
      exact l (e.le (Submodule.subset_span ⟨j, rfl⟩))
    obtain ⟨e₀, γ, c⟩ := weightedColumnBlocks.2.2
    obtain ⟨e', γ', c', -⟩ := (complexMatrix N n a b K (gen G) g).1 e₀ γ c
    refine ⟨⟨h, (scaleChain N _ K J J G G' g e1).2 weightedColumnBlocks.2.1, e', γ', ?_⟩, ?_, ?_, ?_⟩
    · rw [e1]
      exact c'
    · rw [e1]
      exact hSecondBound hHeightBound
    · rw [e1, hMul]
      exact hFinal (subAddSingle N K (gen G)).2.1 lin
    · rw [e1, hMul, e]
      intro f m q
      have e2 : subst g.val (subst (g⁻¹).val f) = f := by rw [(sixteenSymplecticForm N K f).2.1, Units.inv_mul, (sixteenSymplecticForm N K f).1]
      have r := top _ ((hLower _).1 (e2.symm ▸ m)) ((sixteenSymplecticForm N K f).2.2.1 (g⁻¹).val d q)
      have s := Submodule.mem_map_of_mem (f := (aeval (fun i => ∑ j, C (g.val i j) * X j) : Poly2 N K →ₐ[K] Poly2 N K).toLinearMap) r
      rw [Submodule.map_span, ← Set.range_comp] at s
      rw [← e2]
      exact s

end ProjectiveVarieties2
