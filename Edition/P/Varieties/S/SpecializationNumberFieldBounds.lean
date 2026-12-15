/- Reading edition
Combines base change of generic points, the hypersurface relation witness and relation
spreading to bound specializations of projective varieties to number fields.
-/

import P.Varieties.R.ReductionAndImportedFoundations
import P.Varieties.U.UniversalHomogeneousFamilySpecialization
import P.Hypersurfaces.S.SpecializationOfTransformedForms
set_option autoImplicit false

namespace ProjectiveVarieties2.B
open MvPolynomial Module

theorem specialization_number_field_bounds : ImportedFoundations → GenericPointBaseChange → ExistsHypersurfaceModel → RelationSpreadsToSpecialization → SpecializationNumberFieldBounds := by
  intro o hGlConj hy hSymplectic N n d K J ι _ _ _ _ y G top hom p τ u₀ w R' _ _ x hw hChain tr hLogDet
  obtain ⟨t, χ, t1, t2, hTSpec2⟩ := hy n p _ R' _ tr hLogDet
  obtain ⟨T, hTMem, hT⟩ := hSymplectic N n d _ R' J _ x t _ (fun j => ((hom j).map _).map _) hChain t1 hTSpec2
  obtain ⟨β, hβ⟩ := ne_zero_iff.1 t2
  have := hTMem.to_subtype
  obtain ⟨v, hvInv⟩ := (IsUnit.mk0 _ hβ).exists_right_inv
  obtain ⟨u, r₀, u0, h⟩ := o.patchState K (AlgebraicClosure K) ι (Fin p ⊕ Option T) y
    (Sum.elim (fun a => algebraMap K _ (τ a)) fun a => a.elim v Subtype.val) top
  refine ⟨u, u0, fun r => ?_⟩
  choose c hc using fun α => o.specialized_root_bound p (r * r₀) (.X - .C (χ.coeff α))
  refine ⟨r * r₀ + χ.totalDegree + 1 + ∑ α ∈ χ.support, c α, fun F _ _ y' H hr H1 hy' n0 sz ⟨_, R, _, _, x₁, g1, _, g2, _⟩ => ?_⟩
  rw [map_mul] at n0
  obtain ⟨L, _, _, _, A, ψ, fr, hPSpec, hP⟩ := h F y' hy' (left_ne_zero_of_mul n0)
  have fL : finrank ℚ L ≤ r * r₀ := by
    rw [← finrank_mul_finrank ℚ F L, hr]
    exact Nat.mul_le_mul_left _ fr
  obtain ⟨μ, ν, e1, e2, hTensorBound, hMapEq⟩ := UniversalCoefficientFamily.exists_compatible_specialization_homs (algebraMap K (AlgebraicClosure K)) (algebraMap F L) ψ hw (right_ne_zero_of_mul n0)
    (fun a => hPSpec (.inl a)) hP
  obtain ⟨⟨R₂, _, _, j, hR2Spec⟩, up⟩ := (hGlConj N d F R J _ x₁ (fun j => (hom j).map _) g1).2.2.2 L (algebraMap F L)
  have hUp := (up R₂ j g2 hR2Spec).1
  have hQuarterEq : quarterMin ψ (quarterMin μ G) = quarterMin (algebraMap F L) (eval2 G y') := _root_.funext fun i =>
    (map_map μ ψ _).trans ((congrArg (map · (G i)) e2).trans (map_map _ _ _).symm)
  have hMapComp : map A.subtype (map ν χ) = _ := (map_map ν A.subtype χ).trans (congrArg (map · χ) hTensorBound)
  obtain ⟨t', hScaledBound, hTSpec⟩ := hT A (quarterMin μ G) (map ν χ) L R₂ ψ _ (fun z m => hPSpec (.inr (some ⟨z, m⟩))) (_root_.funext fun i =>
    (map_map μ A.subtype _).trans ((congrArg (map · (G i)) e1).trans (map_map _ _ _).symm)) hMapComp (hQuarterEq.symm ▸ hUp)
  refine ⟨L, R₂, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, _, t', _, fL.trans (by omega), hUp, hScaledBound,
    ne_zero_iff.2 ⟨β, ?_⟩, hTSpec, le_trans (Finset.sup_mono ((support_map_subset _ _).trans (support_map_subset _ _)))
      (show χ.totalDegree ≤ _ by omega), fun α => ?_⟩
  · rw [← hMapComp, coeff_map] at hvInv
    rw [coeff_map]
    exact left_ne_zero_of_mul_eq_one ((map_mul ψ _ ⟨v, hPSpec (.inr none)⟩).symm.trans ((congrArg ψ (Subtype.ext hvInv)).trans (map_one ψ)))
  rw [map_map, hMapEq, coeff_map]
  by_cases a : α ∈ χ.support
  · exact SmoothHypersurfaces2.SpecializationAndDescent.up (hc α L (fun i => algebraMap F L (aeval y' (w i) / aeval y' u₀)) _ H fL H1
      (fun i => ((o.sizeHeightComparison F _).2.2 L H).1.2 (sz i)) (by rw [Polynomial.leadingCoeff_X_sub_C, map_one]; exact one_ne_zero)
      (by rw [Polynomial.eval₂_sub, Polynomial.eval₂_X, Polynomial.eval₂_C, sub_self]))
      (SmoothHypersurfaces2.SpecializationAndDescent.mono H1 ((Finset.single_le_sum (f := c) (fun _ _ => Nat.zero_le _) a).trans (Nat.le_add_left _ _)))
  · rw [notMem_support_iff.1 a, map_zero]
    exact SmoothHypersurfaces2.SpecializationAndDescent.up SmoothHypersurfaces2.SpecializationAndDescent.size_one_zero (SmoothHypersurfaces2.SpecializationAndDescent.one2 H1 (by omega))

end ProjectiveVarieties2.B
