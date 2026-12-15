/- Reading edition
Proves that frames transport along ring extensions under uniform bound inputs, turning the
given homomorphism into an algebra structure and transferring each of the three frame
conditions.
-/

import P.Varieties.D.DirectionsIncludedBundle
import P.Varieties.S.ScalarExtensionIndependence

set_option autoImplicit false
namespace ProjectiveVarieties2
open MvPolynomial ScalarExtensionIndependence
theorem frame_transport_under_extension : DirectionsIncluded → UniformBoundInputs → FrameTransportUnderExtension := by
  intro _ u N n d E R J _ _ _ _ _ G l S x D hd p Ω R' _ _ _ φ j hj ⟨h1, h2, h3⟩
  let _ := φ.toAlgebra
  let _ := ((algebraMap Ω R').comp φ).toAlgebra
  have : IsScalarTower E Ω R' := .of_algebraMap_eq fun _ => rfl
  have : CharZero Ω := charZero_of_injective_ringHom φ.injective
  let j' : R →ₐ[E] R' := ⟨j, h1⟩
  have ld := (u.toTensor2.1 E Ω R' R j' p.frame.fg hj ⟨h2, h3⟩).2.1
  have t := top j' p.top h2
  have x1 : (j ∘ x) l = 1 := (congrArg j p.one).trans (map_one j)
  obtain ⟨D', hD, -⟩ := (u.left_supplement_of_base Ω R' (t ▸ IntermediateField.fg_adjoin_of_finite (Set.finite_range _) :) (Fin n) _ (isTranscendenceBasis_comp_of_trdeg_eq j' ld p.frame.tb h3)).1
  refine ⟨D', ⟨Function.ne_iff.2 ⟨l, x1.trans_ne one_ne_zero⟩, fun f k hf => ⟨fun s => ?_, fun z => mem_ideal_of_aeval_eq_zero j' ld x f z (hom_isSaturated (gen (quarterMin φ G))) fun g sub q l' => ?_⟩⟩, x1, t, hD⟩
  · obtain ⟨e, he⟩ := s l
    have z : aeval (j ∘ x) (X l ^ e * f) = 0 := (Ideal.span_le (I := RingHom.ker (aeval (j ∘ x) : Poly2 N Ω →ₐ[Ω] R'))).2 (Set.range_subset_iff.2 fun i =>
      (ev j' x (G i)).trans ((congrArg j' ((p.exists_generic_point4.2 _ d (hd i)).1 fun _ => ⟨0, Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, rfl⟩)⟩)).trans (map_zero _))) he
    rwa [map_mul, map_pow, aeval_X, x1, one_pow, one_mul] at z
  · obtain ⟨e, he⟩ := (p.exists_generic_point4.2 g k fun α m => hf (mem_support_iff.1 (sub (mem_support_iff.2 m)))).2 q l'
    have m : map φ (X l' ^ e * g) ∈ gen (quarterMin φ G) := (Ideal.span_le (I := (gen (quarterMin φ G)).comap (map φ))).2
      (Set.range_subset_iff.2 fun i => Ideal.subset_span ⟨i, rfl⟩) he
    rw [map_mul, map_pow, map_X] at m
    exact ⟨e, m⟩
end ProjectiveVarieties2
