/- Reading edition
Proves that for generic points with algebraically independent parameters, bounded
projection data exists for all sufficiently large bounds.
-/

import P.Varieties.E.EffectiveBoundsRoadmap
import P.Varieties.R.ReindexingAndGenericPointBounds
import P.Varieties.D.DenominatorsAndHomogeneousRatios
set_option autoImplicit false

namespace ProjectiveVarieties2.C
open MvPolynomial SmoothHypersurfaces2 SmoothHypersurfaces2.Vojta ProjectiveVarieties2.E ProjectiveVarieties2.B CliffordSums
open Filter hiding map

theorem eventually_bounded_projection : CoreFoundations → EventuallyBoundedProjection := by
  intro o N n d p ι K R J _ _ _ _ _ _ φ y τ G x top hG ge hTopSpec hGenSpec
  obtain ⟨t, χ, t1, t2, hTSpec⟩ := o.fieldData5 n p _ R _ hTopSpec hGenSpec
  letI := φ.toAlgebra
  have ev : ∀ {V : Type} (z : V → ℂ) (f : MvPolynomial V (AlgebraicClosure K)), eval z (map φ f) = aeval z f := fun z f => eval_map φ z f
  obtain ⟨e, a, f, a1, a2, a3⟩ := exists_specialization_point_nonvanishing (S := ℂ) ge.1.1 ge.2 t1 (Z := CoordinateFamily (quarterMin φ G)) (fun f m h z w q => by
      obtain ⟨l, n0⟩ := Function.ne_iff.1 q.1
      obtain ⟨s, u⟩ := (ge.1.2 f m h).2 z l
      have := (Ideal.span_le (I := RingHom.ker (aeval w : Poly2 N _ →ₐ[AlgebraicClosure K] ℂ))).2 (Set.range_subset_iff.2 fun j => (ev w _).symm.trans (q.2 j)) u
      rw [RingHom.mem_ker, map_mul, map_pow, aeval_X] at this
      exact (mul_eq_zero.1 this).resolve_left (pow_ne_zero _ n0))
    (fun z n0 h => ⟨n0, fun j => (ev z _).trans (h _ ((GenericPointBounds.on hG ge.1).2 _ (Ideal.subset_span ⟨j, rfl⟩)))⟩) hTSpec
  obtain ⟨M, m0, hM⟩ := den χ
  have al : ∀ {V : Type} (q : MvPolynomial V (AlgebraicClosure K)), ∀ᶠ k in atTop, HasBoundedDegreeCoeffsIn {s | HasBoundedAlgebraicRelation k (φ ∘ algebraMap K _ ∘ y) s} k (map φ q) := fun q =>
    eventually_degree_le_and_coeffs _ (Z := fun k s => HasBoundedAlgebraicRelation k (φ ∘ algebraMap K _ ∘ y) s) fun α => by rw [coeff_map]; exact ((o.sized ι ℂ _ _).2 (isAlgebraic_over_image_adjoin φ top _)).1
  filter_upwards [eventually_ge_atTop e, eventually_all.2 fun i => al (a i), eventually_all.2 fun i => al (f i),
    eventually_degree_le_and_coeffs (C (M : ℂ) * map φ (map (aeval (algebraMap K (AlgebraicClosure K) ∘ τ) : _ →ₐ[ℚ] _).toRingHom χ)) (Z := fun k s => Vojta.Val k (φ ∘ algebraMap K _ ∘ τ) s) fun α => by
      obtain ⟨P, h⟩ := hM α
      refine (o.interpolationInput _ P 0).2.1.mono fun k w => ⟨P, w, ?_⟩
      rw [coeff_C_mul, coeff_map, coeff_map, ← aeval_map_algebraMap ℚ, h, map_mul, map_intCast]
      exact congrArg _ (comp_aeval_apply _ φ.toRatAlgHom _).symm] with k hDeg23 hCoeffMem47 hRel31 hFinal41
  refine ⟨e, hDeg23, _, _, _, mul_ne_zero (C_ne_zero.2 (Int.cast_ne_zero.2 m0)) fun z => t2 (map_injective φ φ.injective (z.trans (map_zero _).symm)), hFinal41,
    fun i => ⟨(a1 i).map φ, hCoeffMem47 i⟩, hRel31, ?_, ?_⟩
  · simp only [map_mul, ev]
    exact fun z s u v w => (a2 z s u v w).imp_left fun r => by rw [r, mul_zero]
  · simp only [ev]
    exact a3

end ProjectiveVarieties2.C
