/- Reading edition
Establishes Galois equivariance of affine coordinates and injectivity on geometric points,
then applies these facts under compatible period and Weierstrass fiber hypotheses.
-/

module
public import P.Consequences.V.VeluIsogenyFromLatticeInclusionPart3
public import P.Consequences.G.GaloisDescentOfPolynomialCoefficientsPart3

@[expose] public section

namespace ArithmeticResults

open WeierstrassCurve WeierstrassCurve.Affine Polynomial

section Galois

variable {F : Type} [Field F] [NumberField F] (W : WeierstrassCurve F)
  (g : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F)

omit [NumberField F] in
private theorem affine_x_galois_action (T : GeometricPoints W) :
    pointX (galoisAction W g T) = g (pointX T) := by
  rcases T with _ | ⟨x, y, h⟩
  · exact (map_zero g).symm
  · rfl

omit [NumberField F] in
private theorem affine_y_galois_action (T : GeometricPoints W) :
    pointY2 (galoisAction W g T) = g (pointY2 T) := by
  rcases T with _ | ⟨x, y, h⟩
  · exact (map_zero g).symm
  · rfl

omit [NumberField F] in
open Classical in
private theorem galois_action_injective : Function.Injective (galoisAction W g) :=
  Point.map_injective (W' := W) (f := (g : AlgebraicClosure F →ₐ[F] AlgebraicClosure F))

end Galois

private theorem x_rep_zero_eq_affine_x {K : Type} [Field K] {W : WeierstrassCurve K}
    {Q : W.toAffine.Point} (hQ : Q ≠ 0) : Q.xRep 0 = pointX Q := by
  rcases Q with _ | ⟨x, y, h⟩
  · exact absurd rfl hQ
  · rw [Point.xRep_some]
    rfl

theorem galois_transfer_of_periods_and_fibers (hU : CompatiblePeriodPairExists) (hF : WeierstrassPFiberDescription) :
    IsogenyOfBaseFieldLatticeMap := by
  classical
  intro F _ _ W₁ W₂ hΔ₁ hDiscTwo ⟨σ, L₁, L₂, α, hL₁, hL₂, hα, hmul⟩
  obtain ⟨φ, S, hS, hPhiSpec, hx⟩ :=
    exists_velu_isogeny_of_lattice_mul hU hF W₁ W₂ hΔ₁ σ hL₁ hL₂ hα hmul
  have himage : ∀ g, S.image (galoisAction W₁ g) = S := fun g ↦ by
    refine Finset.eq_of_subset_of_card_le (fun T hT ↦ ?_)
      (Finset.card_image_of_injective S (galois_action_injective W₁ g)).ge
    obtain ⟨T', hT', rfl⟩ := Finset.mem_image.mp hT
    obtain ⟨hNonzero, hφ⟩ := (hS T').mp hT'
    refine (hS _).mpr ⟨fun h ↦ hNonzero ?_, by rw [hPhiSpec, hφ, map_zero]⟩
    exact galois_action_injective W₁ g (h.trans (map_zero _).symm)
  have hGalInvariant : ∀ g : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F,
      (translationSumDenominator S).map (g : AlgebraicClosure F →+* AlgebraicClosure F) = translationSumDenominator S := fun g ↦ by
    rw [← translation_denominator_image _ (galoisAction W₁ g) (galois_action_injective W₁ g) (affine_x_galois_action W₁ g),
      himage]
  have hGalInvariant2 : ∀ g : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F,
      (translationSumNumerator S).map (g : AlgebraicClosure F →+* AlgebraicClosure F) = translationSumNumerator S := fun g ↦ by
    have hW : (W₁.baseChange (AlgebraicClosure F)).map
        (g : AlgebraicClosure F →+* AlgebraicClosure F) = W₁.baseChange (AlgebraicClosure F) :=
      WeierstrassCurve.map_baseChange W₁ (g : AlgebraicClosure F →ₐ[F] AlgebraicClosure F)
    rw [← translation_numerator_image _ hW (galoisAction W₁ g) (galois_action_injective W₁ g) (affine_x_galois_action W₁ g)
      (affine_y_galois_action W₁ g), himage]
  have hcg : ∀ g : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F,
      g (∑ T ∈ S, pointX T) = ∑ T ∈ S, pointX T := fun g ↦ by
    rw [map_sum]
    conv_rhs => rw [← himage g]
    rw [Finset.sum_image fun _ _ _ _ h ↦ galois_action_injective W₁ g h]
    simp only [affine_x_galois_action]
  let Q : Polynomial (AlgebraicClosure F) :=
    C (algebraMap F _ (α⁻¹ ^ 2)) * ((X + C (algebraMap F _ (W₁.b₂ / 12)) - C (∑ T ∈ S, pointX T)) *
      translationSumDenominator S + C (algebraMap F _ (1 / 2)) * translationSumNumerator S) -
      C (algebraMap F _ (W₂.b₂ / 12)) * translationSumDenominator S
  have hGalInvariant3 : ∀ g : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F,
      Q.map (g : AlgebraicClosure F →+* AlgebraicClosure F) = Q := fun g ↦ by
    simp only [Q, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_add, map_X, map_C, hGalInvariant,
      hGalInvariant2, RingHom.coe_coe, AlgEquiv.commutes, hcg]
  obtain ⟨g₀, hg₀⟩ := polynomial_descends_of_galois_fixed hGalInvariant
  obtain ⟨f₀, hf₀⟩ := polynomial_descends_of_galois_fixed hGalInvariant3
  refine ⟨φ, f₀, g₀, ?_, hPhiSpec, fun P hP ↦ ?_⟩
  · refine Set.Finite.to_subtype ((S.finite_toSet.union (Set.finite_singleton 0)).subset
      fun T hT ↦ ?_)
    by_cases h0 : T = 0
    · exact Or.inr h0
    · exact Or.inl ((hS T).mpr ⟨h0, AddMonoidHom.mem_ker.mp hT⟩)
  obtain ⟨hu, hVSpec⟩ := hx P hP
  rcases P with _ | ⟨u, v, h⟩
  · exact (hP (map_zero φ)).elim
  have h0 : (0 : GeometricPoints W₁) ∉ S := fun h ↦ ((hS 0).mp h).1 rfl
  have hneg : ∀ T ∈ S, -T ∈ S := fun T hT ↦ by
    obtain ⟨hNonzero, hφ⟩ := (hS T).mp hT
    exact (hS _).mpr ⟨neg_ne_zero.mpr hNonzero, by rw [map_neg, hφ, neg_zero]⟩
  have hsum := twice_translation_sum_mul_denominator S h0 hneg h hu
  rw [x_rep_zero_eq_affine_x hP, Point.xRep_some, Matrix.cons_val_zero, ← eval_map_algebraMap,
    ← eval_map_algebraMap, hg₀, hf₀]
  refine ⟨translation_denominator_eval_ne_zero S hu, ?_⟩
  rw [hVSpec]
  have hpx : pointX (Point.some u v h : GeometricPoints W₁) = u := rfl
  simp only [Q, hpx, eval_sub, eval_mul, eval_add, eval_pow, eval_X, eval_C, Finset.sum_sub_distrib,
    map_pow, map_inv₀, map_div₀, map_ofNat, map_one]
  linear_combination ((algebraMap F (AlgebraicClosure F) α)⁻¹ ^ 2 / 2) * hsum

end ArithmeticResults
