/- Reading edition
Studies the affine chart where the j-th coordinate is invertible. Builds the constant ring
map and the coordinate sections, shows the j-th coordinate equals one, and shows every
section is a polynomial in the coordinates.
-/

import P.AdditionalResults.C.ChartOpenIsAffine

namespace AbelianSetting2.AbelianGroupModel

open CategoryTheory AlgebraicGeometry MonObj MvPolynomial ArithmeticResults.LogCotangent2

noncomputable section

namespace ProjectiveChartRealization

variable {K : Ground2} {r : ℕ} {κ : Type} {ρ : κ → MvPolynomial (Fin (r + 1)) K} {G : AbelianGroupModel K}
  {T : ProjectiveGroupFunctor ρ}
  {ψ : ∀ (R : Type) [CommRing R] [Algebra K R], T.CoordinateFamily R ≃+ Additive (Over.mk (specMap2 (algebraMap K R)) ⟶ G.X)}
  (hψ : GoodReductionAwayFromS T ψ) {j : Fin (r + 1)} (hj : T.IsChart2 j)

def constants2 : K →+* Γ(G.X.left, chartOpen2 hψ j) :=
  (Spec.preimage ((chartOpen_isAffineOpen hj hψ).fromSpec ≫ G.X.hom)).hom

theorem fromSpec_comp_structure_eq :
    (chartOpen_isAffineOpen hj hψ).fromSpec ≫ G.X.hom = specMap2 (constants2 hψ hj) :=
  (Spec.map_preimage _).symm

theorem eval_comp_chartConstants_eq {R : Type} [CommRing R] (e : K →+* R) (P : Spec (.of R) ⟶ G.X.left)
    (hP : P ≫ G.X.hom = specMap2 e) (h : ⊤ ≤ P ⁻¹ᵁ chartOpen2 hψ j) : (evalPolynomialOverMv h).comp (constants2 hψ hj) = e := by
  rw [← spec_map_section_eval_from_spec (chartOpen_isAffineOpen hj hψ) h, Category.assoc, fromSpec_comp_structure_eq] at hP
  simp only [specMap2, ← Spec.map_comp, ← CommRingCat.ofHom_comp] at hP
  exact congrArg CommRingCat.Hom.hom (Spec.map_injective hP)

theorem exists_power_scale_parameters : ∃ x : Fin (r + 1) → Γ(G.X.left, chartOpen2 hψ j),
    letI := (constants2 hψ hj).toAlgebra
    T.FieldInequalityAt (tailCoords (ψ := ψ) (chartOpen_isAffineOpen hj hψ).fromSpec (fromSpec_comp_structure_eq hψ hj)) j x := by
  letI := (constants2 hψ hj).toAlgebra
  refine (preimage_chartOpen_top_iff_coords hψ _ j).1 ?_
  rw [morphism_pointOfMorphism, (chartOpen_isAffineOpen hj hψ).fromSpec_preimage_self]

def ratio_const_of_sq_eq : Fin (r + 1) → Γ(G.X.left, chartOpen2 hψ j) := (exists_power_scale_parameters hψ hj).choose

theorem ratio_self2 : ratio_const_of_sq_eq hψ hj j = 1 :=
  letI := (constants2 hψ hj).toAlgebra
  (T.eq_of_heightBound (exists_power_scale_parameters hψ hj).choose_spec).1

theorem chart_coords_eval_spec {R : Type} [CommRing R] [Algebra K R] (P : T.CoordinateFamily R)
    (h : ⊤ ≤ (ψ R P).toMul.left ⁻¹ᵁ chartOpen2 hψ j) :
    T.FieldInequalityAt P j fun i => value2 (ψ R P).toMul.left _ (ratio_const_of_sq_eq hψ hj i) := by
  letI := (constants2 hψ hj).toAlgebra
  have e₁ := spec_map_section_eval_from_spec (chartOpen_isAffineOpen hj hψ) h
  have hc := eval_comp_chartConstants_eq hψ hj (algebraMap K R) _ (Over.w (ψ R P).toMul) h
  let eK : Γ(G.X.left, chartOpen2 hψ j) →ₐ[K] R := { evalPolynomialOverMv h with commutes' := fun a => congrArg (· a) hc }
  have ht : T.map eK (tailCoords (ψ := ψ) _ (fromSpec_comp_structure_eq hψ hj)) = P :=
    point_eq_of_morphism_eq (ψ := ψ) (by rw [hψ, morphism_pointOfMorphism]; exact e₁)
  have := T.map_ratio_witness_iff eK (exists_power_scale_parameters hψ hj).choose_spec
  rw [ht] at this
  convert this using 2 with i
  exact value_eq_section_eval h _

theorem chartLift_mk_eq_aeval {R : Type} [CommRing R] [Algebra K R] (x : Fin (r + 1) → R) (h₁ : x j = 1)
    (h : ∀ i, aeval x (ρ i) = 0) (q : MvPolynomial (Fin (r + 1)) K) :
    chartLift3 x h₁ h (Ideal.Quotient.mk _ q) = aeval x q :=
  Ideal.Quotient.lift_mk _ _ _

theorem section_eq_eval_poly_coords (s : Γ(G.X.left, chartOpen2 hψ j)) :
    ∃ p : MvPolynomial (Fin (r + 1)) K, s = p.eval₂ (constants2 hψ hj) (ratio_const_of_sq_eq hψ hj) := by
  letI := (constants2 hψ hj).toAlgebra
  have hU := chartOpen_isAffineOpen hj hψ
  have hat := (exists_power_scale_parameters hψ hj).choose_spec
  have e₁ := point_morphism_factors_chartMap hj hψ hat
  rw [morphism_pointOfMorphism] at e₁
  have e₂ := spec_map_section_eval_from_spec hU (chartMap_preimage_chartOpen_top hj hψ)
  rw [← e₂, ← Category.assoc] at e₁
  have e₃ := (cancel_mono hU.fromSpec).1 (e₁.symm.trans (Category.id_comp _).symm)
  simp only [specMap2, ← Spec.map_comp] at e₃
  rw [← Spec.map_id] at e₃
  have e₄ := congrArg CommRingCat.Hom.hom (Spec.map_injective e₃)
  obtain ⟨p, hp⟩ := Ideal.Quotient.mk_surjective (evalPolynomialOverMv (chartMap_preimage_chartOpen_top hj hψ) s)
  refine ⟨p, ?_⟩
  refine (RingHom.congr_fun e₄ s).symm.trans ?_
  simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.comp_apply]
  rw [← hp, AlgHom.coe_toRingHom, chartLift_mk_eq_aeval]
  rfl

theorem exists_bounded_lift_of_place (s : Γ(G.X.left, chartOpen2 hψ j)) :
    ∃ p : MvPolynomial (Fin (r + 1)) K, ∀ (R : Type) [CommRing R] (e : K →+* R) (P : Spec (.of R) ⟶ G.X.left),
      P ≫ G.X.hom = specMap2 e → ∀ h : ⊤ ≤ P ⁻¹ᵁ chartOpen2 hψ j,
        value2 P _ s = p.eval₂ e fun i => value2 P _ (ratio_const_of_sq_eq hψ hj i) := by
  obtain ⟨p, rfl⟩ := section_eq_eval_poly_coords hψ hj s
  refine ⟨p, fun R _ e P hP h => ?_⟩
  rw [value_eq_section_eval h, eval₂_comp_left, eval_comp_chartConstants_eq hψ hj e P hP h]
  congr 1
  funext i
  exact (value_eq_section_eval h _).symm

include hj in
theorem mem_chart_iff_isUnit_coord {i : Fin (r + 1)} (hi : T.IsChart2 i) {R : Type} [CommRing R] [Algebra K R]
    (P : T.CoordinateFamily R) (h : ⊤ ≤ (ψ R P).toMul.left ⁻¹ᵁ chartOpen2 hψ j) :
    ⊤ ≤ (ψ R P).toMul.left ⁻¹ᵁ chartOpen2 hψ i ↔ IsUnit (value2 (ψ R P).toMul.left _ (ratio_const_of_sq_eq hψ hj i)) := by
  have hWitness := chart_coords_eval_spec hψ hj P h
  rw [preimage_chartOpen_top_iff_coords]
  constructor
  · rintro ⟨y, hy⟩
    have e := congrFun (T.compatible3 hWitness hy) j
    rw [(T.eq_of_heightBound hWitness).1, Pi.smul_apply, smul_eq_mul] at e
    exact IsUnit.of_mul_eq_one _ e.symm
  · rintro ⟨u, hu⟩
    refine ⟨_, T.smul hi hWitness (u := ↑u⁻¹) ?_⟩
    rw [← hu, Units.inv_mul]

end ProjectiveChartRealization

end

end AbelianSetting2.AbelianGroupModel
