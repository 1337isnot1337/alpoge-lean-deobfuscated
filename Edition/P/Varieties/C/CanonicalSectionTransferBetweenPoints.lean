/- Reading edition
Shows that points satisfying the frame structure are zeros of the generators, and
transfers homogeneous sections between two such points using canonical forms, height
bounds and a scaling ratio.
-/

import P.Varieties.D.DirectionsIncludedBundle
import P.Varieties.D.DerivationsOnProjectiveCoordinates

noncomputable section

open MvPolynomial SmoothHypersurfaces2

namespace ProjectiveVarieties2.ProjectiveDerivationLemmas
variable {E R : Type} [Field E] [Field R] [Algebra E R] {N : ℕ}

theorem vanishing_and_on_of_isPoint {n d : ℕ} {J : Type} [Fintype J] (o : DirectionsIncluded) {G : J → Poly2 N E} {l : Fin N} {S : Fin n → Fin N} {x : Fin N → R} {D} (h : ∀ j, (G j).IsHomogeneous d)
    (P : GenericFramedPoint G l S x D) : (∀ j, aeval x (G j) = 0) ∧ On2 (gen G) (algebraMap E R) x :=
  have z : ∀ j, aeval x (G j) = 0 := fun j => (P.exists_generic_point4.2 _ d (h j)).1 fun _ => ⟨0, by rw [pow_zero, one_mul]; exact Ideal.subset_span ⟨j, rfl⟩⟩
  ⟨z, ((o.gen N E J G).1 R _ x).1.2 ⟨P.exists_generic_point4.1, z⟩⟩

theorem exists_homogeneous_relation_transport [CharZero E] (fr : PointHeightBoundsAndGeneralType) (fb : SectionsRealizePolynomials) {n d a b e e' : ℕ} {J : Type} [Fintype J] {G G' : J → Poly2 N E} {l l' : Fin N}
    {S S' : Fin n → Fin N} {x x' : Fin N → R} {D D' γ γ'} (a0 : 0 < a) (hbPos9 : 0 < b) (h : ∀ j, (G j).IsHomogeneous d) (h' : ∀ j, (G' j).IsHomogeneous d)
    (P : GenericFramedPoint G l S x D) (P' : GenericFramedPoint G' l' S' x' D') (s : IsLocalCompleteIntersection (N - (n + 1)) G) (c : DeterminantChartData n a b e (gen G) γ)
    (c' : DeterminantChartData n a b e' (gen G') γ') (j : R) (hj : ∀ O m g, UniformBounds2.HasLogJacobianValuationBound D' O m g 1 → UniformBounds2.HasLogJacobianValuationBound D O m (g * j ^ m) 1) : ∃ k₀, ∀ t ≥ k₀, ∀ f' : Poly2 N E,
      f'.IsHomogeneous (b * t) → ∃ f : Poly2 N E, f.IsHomogeneous (b * t) ∧
        aeval x f = aeval x' f' * (j ^ a * aeval x (diagonalChartPolynomial γ l S) / aeval x' (diagonalChartPolynomial γ' l' S')) ^ t := by
  obtain ⟨k₀, H⟩ := fb N n d E R J G l S x D h P a b e γ a0 hbPos9 s c
  refine ⟨k₀, fun t ht f' hf => ?_⟩
  obtain ⟨f, h1, h2⟩ := H t ht _ fun O hO => hj O _ _ ((fr N n d E R J G' l' S' x' D' h' P' a b e' γ' c').1 t f' O hf hO.2)
  refine ⟨f, h1, ?_⟩
  rw [h2]
  ring

end ProjectiveVarieties2.ProjectiveDerivationLemmas

theorem ProjectiveVarieties2.comparison_of_directions_and_frame_bounds : DirectionsIncluded → UniformBoundInputs → TensorChartChangeLaw → PointHeightBoundsAndGeneralType → SectionsRealizePolynomials → DerivativeTransferCriterion := by
  intro o u cc fr fb s N n d a b k E R _ _ _ _ _ _ F F' l l' S S' x x' D D' δ a0 hbPos9 g g' P P' z
  letI : Algebra k R := ((algebraMap E R).comp (algebraMap k E)).toAlgebra
  have : IsScalarTower k E R := .of_algebraMap_eq fun _ => rfl
  have : CharZero E := charZero_of_injective_algebraMap (algebraMap k E).injective
  have : CharZero R := charZero_of_injective_algebraMap (algebraMap E R).injective
  obtain ⟨h, hNice, e, γ, c⟩ := g.nice.1
  obtain ⟨h', hNicePrime, e', γ', c'⟩ := g'.nice.1
  obtain ⟨traceBounds, hOneLeI⟩ := ProjectiveDerivationLemmas.vanishing_and_on_of_isPoint o h P
  obtain ⟨topGram, hThreeLePow⟩ := ProjectiveDerivationLemmas.vanishing_and_on_of_isPoint o h' P'
  have n1 : aeval x (diagonalChartPolynomial γ l S) ≠ 0 := (cc N n a b e d E E R _ _ _ γ l S x D h c hOneLeI P.one (fun i => (D i).map_algebraMap) P.frame.dual).1
  have hTorusNe : aeval x' (diagonalChartPolynomial γ' l' S') ≠ 0 := (cc N n a b e' d E E R _ _ _ γ' l' S' x' D' h' c' hThreeLePow P'.one (fun i => (D' i).map_algebraMap) P'.frame.dual).1
  obtain ⟨j, hjNeZero, hj, hj'⟩ : ∃ j : R, j ≠ 0 ∧ (∀ O m g, UniformBounds2.HasLogJacobianValuationBound D' O m g 1 → UniformBounds2.HasLogJacobianValuationBound D O m (g * j ^ m) 1) ∧ ∀ O m g, UniformBounds2.HasLogJacobianValuationBound D O m g 1 → UniformBounds2.HasLogJacobianValuationBound D' O m (g * j⁻¹ ^ m) 1 := by
    obtain ⟨hjNeZero, hj⟩ := (u.left_supplement_of_base E R P.frame.fg (Fin n) _ P'.frame.tb).2 _ D P.frame
    exact ⟨_, hjNeZero, fun O m g ⟨w, h1, h2⟩ => ⟨w, h1, ProjectiveDerivationLemmas.valuation_mul_pow_le O (hj D' P'.frame w) h2⟩,
      fun O m g ⟨w, h1, h2⟩ => ⟨w, h1, ProjectiveDerivationLemmas.valuation_mul_pow_le O ((eq_inv_mul_iff_mul_eq₀ hjNeZero).2 (hj D' P'.frame w).symm) h2⟩⟩
  obtain ⟨k₁, H₁⟩ := ProjectiveDerivationLemmas.exists_homogeneous_relation_transport fr fb a0 hbPos9 h h' P P' hNice c c' j hj
  obtain ⟨k₂, H₂⟩ := ProjectiveDerivationLemmas.exists_homogeneous_relation_transport fr fb a0 hbPos9 h' h P' P hNicePrime c' c j⁻¹ hj'
  obtain ⟨ε, -, hε⟩ := (o.components3 s N d).1
  have cf : ∀ (F : MultiForm s N E) β α, (components3 d (derivCoeffs2 δ F) β).coeff α = δ ((components3 d F β).coeff α) := fun F β α => by
    rw [hε, hε]
    exact ProjectiveDerivationLemmas.co δ F _
  obtain ⟨D₁, hD1⟩ := ((o.latticeInput k R).2.2 E).1 δ
  obtain ⟨D₂, hD, hS⟩ := ProjectiveDerivationLemmas.exists_derivation_killing_basis hD1 (x ∘ S) D P.frame.dual
  have hx : (fun i => D₂ (x i)) = 0 := by
    have t : (fun i => D₂ (x i)) ∈ tangent2 (gen (components3 d F)) (algebraMap E R) x := ((((o.gen N E _ (components3 d F)).1 R _ x).2 hOneLeI).1 _).2 fun β => by
      have := ProjectiveDerivationLemmas.derivation_aeval_eq_add_sum_pderiv hD x (components3 d F β) 0 fun α => by rw [← cf, z, hε]; simp
      rw [traceBounds, map_zero, map_zero, zero_add] at this
      exact this.symm
    obtain ⟨w, c₀, -, sp, -, v⟩ := c.2 R _ x hOneLeI.1 hOneLeI.2
    rw [← sp] at t
    refine ProjectiveDerivationLemmas.eq_zero_of_mem_span_det_ne_zero w (Fin.cons l S) (fun q => n1 <| (v l fun _ => Fin.cons l S).trans
      (mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ ⟨0, a0⟩) q))) _ t fun j => Fin.cases ?_ (fun j => hS j) j
    exact (congrArg D₂ P.one).trans D₂.map_one_eq_zero
  obtain ⟨K, hK⟩ : ∃ K, b * (k₁ + k₂ + 2) = K + 2 := ⟨b * (k₁ + k₂ + 2) - 2, by
    have := Nat.le_mul_of_pos_left (k₁ + k₂ + 2) hbPos9
    omega⟩
  have H₃ := H₁ (k₁ + k₂ + 2) (by omega)
  have H₄ := H₂ (k₁ + k₂ + 2) (by omega)
  rw [hK] at H₃ H₄
  rw [ProjectiveDerivationLemmas.inv_ratio_pow_eq_inv] at H₄
  obtain ⟨μ, hμ⟩ := ProjectiveDerivationLemmas.exists_scalar_homogeneous_derivative_relation hD x x' (congrFun hx) K _ H₃ H₄ (pow_ne_zero _ (div_ne_zero (mul_ne_zero (pow_ne_zero _ hjNeZero) n1) hTorusNe))
  choose q hq eq using hμ
  refine o.tangent s N n d a b k E F' δ g' ⟨K + 2, q, hq, fun i m m' => (P'.exists_generic_point4.2 _ _
    (((isHomogeneous_X_pow m' _).mul (hq i m)).sub ((isHomogeneous_X_pow m _).mul (hq i m')))).2 ?_, fun β m => (P'.exists_generic_point4.2 _ (K + 2 + d)
      ((IsHomogeneous.sum _ _ _ fun i _ => ?_).sub ((isHomogeneous_X_pow m _).mul (ProjectiveDerivationLemmas.hom (cf F' β) (h' β))))).2
        (ProjectiveDerivationLemmas.aeval_euler_derivation_relation hD x' (h' β) (cf F' β) (topGram β) m _ μ _ fun i => eq i m)⟩
  · simp only [map_sub, map_mul, map_pow, aeval_X, eq]
    ring
  · have := ((h' β).pderiv (i := i)).mul (hq i m)
    rwa [show d - 1 + (K + 2 + 1) = K + 2 + d by have := g'.pos; omega] at this
