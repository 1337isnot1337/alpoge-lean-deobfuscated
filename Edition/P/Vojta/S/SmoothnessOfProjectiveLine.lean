/- Reading edition
Proves each chart ring is a standard smooth algebra of relative dimension one over ℚ via a
one-variable polynomial isomorphism and that the charts cover, giving smoothness of the
line.
-/

module
public import P.Vojta.P.ProjectiveLineStatements

@[expose] public section

namespace ArithmeticCore.V.SchemeSetting2

open AlgebraicGeometry CategoryTheory MvPolynomial HomogeneousLocalization

attribute [local instance] MvPolynomial.gradedAlgebra

private abbrev ChartRing (i : Fin 2) : Type :=
  Away gradedPieces (X i : MvPolynomial (Fin 2) ℚ)

private abbrev ChartLocalization (i : Fin 2) : Type :=
  Localization (Submonoid.powers (X i : MvPolynomial (Fin 2) ℚ))

private noncomputable abbrev ratToChartRing2 (i : Fin 2) : ℚ →+* ChartRing i :=
  (algebraMap (gradedPieces 0) (ChartRing i)).comp (algebraMap ℚ (gradedPieces 0))

private noncomputable def chartRatio4 (i j : Fin 2) : ChartRing i :=
  Away.mk gradedPieces (X_mem_degree_one i) 1 (X j) (by simpa using X_mem_degree_one j)

private noncomputable def evalChartRatio (i j : Fin 2) : MvPolynomial (Fin 1) ℚ →+* ChartRing i :=
  eval₂Hom (ratToChartRing2 i) fun _ ↦ chartRatio4 i j

private noncomputable def dehomogenizeToMvPolynomial (i : Fin 2) :
    MvPolynomial (Fin 2) ℚ →+* MvPolynomial (Fin 1) ℚ :=
  eval₂Hom C fun k ↦ if k = i then 1 else X 0

private noncomputable def dehomogenizeOneVar (i : Fin 2) :
    ChartLocalization i →+* MvPolynomial (Fin 1) ℚ :=
  IsLocalization.Away.lift (X i) (g := dehomogenizeToMvPolynomial i) (by simp [dehomogenizeToMvPolynomial])

private lemma dehomogenizeOneVar_algebraMap (i : Fin 2) (a : MvPolynomial (Fin 2) ℚ) :
    dehomogenizeOneVar i (algebraMap _ (ChartLocalization i) a) = dehomogenizeToMvPolynomial i a :=
  IsLocalization.Away.lift_eq _ _ _

private lemma chartConst_val (i : Fin 2) (c : ℚ) :
    (ratToChartRing2 i c).val = algebraMap (MvPolynomial (Fin 2) ℚ) (ChartLocalization i) (C c) := by
  rfl

private lemma chartCoord_val_mul_X (i j : Fin 2) :
    (chartRatio4 i j).val * algebraMap (MvPolynomial (Fin 2) ℚ) (ChartLocalization i) (X i) =
      algebraMap (MvPolynomial (Fin 2) ℚ) (ChartLocalization i) (X j) := by
  rw [chartRatio4, Away.val_mk, Localization.mk_eq_mk']
  convert IsLocalization.mk'_spec (ChartLocalization i) (X j : MvPolynomial (Fin 2) ℚ) _
    using 3
  simp

private lemma monomial_eq_mul_pow_of_ne {i j : Fin 2} (hij : j ≠ i) (m : Fin 2 →₀ ℕ) (c : ℚ) :
    monomial m c = C c * X i ^ m i * X j ^ m j := by
  rw [monomial_eq, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two]
  fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | (simp; ring)

private lemma sum_exponents_of_ne {i j : Fin 2} (hij : j ≠ i) {n : ℕ} {m : Fin 2 →₀ ℕ}
    (h : m 0 + m 1 = n) : m i + m j = n := by
  fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | (simp at h ⊢; omega)

private lemma dehomogenize_comp_rescale_eq_id {i j : Fin 2} (hij : j ≠ i) :
    ((dehomogenizeOneVar i).comp (algebraMap (ChartRing i) (ChartLocalization i))).comp (evalChartRatio i j) =
      RingHom.id _ := by
  apply MvPolynomial.ringHom_ext
  · intro c
    exact RingHom.congr_fun (Subsingleton.elim (α := ℚ →+* MvPolynomial (Fin 1) ℚ)
      ((((dehomogenizeOneVar i).comp (algebraMap _ _)).comp (evalChartRatio i j)).comp C)
      ((RingHom.id _).comp C)) c
  · intro k
    obtain rfl : k = 0 := Subsingleton.elim k 0
    have h := congr(dehomogenizeOneVar i $(chartCoord_val_mul_X i j))
    rw [map_mul, dehomogenizeOneVar_algebraMap, dehomogenizeOneVar_algebraMap] at h
    simpa [evalChartRatio, dehomogenizeToMvPolynomial, hij] using h

private lemma rescale_surjective {i j : Fin 2} (hij : j ≠ i) :
    Function.Surjective (evalChartRatio i j) := by
  intro x
  obtain ⟨n, a, ha, rfl⟩ := Away.mk_surjective gradedPieces (X_mem_degree_one i) x
  refine ⟨∑ m ∈ a.support, C (a.coeff m) * X 0 ^ m j, val_injective _ ?_⟩
  have hunit : IsUnit (algebraMap (MvPolynomial (Fin 2) ℚ) (ChartLocalization i) (X i ^ n)) :=
    IsLocalization.map_units (ChartLocalization i) (⟨X i ^ n, n, rfl⟩ : Submonoid.powers _)
  rw [← hunit.mul_left_inj]
  have hMkMulEq : (Away.mk gradedPieces (X_mem_degree_one i) n a ha).val *
      algebraMap (MvPolynomial (Fin 2) ℚ) (ChartLocalization i) (X i ^ n) =
        algebraMap _ _ a := by
    rw [Away.val_mk, Localization.mk_eq_mk']
    exact IsLocalization.mk'_spec _ _ _
  rw [hMkMulEq, ← HomogeneousLocalization.algebraMap_apply]
  conv_rhs => rw [← a.support_sum_monomial_coeff]
  rw [map_sum, map_sum, Finset.sum_mul, map_sum]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hDegSum : m i + m j = n := by
    refine sum_exponents_of_ne hij ?_
    have := ha (mem_support_iff.mp hm)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using this
  rw [monomial_eq_mul_pow_of_ne hij, ← hDegSum, pow_add]
  simp only [map_mul, map_pow, evalChartRatio, eval₂Hom_C, eval₂Hom_X',
    HomogeneousLocalization.algebraMap_apply, chartConst_val]
  rw [← chartCoord_val_mul_X i j]
  ring

private lemma chart_standard_smooth (i : Fin 2) :
    (ratToChartRing2 i).IsStandardSmoothOfRelativeDimension 1 := by
  let := (ratToChartRing2 i).toAlgebra
  have hij : i.rev ≠ i := by fin_cases i <;> decide
  have hinj : Function.Injective (evalChartRatio i i.rev) := by
    intro a b h
    have ha := RingHom.congr_fun (dehomogenize_comp_rescale_eq_id hij) a
    have hb := RingHom.congr_fun (dehomogenize_comp_rescale_eq_id hij) b
    simp only [RingHom.comp_apply, RingHom.id_apply] at ha hb
    rw [← ha, ← hb, h]
  let e : MvPolynomial (Fin 1) ℚ ≃ₐ[ℚ] ChartRing i :=
    AlgEquiv.ofRingEquiv (f := RingEquiv.ofBijective (evalChartRatio i i.rev)
      ⟨hinj, rescale_surjective hij⟩) fun c ↦ by
        change evalChartRatio i i.rev (C c) = ratToChartRing2 i c
        rw [evalChartRatio, eval₂Hom_C]
  exact Algebra.IsStandardSmoothOfRelativeDimension.of_algEquiv (n := 1) e

private lemma iSup_chartOpen_eq_top : ⨆ i, chartOpen i = ⊤ := by
  apply Proj.iSup_basicOpen_eq_top
  intro x hx
  have h0 : x.coeff 0 = 0 := by
    have h : homogeneousComponent 0 x = 0 := by
      have h' := (HomogeneousIdeal.mem_irrelevant_iff gradedPieces x).mp hx
      rw [GradedRing.proj_apply] at h'
      rw [← decomposition.decompose'_apply]
      exact h'
    rwa [homogeneousComponent_zero, C_eq_zero] at h
  rw [← Set.image_univ, mem_ideal_span_X_image]
  intro m hm
  have hm0 : m ≠ 0 := by
    rintro rfl
    exact (mem_support_iff.mp hm) h0
  obtain ⟨k, hk⟩ := Finsupp.ne_iff.mp hm0
  exact ⟨k, Set.mem_univ _, hk⟩

theorem projective_line_smooth : lineIsSmooth := by
  unfold lineIsSmooth structureMorphism
  have hloc : IsZariskiLocalAtSource (@SmoothOfRelativeDimension.{0} 1) :=
    HasRingHomProperty.instIsZariskiLocalAtSource
  have : MorphismProperty.RespectsIso (@SmoothOfRelativeDimension.{0} 1) := hloc.1
  rw [IsZariskiLocalAtSource.iff_of_iSup_eq_top (P := @SmoothOfRelativeDimension.{0} 1) _
    iSup_chartOpen_eq_top]
  intro i
  rw [← MorphismProperty.cancel_left_of_respectsIso (P := @SmoothOfRelativeDimension.{0} 1)
    (Proj.basicOpenIsoSpec gradedPieces (X i) (X_mem_degree_one i) one_pos).inv,
    ← Category.assoc, ← Category.assoc, Proj.basicOpenIsoSpec_inv_ι, Proj.awayι_toSpecZero,
    ← Spec.map_comp, HasRingHomProperty.Spec_iff (P := @SmoothOfRelativeDimension.{0} 1)]
  exact RingHom.locally_of RingHom.isStandardSmoothOfRelativeDimension_respectsIso _
    (chart_standard_smooth i)

end ArithmeticCore.V.SchemeSetting2
