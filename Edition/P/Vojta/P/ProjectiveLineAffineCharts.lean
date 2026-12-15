/- Reading edition
Identifies each standard affine chart of the rational projective line with the polynomial
ring via dehomogenization and shows the affine coordinate and its inverse arise from the
two charts.
-/

module
public import P.Vojta.P.ProjectiveLineAbcReductionStatements

@[expose] public section

namespace ArithmeticCore.V.SchemeSetting2

open AlgebraicGeometry CategoryTheory MvPolynomial HomogeneousLocalization

attribute [local instance] MvPolynomial.gradedAlgebra

section

attribute [-instance] SmoothProjModel.instCharZeroFunctionField

private noncomputable def chartRatio3 (i j : Fin 2) : Away gradedPieces (X i) :=
  Away.mk gradedPieces (X_mem_degree_one i) 1 (X j) (by simpa using X_mem_degree_one j)

private noncomputable def ratToChartRing (i : Fin 2) : ℚ →+* Away gradedPieces (X i) :=
  (algebraMap (gradedPieces 0) (Away gradedPieces (X i))).comp (algebraMap ℚ (gradedPieces 0))

private noncomputable def polyToChart (i : Fin 2) : Polynomial ℚ →+* Away gradedPieces (X i) :=
  Polynomial.eval₂RingHom (ratToChartRing i) (chartRatio3 i (i + 1))

private noncomputable def dehomogenizeToPolynomial (i : Fin 2) : MvPolynomial (Fin 2) ℚ →+* Polynomial ℚ :=
  eval₂Hom Polynomial.C fun k ↦ if k = i then 1 else Polynomial.X

private noncomputable def dehomogenizeLift (i : Fin 2) :
    Localization.Away (X i : MvPolynomial (Fin 2) ℚ) →+* Polynomial ℚ :=
  IsLocalization.Away.lift (X i) (g := dehomogenizeToPolynomial i) (by simp [dehomogenizeToPolynomial])

private lemma dehomogenizeLift_polyToChart (i : Fin 2) (p : Polynomial ℚ) :
    dehomogenizeLift i (algebraMap _ _ (polyToChart i p)) = p := by
  have key : (dehomogenizeLift i).comp ((algebraMap (Away gradedPieces (X i))
      (Localization.Away (X i : MvPolynomial (Fin 2) ℚ))).comp (polyToChart i)) =
      RingHom.id _ := by
    refine Polynomial.ringHom_ext' (RingHom.ext_rat _ _) ?_
    have h := IsLocalization.mk'_spec (Localization.Away (X i : MvPolynomial (Fin 2) ℚ))
      (X (i + 1)) (⟨X i ^ 1, 1, rfl⟩ : Submonoid.powers (X i : MvPolynomial (Fin 2) ℚ))
    have h2 := congrArg (dehomogenizeLift i) h
    simp only [map_mul, dehomogenizeLift, IsLocalization.Away.lift_eq] at h2
    simp only [RingHom.coe_comp, Function.comp_apply, polyToChart, Polynomial.coe_eval₂RingHom,
      Polynomial.eval₂_X, HomogeneousLocalization.algebraMap_apply, chartRatio3, Away.val_mk,
      Localization.mk_eq_mk', RingHom.id_apply, dehomogenizeLift]
    fin_cases i <;> simpa [dehomogenizeToPolynomial] using h2
  exact RingHom.congr_fun key p

private lemma polyToChart_injective (i : Fin 2) : Function.Injective (polyToChart i) :=
  Function.LeftInverse.injective (g := fun y ↦ dehomogenizeLift i (algebraMap _ _ y))
    (dehomogenizeLift_polyToChart i)

private lemma degreeZero_eq_const (r : gradedPieces 0) :
    r = algebraMap ℚ (gradedPieces 0) ((r : MvPolynomial (Fin 2) ℚ).coeff 0) := by
  apply Subtype.ext
  have h : (r : MvPolynomial (Fin 2) ℚ).totalDegree = 0 :=
    (totalDegree_zero_iff_isHomogeneous _).2 r.2
  rw [SetLike.GradeZero.coe_algebraMap, MvPolynomial.algebraMap_eq]
  exact totalDegree_eq_zero_iff_eq_C.1 h

private lemma adjoin_X_eq_top :
    Algebra.adjoin (gradedPieces 0) (Set.range (X : Fin 2 → MvPolynomial (Fin 2) ℚ)) = ⊤ := by
  refine Algebra.eq_top_iff.2 fun p ↦ ?_
  induction p using MvPolynomial.induction_on with
  | C c =>
    have hc : (C c : MvPolynomial (Fin 2) ℚ) ∈ gradedPieces 0 := isHomogeneous_C _ c
    exact Subalgebra.algebraMap_mem _ (⟨C c, hc⟩ : gradedPieces 0)
  | add p q hp hq => exact add_mem hp hq
  | mul_X p n hp => exact mul_mem hp (Algebra.subset_adjoin ⟨n, rfl⟩)

private lemma chartMk_monomial_eq_pow (i j : Fin 2) (hij : i ≠ j) (a : ℕ) (exponent29 : Fin 2 → ℕ)
    (hai : ∑ k, exponent29 k • 1 = a • 1) (hmem : (∏ k, X k ^ exponent29 k : MvPolynomial (Fin 2) ℚ) ∈
      gradedPieces (a • 1)) :
    Away.mk gradedPieces (X_mem_degree_one i) a (∏ k, X k ^ exponent29 k) hmem =
      chartRatio3 i j ^ exponent29 j := by
  apply val_injective
  simp only [Fin.sum_univ_two, smul_eq_mul, mul_one] at hai
  rw [val_pow, chartRatio3, Away.val_mk, Away.val_mk, Localization.mk_pow,
    Localization.mk_eq_mk_iff, Localization.r_iff_exists]
  refine ⟨1, ?_⟩
  simp only [Fin.prod_univ_two, OneMemClass.coe_one, one_mul, SubmonoidClass.coe_pow, pow_one]
  subst hai
  fin_cases i <;> fin_cases j <;> simp_all <;> ring

private lemma polyToChart_surjective (i : Fin 2) : Function.Surjective (polyToChart i) := by
  intro x
  have hij : i ≠ i + 1 := by fin_cases i <;> decide
  have htop := Away.adjoin_mk_prod_pow_eq_top (X_mem_degree_one i) (Fin 2) X
    adjoin_X_eq_top (fun _ ↦ 1) X_mem_degree_one
  have hx : x ∈ Algebra.adjoin (gradedPieces 0) _ := htop ▸ Algebra.mem_top
  change x ∈ (polyToChart i).range
  induction hx using Algebra.adjoin_induction with
  | mem y hy =>
    obtain ⟨a, exponent29, hai, _, rfl⟩ := hy
    rw [chartMk_monomial_eq_pow i (i + 1) hij a exponent29 hai]
    exact ⟨Polynomial.X ^ exponent29 (i + 1), by simp [polyToChart]⟩
  | algebraMap r =>
    rw [degreeZero_eq_const r]
    exact ⟨Polynomial.C ((r : MvPolynomial (Fin 2) ℚ).coeff 0), by simp [polyToChart, ratToChartRing]⟩
  | add y z _ _ hy hz => exact add_mem hy hz
  | mul y z _ _ hy hz => exact mul_mem hy hz

private noncomputable def polyEquivChart (i : Fin 2) : Polynomial ℚ ≃+* Away gradedPieces (X i) :=
  RingEquiv.ofBijective (polyToChart i) ⟨polyToChart_injective i, polyToChart_surjective i⟩

private noncomputable def chartToFunctionField2 (i : Fin 2) :
    Away gradedPieces (X i) →+* projectiveLine.functionField :=
  haveI := projective_line_charts_nonempty i
  (projectiveLine.germToFunctionField (chartOpen i)).hom.comp
    (Proj.awayToSection gradedPieces (X i)).hom

private lemma affineCoord_eq_chart : affineCoordinate = chartToFunctionField2 0 (chartRatio3 0 1) := rfl

private lemma from_spec_mem_open {X : Scheme.{0}} {U : X.Opens} (hU : IsAffineOpen U)
    (p : PrimeSpectrum Γ(X, U)) : hU.fromSpec p ∈ U := by
  rw [← SetLike.mem_coe, ← hU.range_fromSpec]
  exact ⟨p, rfl⟩

private lemma nontrivial_away {f : MvPolynomial (Fin 2) ℚ} (hf : f ≠ 0) :
    Nontrivial (Away gradedPieces f) := by
  have := IsLocalization.isDomain_localization
    (powers_le_nonZeroDivisors_of_noZeroDivisors hf)
  refine ⟨⟨0, 1, fun h ↦ ?_⟩⟩
  have h' := congrArg HomogeneousLocalization.val h
  rw [val_zero, val_one] at h'
  exact zero_ne_one h'

private lemma nonempty_basicOpen_X0X1 : Nonempty (Proj.basicOpen gradedPieces (X 0 * X 1)) := by
  have hf := SetLike.mul_mem_graded (X_mem_degree_one 0) (X_mem_degree_one 1)
  have := nontrivial_away (mul_ne_zero (X_ne_zero (R := ℚ) (0 : Fin 2)) (X_ne_zero 1))
  have hU := Proj.isAffineOpen_basicOpen gradedPieces _ hf (by norm_num)
  obtain ⟨q⟩ : Nonempty (PrimeSpectrum (Away gradedPieces (X 0 * X 1))) := inferInstance
  exact ⟨⟨_, from_spec_mem_open hU
    (PrimeSpectrum.comap (Proj.basicOpenIsoAway gradedPieces _ hf (by norm_num)).inv.hom q)⟩⟩

private lemma germ_eq_overlapMap (i : Fin 2)
    {g : MvPolynomial (Fin 2) ℚ} (hg : g ∈ gradedPieces 1) (hx : X 0 * X 1 = X i * g)
    (a : Away gradedPieces (X i)) :
    haveI := nonempty_basicOpen_X0X1
    chartToFunctionField2 i a = projectiveLine.germToFunctionField (Proj.basicOpen gradedPieces (X 0 * X 1))
      (Proj.awayToSection gradedPieces (X 0 * X 1) (awayMap gradedPieces hg hx a)) := by
  have h := congrArg (fun φ ↦ φ.hom a) (Proj.awayMap_awayToSection gradedPieces hg hx)
  simp only [CommRingCat.hom_comp, RingHom.coe_comp, Function.comp_apply,
    CommRingCat.hom_ofHom] at h
  simp only [chartToFunctionField2, RingHom.coe_comp, Function.comp_apply]
  rw [h]
  exact (TopCat.Presheaf.germ_res_apply _ _ _ _ _).symm

private lemma overlapMap_coord_mul_eq_one :
    awayMap gradedPieces (X_mem_degree_one 1) (x := X 0 * X 1) rfl (chartRatio3 0 1) *
      awayMap gradedPieces (X_mem_degree_one 0) (x := X 0 * X 1) (mul_comm _ _)
        (chartRatio3 1 0) = 1 := by
  apply val_injective
  rw [val_mul, chartRatio3, chartRatio3, awayMap_mk, awayMap_mk, Away.val_mk, Away.val_mk, val_one,
    Localization.mk_mul, ← Localization.mk_one, Localization.mk_eq_mk_iff,
    Localization.r_iff_exists]
  exact ⟨1, by simp; ring⟩

private lemma affineCoord_inv_eq_chart : affineCoordinate⁻¹ = chartToFunctionField2 1 (chartRatio3 1 0) := by
  have := nonempty_basicOpen_X0X1
  rw [affineCoord_eq_chart]
  symm
  apply eq_inv_of_mul_eq_one_right
  rw [germ_eq_overlapMap 0 (X_mem_degree_one 1) rfl,
    germ_eq_overlapMap 1 (X_mem_degree_one 0) (mul_comm _ _), ← map_mul, ← map_mul,
    overlapMap_coord_mul_eq_one, map_one, map_one]

private lemma chart_coord_eq_ratio (b : Fin 2) :
    chartToFunctionField2 b (chartRatio3 b (b + 1)) = lineCoordinates (b + 1) / lineCoordinates b := by
  fin_cases b
  · change chartToFunctionField2 0 (chartRatio3 0 1) = lineCoordinates 1 / lineCoordinates 0
    simp [lineCoordinates, affineCoord_eq_chart]
  · change chartToFunctionField2 1 (chartRatio3 1 0) = lineCoordinates 0 / lineCoordinates 1
    simp [lineCoordinates, ← affineCoord_inv_eq_chart]

theorem chart_sections_polynomial : ChartSectionsPolynomial := by
  intro b
  have := projective_line_charts_nonempty b
  let iso := Proj.basicOpenIsoAway gradedPieces (X b) (X_mem_degree_one b) one_pos
  refine ⟨iso.commRingCatIsoToRingEquiv.symm.trans (polyEquivChart b).symm, fun x hx ↦ ?_⟩
  rw [Scheme.algebraMap_germ_eq_germToFunctionField (X := projectiveLine) hx, ← chart_coord_eq_ratio]
  simp only [RingEquiv.symm_trans_apply, RingEquiv.symm_symm, polyEquivChart,
    RingEquiv.ofBijective_apply, polyToChart, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]
  rfl

end

end ArithmeticCore.V.SchemeSetting2
