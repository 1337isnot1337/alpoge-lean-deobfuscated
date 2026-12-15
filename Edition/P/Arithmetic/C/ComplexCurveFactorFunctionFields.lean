/- Reading edition
Factors the frame polynomial over ℂ and constructs a function field for each irreducible
factor, verifying the coordinate, degree, and covering conditions.
-/

import P.Arithmetic.U.UniformQuadrupleHeightReduction

noncomputable section

namespace ArithmeticCore.DiophantineExamples.Field

open Classical MvPolynomial ArithmeticCore.ValuationComplexes ArithmeticCore.PadicCubicGrowth ArithmeticCore.DiophantineExamples.ExplicitInequalities2 IntermediateField NumberField Height Module
open IsDedekindDomain GaussNorm

namespace split_frame_into_complex_charts

theorem monomial_fin_two_eq {k : Type} [Field k] (m : Fin 2 →₀ ℕ) (a : k) :
    monomial m a = C a * X 0 ^ m 0 * X 1 ^ m 1 := by
  rw [monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two, mul_assoc]

theorem degree_fin_two_eq_add (m : Fin 2 →₀ ℕ) : Finsupp.degree m = m 0 + m 1 := by
  rw [Finsupp.degree_eq_sum, Fin.sum_univ_two]

def topForm {k : Type} [Field k] (Q : MvPolynomial (Fin 2) k) : Polynomial k :=
  aeval ![1, Polynomial.X] (homogeneousComponent Q.totalDegree Q)

def chartBlowup {k : Type} [Field k] : MvPolynomial (Fin 2) k →ₐ[k] Polynomial (Polynomial k) :=
  aeval ![Polynomial.X, Polynomial.X * Polynomial.C Polynomial.X]

theorem aeval_one_X_monomial {k : Type} [Field k] (m : Fin 2 →₀ ℕ) (a : k) :
    aeval ![1, Polynomial.X] (monomial m a) = Polynomial.C a * Polynomial.X ^ m 1 := by
  rw [monomial_fin_two_eq]
  simp [Polynomial.algebraMap_eq]

theorem coeff_eq_aeval_homogeneous_component {k : Type} [Field k] (Q : MvPolynomial (Fin 2) k) (d : ℕ) :
    (chartBlowup Q).coeff d = aeval ![1, Polynomial.X] (homogeneousComponent d Q) := by
  induction Q using MvPolynomial.induction_on' with
  | monomial m a =>
    rw [homogeneousComponent_of_mem (isHomogeneous_monomial a (degree_fin_two_eq_add m))]
    have e : chartBlowup (monomial m a) =
        Polynomial.C (Polynomial.C a * Polynomial.X ^ m 1) * Polynomial.X ^ (m 0 + m 1) := by
      rw [monomial_fin_two_eq]
      simp [chartBlowup, Polynomial.algebraMap_apply, Polynomial.algebraMap_eq, Polynomial.C_mul,
        Polynomial.C_pow]
      ring
    rw [e, Polynomial.coeff_C_mul_X_pow]
    split_ifs
    · rw [aeval_one_X_monomial]
    · simp
  | add p q hp hq => rw [map_add, Polynomial.coeff_add, hp, hq, map_add, map_add]

theorem top_form_eq_coeff_total_degree {k : Type} [Field k] (Q : MvPolynomial (Fin 2) k) :
    topForm Q = (chartBlowup Q).coeff Q.totalDegree := (coeff_eq_aeval_homogeneous_component Q _).symm

theorem scaled_nat_degree_le_total_degree {k : Type} [Field k] (Q : MvPolynomial (Fin 2) k) :
    (chartBlowup Q).natDegree ≤ Q.totalDegree :=
  Polynomial.natDegree_le_iff_coeff_eq_zero.2 fun N hN => by
    rw [coeff_eq_aeval_homogeneous_component, homogeneousComponent_eq_zero _ _ hN, map_zero]

theorem aeval_one_X_nat_degree_le {k : Type} [Field k] (R : MvPolynomial (Fin 2) k) (N : ℕ)
    (h : ∀ m ∈ R.support, m 1 ≤ N) :
    (aeval ![(1 : Polynomial k), Polynomial.X] R).natDegree ≤ N := by
  conv_lhs => rw [R.as_sum]
  rw [map_sum]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun m hm => ?_
  rw [aeval_one_X_monomial]
  exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (h m hm)

theorem top_form_nat_degree_le_total_degree {k : Type} [Field k] (Q : MvPolynomial (Fin 2) k) :
    (topForm Q).natDegree ≤ Q.totalDegree := by
  refine aeval_one_X_nat_degree_le _ _ fun m hm => ?_
  rw [MvPolynomial.mem_support_iff, coeff_homogeneousComponent] at hm
  split_ifs at hm with h
  · rw [degree_fin_two_eq_add] at h
    omega
  · exact absurd rfl hm

theorem top_form_nat_degree_le_degree_of {k : Type} [Field k] (Q : MvPolynomial (Fin 2) k) :
    (topForm Q).natDegree ≤ degreeOf 1 Q := by
  refine aeval_one_X_nat_degree_le _ _ fun m hm => ?_
  rw [MvPolynomial.mem_support_iff, coeff_homogeneousComponent] at hm
  split_ifs at hm with h
  · exact monomial_le_degreeOf 1 (mem_support_iff.2 hm)
  · exact absurd rfl hm

theorem top_form_degree_and_dvd_of_mul {k : Type} [Field k] (Φ G : MvPolynomial (Fin 2) k) (hΦ : Φ ≠ 0) (hG : G ≠ 0)
    (hn : (topForm (Φ * G)).natDegree = (Φ * G).totalDegree) :
    (topForm Φ).natDegree = Φ.totalDegree ∧ topForm Φ ∣ topForm (Φ * G) := by
  have hd := totalDegree_mul_of_isDomain hΦ hG
  have h1 := top_form_nat_degree_le_total_degree Φ
  have h2 := top_form_nat_degree_le_total_degree G
  by_cases h0 : topForm (Φ * G) = 0
  · rw [h0, Polynomial.natDegree_zero] at hn
    exact ⟨by omega, h0 ▸ dvd_zero _⟩
  have hsP : (chartBlowup (Φ * G)).natDegree = (Φ * G).totalDegree :=
    le_antisymm (scaled_nat_degree_le_total_degree _) (Polynomial.le_natDegree_of_ne_zero (by rw [← top_form_eq_coeff_total_degree]; exact h0))
  have hMatrixAux2 : chartBlowup Φ ≠ 0 := fun h => h0 (by rw [top_form_eq_coeff_total_degree, map_mul, h, zero_mul, Polynomial.coeff_zero])
  have hsG : chartBlowup G ≠ 0 := fun h => h0 (by rw [top_form_eq_coeff_total_degree, map_mul, h, mul_zero, Polynomial.coeff_zero])
  have hm := Polynomial.natDegree_mul hMatrixAux2 hsG
  rw [← map_mul, hsP, hd] at hm
  have h3 := scaled_nat_degree_le_total_degree Φ
  have h4 := scaled_nat_degree_le_total_degree G
  have hRootEq3 : (chartBlowup Φ).natDegree = Φ.totalDegree := by omega
  have hGEq8 : (chartBlowup G).natDegree = G.totalDegree := by omega
  have hPhiEq : topForm Φ = (chartBlowup Φ).leadingCoeff := by rw [top_form_eq_coeff_total_degree, Polynomial.leadingCoeff, hRootEq3]
  have hGEq : topForm G = (chartBlowup G).leadingCoeff := by rw [top_form_eq_coeff_total_degree, Polynomial.leadingCoeff, hGEq8]
  have hParam3 : topForm (Φ * G) = (chartBlowup (Φ * G)).leadingCoeff := by
    rw [top_form_eq_coeff_total_degree, Polynomial.leadingCoeff, hsP]
  rw [map_mul, Polynomial.leadingCoeff_mul, ← hPhiEq, ← hGEq] at hParam3
  have hPhi : topForm Φ ≠ 0 := fun h => h0 (by rw [hParam3, h, zero_mul])
  have hGNonneg : topForm G ≠ 0 := fun h => h0 (by rw [hParam3, h, mul_zero])
  have hn' := Polynomial.natDegree_mul hPhi hGNonneg
  rw [← hParam3, hn, hd] at hn'
  exact ⟨by omega, ⟨topForm G, hParam3⟩⟩

theorem total_degree_prod_eq_sum {k : Type} [Field k] {r : ℕ} (Φ : Fin r → MvPolynomial (Fin 2) k)
    (h : ∀ j, Φ j ≠ 0) : (∏ j, Φ j).totalDegree = ∑ j, (Φ j).totalDegree := by
  have key : ∀ s : Finset (Fin r), (∏ j ∈ s, Φ j).totalDegree = ∑ j ∈ s, (Φ j).totalDegree := by
    intro s
    refine Finset.induction_on s ?_ ?_
    · simp
    · intro j s hj ih
      rw [Finset.prod_insert hj, Finset.sum_insert hj,
        totalDegree_mul_of_isDomain (h j) (Finset.prod_ne_zero_iff.2 fun i _ => h i), ih]
  exact key _

theorem one_le_total_degree_of_irreducible {k : Type} [Field k] (Φ : MvPolynomial (Fin 2) k) (hΦ : Irreducible Φ) :
    1 ≤ Φ.totalDegree := by
  by_contra h
  push Not at h
  have e := totalDegree_eq_zero_iff_eq_C.1 (by omega : Φ.totalDegree = 0)
  apply hΦ.not_isUnit
  rw [e]
  refine (isUnit_iff_ne_zero.2 fun h0 => hΦ.ne_zero ?_).map C
  rw [e, h0, map_zero]

section
variable (P : MvPolynomial (Fin 2) ℂ) [hP : Fact (Irreducible P)]

theorem span_is_prime_of_irreducible : (Ideal.span {P}).IsPrime :=
  (Ideal.span_singleton_prime hP.out.ne_zero).2
    (UniqueFactorizationMonoid.irreducible_iff_prime.1 hP.out)

attribute [local instance] span_is_prime_of_irreducible

abbrev CoordinateRing2 := MvPolynomial (Fin 2) ℂ ⧸ Ideal.span {P}
abbrev CurveFunctionField := FractionRing (CoordinateRing2 P)
abbrev ι : MvPolynomial (Fin 2) ℂ →+* CurveFunctionField P :=
  (algebraMap (CoordinateRing2 P) (CurveFunctionField P)).comp (Ideal.Quotient.mk _)

theorem exists_polynomial_fraction (g : CurveFunctionField P) : ∃ p q, ι P q ≠ 0 ∧ g = ι P p / ι P q := by
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := CoordinateRing2 P) g
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective b
  refine ⟨p, q, ?_, rfl⟩
  show algebraMap (CoordinateRing2 P) (CurveFunctionField P) (Ideal.Quotient.mk _ q) ≠ 0
  exact IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hb

omit hP in
theorem image_eq_zero_iff_dvd (p : MvPolynomial (Fin 2) ℂ) : ι P p = 0 ↔ P ∣ p := by
  rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem]
  simp only [ι, RingHom.coe_comp, Function.comp_apply]
  exact (IsFractionRing.injective (CoordinateRing2 P) (CurveFunctionField P)).eq_iff' (map_zero _)

omit hP in
theorem image_C_eq_algebra_map (c : ℂ) : ι P (C c) = algebraMap ℂ (CurveFunctionField P) c := by
  rw [IsScalarTower.algebraMap_apply ℂ (CoordinateRing2 P) (CurveFunctionField P)]
  rfl

theorem adjoin_coordinates_eq_top : ℂ⟮ι P (X 0), ι P (X 1)⟯ = ⊤ := by
  have h : ∀ p, ι P p ∈ ℂ⟮ι P (X 0), ι P (X 1)⟯ := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C c => rw [image_C_eq_algebra_map]; exact IntermediateField.algebraMap_mem _ _
    | add p q hp hq => rw [map_add]; exact add_mem hp hq
    | mul_X p i hp =>
      rw [map_mul]
      refine mul_mem hp (IntermediateField.subset_adjoin ℂ _ ?_)
      fin_cases i <;> simp
  refine eq_top_iff.2 fun g _ => ?_
  obtain ⟨p, q, -, rfl⟩ := exists_polynomial_fraction P g
  exact div_mem (h p) (h q)

theorem finite_dimensional_over_first_coord (ht : Transcendental ℂ (ι P (X 0))) : FiniteDimensional ℂ⟮ι P (X 0)⟯ (CurveFunctionField P) := by
  set x := ι P (X 0) with hx
  set y := ι P (X 1) with hy
  let σ : Fin 2 ≃ Fin 2 := Equiv.swap 0 1
  let φ : MvPolynomial (Fin 1) ℂ →ₐ[ℂ] ℂ⟮x⟯ := aeval fun _ => AdjoinSimple.gen ℂ x
  have hTagSpec : Transcendental ℂ (AdjoinSimple.gen ℂ x) := by
    rw [← transcendental_algebraMap_iff (algebraMap ℂ⟮x⟯ (CurveFunctionField P)).injective,
      AdjoinSimple.algebraMap_gen]
    exact ht
  have hφ : Function.Injective φ :=
    (algebraicIndependent_unique_type_iff (x := fun _ : Fin 1 => AdjoinSimple.gen ℂ x)).2 hTagSpec
  let pairedRowProduct : MvPolynomial (Fin 2) ℂ →ₐ[ℂ] CurveFunctionField P :=
    ((Polynomial.aeval y).restrictScalars ℂ).comp ((Polynomial.mapAlgHom φ).comp
      ((finSuccEquiv ℂ 1).toAlgHom.comp (rename σ)))
  have hOneLeF : (pairedRowProduct : MvPolynomial (Fin 2) ℂ →+* CurveFunctionField P) = ι P := by
    apply MvPolynomial.ringHom_ext
    · intro a
      rw [show (C a : MvPolynomial (Fin 2) ℂ) = algebraMap ℂ _ a from rfl]
      simp only [RingHom.coe_coe, AlgHom.commutes]
      exact (image_C_eq_algebra_map P a).symm
    · intro i
      fin_cases i
      · simp only [pairedRowProduct, σ, RingHom.coe_coe, AlgHom.comp_apply, AlgHom.restrictScalars_apply,
          rename_X]
        have e : (Equiv.swap (0 : Fin 2) 1) 0 = Fin.succ (0 : Fin 1) := by decide
        erw [e, finSuccEquiv_X_succ]
        simp [φ]
        rfl
      · simp only [pairedRowProduct, σ, RingHom.coe_coe, AlgHom.comp_apply, AlgHom.restrictScalars_apply,
          rename_X]
        have e : (Equiv.swap (0 : Fin 2) 1) 1 = 0 := by decide
        erw [e, finSuccEquiv_X_zero]
        simp
        rfl
  let Q : Polynomial ℂ⟮x⟯ := Polynomial.map φ.toRingHom (finSuccEquiv ℂ 1 (rename σ P))
  have hQ : Q ≠ 0 := by
    intro h0
    have hP0 : finSuccEquiv ℂ 1 (rename σ P) = 0 :=
      Polynomial.map_injective _ hφ (by rw [Polynomial.map_zero]; exact h0)
    have : P = 0 := rename_injective σ σ.injective
      ((finSuccEquiv ℂ 1).injective (by rw [hP0, map_zero, map_zero]))
    exact hP.out.ne_zero this
  have halg : IsAlgebraic ℂ⟮x⟯ y := by
    refine ⟨Q, hQ, ?_⟩
    have h1 : pairedRowProduct P = ι P P := by rw [← hOneLeF]; rfl
    have h2 : ι P P = 0 := (image_eq_zero_iff_dvd P P).2 dvd_rfl
    rw [← h2, ← h1]
    rfl
  have htop : ℂ⟮x⟯⟮y⟯ = ⊤ := by
    apply restrictScalars_injective ℂ
    rw [adjoin_simple_adjoin_simple, restrictScalars_top]
    exact adjoin_coordinates_eq_top P
  have hfin : FiniteDimensional ℂ⟮x⟯ ℂ⟮x⟯⟮y⟯ := adjoin.finiteDimensional halg.isIntegral
  rw [htop] at hfin
  exact (topEquiv (F := ℂ⟮x⟯) (E := CurveFunctionField P)).toLinearEquiv.finiteDimensional

omit hP in
theorem aeval_coordinates_eq_image (p : MvPolynomial (Fin 2) ℂ) : aeval ![ι P (X 0), ι P (X 1)] p = ι P p := by
  have : (aeval ![ι P (X 0), ι P (X 1)] : MvPolynomial (Fin 2) ℂ →ₐ[ℂ] CurveFunctionField P).toRingHom = ι P := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp [image_C_eq_algebra_map]
    · intro i
      fin_cases i <;> simp
  exact congrArg (fun φ : MvPolynomial (Fin 2) ℂ →+* CurveFunctionField P => φ p) this

theorem algebraic_mem_range_algebraMap (z : CurveFunctionField P) (hz : IsAlgebraic ℂ z) : ∃ c : ℂ, algebraMap ℂ (CurveFunctionField P) c = z := by
  have hi : IsIntegral ℂ z := hz.isIntegral
  have h1 : (minpoly ℂ z).natDegree = 1 :=
    Polynomial.natDegree_eq_of_degree_eq_some
      (IsAlgClosed.degree_eq_one_of_irreducible ℂ (minpoly.irreducible hi))
  exact minpoly.natDegree_eq_one_iff.1 h1

theorem degree_of_second_aeval_first_eq_zero (p : Polynomial ℂ) :
    degreeOf 1 (Polynomial.aeval (X 0 : MvPolynomial (Fin 2) ℂ) p) = 0 := by
  apply Nat.eq_zero_of_le_zero
  rw [degreeOf_le_iff]
  intro m hm
  rw [Polynomial.aeval_eq_sum_range] at hm
  obtain ⟨i, -, hi⟩ := Finset.mem_biUnion.1 (support_sum hm)
  have hsub : (p.coeff i • (X 0 : MvPolynomial (Fin 2) ℂ) ^ i).support ⊆
      {Finsupp.single 0 i} := by
    rw [smul_eq_C_mul, C_mul_X_pow_eq_monomial]
    exact support_monomial_subset
  rw [Finset.mem_singleton.1 (hsub hi), Finsupp.single_apply]
  simp

theorem first_coordinate_transcendental (hn : (topForm P).natDegree = P.totalDegree) (hpos : 1 ≤ P.totalDegree) :
    Transcendental ℂ (ι P (X 0)) := by
  rw [transcendental_iff]
  intro p hp
  by_contra hp0
  have e0 := Polynomial.aeval_algHom_apply (aeval ![ι P (X 0), ι P (X 1)])
    (X 0 : MvPolynomial (Fin 2) ℂ) p
  simp only [aeval_X, Matrix.cons_val_zero] at e0
  rw [e0, aeval_coordinates_eq_image, image_eq_zero_iff_dvd] at hp
  obtain ⟨G, hG⟩ := hp
  have hQ : Polynomial.aeval (X 0 : MvPolynomial (Fin 2) ℂ) p ≠ 0 :=
    fun h => hp0 ((transcendental_iff.1 (transcendental_X ℂ (0 : Fin 2))) p h)
  have hGNonneg : G ≠ 0 := by rintro rfl; rw [mul_zero] at hG; exact hQ hG
  have hd := degreeOf_mul_eq (n := (1 : Fin 2)) hP.out.ne_zero hGNonneg
  rw [← hG, degree_of_second_aeval_first_eq_zero] at hd
  have := top_form_nat_degree_le_degree_of P
  omega

end

theorem total_degree_map_of_injective {R S : Type} [CommRing R] [CommRing S] {φ : R →+* S} (Q : MvPolynomial (Fin 2) R)
    (hφ : Function.Injective φ) : (map φ Q).totalDegree = Q.totalDegree := by
  simp only [totalDegree, support_map_of_injective _ hφ]

theorem homogeneous_component_map2 {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) (Q : MvPolynomial (Fin 2) R)
    (d : ℕ) : homogeneousComponent d (map φ Q) = map φ (homogeneousComponent d Q) := by
  ext m
  simp only [coeff_homogeneousComponent, coeff_map]
  split_ifs <;> simp

theorem complex_top_form_eq_map_rat_top (Ψ : MvPolynomial (Fin 2) ℤ) :
    topForm (map (Int.castRingHom ℂ) Ψ) = (top Ψ).map (algebraMap ℚ ℂ) := by
  have hinj : Function.Injective (Int.castRingHom ℂ) := Int.cast_injective
  rw [topForm, total_degree_map_of_injective _ hinj, homogeneous_component_map2, top]
  set pairedRowProduct : MvPolynomial (Fin 2) ℤ →+* Polynomial ℂ := (Polynomial.mapRingHom (algebraMap ℚ ℂ)).comp
    (aeval ![(1 : Polynomial ℚ), Polynomial.X]).toRingHom with hOneLeF
  set BinaryField : MvPolynomial (Fin 2) ℤ →+* Polynomial ℂ :=
    (aeval ![(1 : Polynomial ℂ), Polynomial.X]).toRingHom.comp (map (Int.castRingHom ℂ)) with hNormSq
  have h : pairedRowProduct = BinaryField := by
    apply MvPolynomial.ringHom_ext
    · intro a
      exact RingHom.congr_fun (RingHom.ext_int (pairedRowProduct.comp C) (BinaryField.comp C)) a
    · intro i
      fin_cases i <;> simp [pairedRowProduct, BinaryField]
  exact (congrArg (fun g => g (homogeneousComponent Ψ.totalDegree Ψ)) h).symm

def linearForm7 (K : Type) [Field K] (a b c : ℤ) : MvPolynomial (Fin 2) K :=
  C (a : K) + C (b : K) * X 0 + C (c : K) * X 1

theorem affine_form_total_degree_le_one {K : Type} [Field K] (a b c : ℤ) : (linearForm7 K a b c).totalDegree ≤ 1 := by
  unfold linearForm7
  refine (totalDegree_add _ _).trans (max_le ((totalDegree_add _ _).trans (max_le ?_ ?_)) ?_)
  · exact (totalDegree_C _).le.trans zero_le_one
  · exact (totalDegree_mul _ _).trans (le_of_eq (by rw [totalDegree_C, totalDegree_X, zero_add]))
  · exact (totalDegree_mul _ _).trans (le_of_eq (by rw [totalDegree_C, totalDegree_X, zero_add]))

theorem linear_coeffs_zero_of_affine_const {K : Type} [Field K] [CharZero K] (a b c : ℤ) (r : K) (h : linearForm7 K a b c = C r) :
    b = 0 ∧ c = 0 := by
  have e1 := congrArg (eval ![(0 : K), 0]) h
  have e2 := congrArg (eval ![(1 : K), 0]) h
  have e3 := congrArg (eval ![(0 : K), 1]) h
  simp only [linearForm7, map_add, map_mul, eval_C, eval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
    mul_zero, mul_one, add_zero] at e1 e2 e3
  constructor
  · exact_mod_cast (show (b : K) = 0 by linear_combination e2 - e1)
  · exact_mod_cast (show (c : K) = 0 by linear_combination e3 - e1)

theorem aeval_rat_affine_form {F : Type} [Field F] [CharZero F] (x y : F) (a b c : ℤ) :
    aeval ![x, y] (linearForm7 ℚ a b c) = (a : F) + b * x + c * y := by
  simp [linearForm7]

theorem map_rat_affine_form_complex (a b c : ℤ) : map (algebraMap ℚ ℂ) (linearForm7 ℚ a b c) = linearForm7 ℂ a b c := by
  simp [linearForm7]

theorem map_int_rat_complex2 (Ψ : MvPolynomial (Fin 2) ℤ) :
    map (algebraMap ℚ ℂ) (map (Int.castRingHom ℚ) Ψ) = map (Int.castRingHom ℂ) Ψ := by
  rw [MvPolynomial.map_map]
  congr 1

theorem aeval_map_rat_to_complex (R : MvPolynomial (Fin 2) ℚ) (u v : Polynomial ℚ) :
    aeval ![u.map (algebraMap ℚ ℂ), v.map (algebraMap ℚ ℂ)] (map (algebraMap ℚ ℂ) R) =
      (aeval ![u, v] R).map (algebraMap ℚ ℂ) := by
  set pairedRowProduct : MvPolynomial (Fin 2) ℚ →+* Polynomial ℂ :=
    (aeval ![u.map (algebraMap ℚ ℂ), v.map (algebraMap ℚ ℂ)]).toRingHom.comp
      (map (algebraMap ℚ ℂ)) with hOneLeF
  set BinaryField : MvPolynomial (Fin 2) ℚ →+* Polynomial ℂ :=
    (Polynomial.mapRingHom (algebraMap ℚ ℂ)).comp (aeval ![u, v]).toRingHom with hNormSq
  have h : pairedRowProduct = BinaryField := by
    apply MvPolynomial.ringHom_ext
    · intro r
      exact RingHom.congr_fun (RingHom.ext_rat (pairedRowProduct.comp C) (BinaryField.comp C)) r
    · intro i
      fin_cases i <;> simp [pairedRowProduct, BinaryField]
  exact congrArg (fun g => g R) h

theorem dvd_of_aeval_zero_mod_coordinates {K : Type} [Field K] (ℓ P : MvPolynomial (Fin 2) K) (u v : Polynomial K)
    (j : Polynomial K →ₐ[K] MvPolynomial (Fin 2) K) (h0 : ℓ ∣ X 0 - j u) (h1 : ℓ ∣ X 1 - j v)
    (hP : aeval ![u, v] P = 0) : ℓ ∣ P := by
  rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem]
  have key : (Ideal.Quotient.mkₐ K (Ideal.span {ℓ})) =
      ((Ideal.Quotient.mkₐ K (Ideal.span {ℓ})).comp j).comp (aeval ![u, v]) := by
    apply MvPolynomial.algHom_ext
    intro i
    fin_cases i
    · simp only [AlgHom.comp_apply, aeval_X, Ideal.Quotient.mkₐ_eq_mk]
      rw [Ideal.Quotient.eq, Ideal.mem_span_singleton]
      exact h0
    · simp only [AlgHom.comp_apply, aeval_X, Ideal.Quotient.mkₐ_eq_mk]
      rw [Ideal.Quotient.eq, Ideal.mem_span_singleton]
      exact h1
  have := congrArg (fun φ => φ P) key
  simp only [AlgHom.comp_apply, hP, map_zero, Ideal.Quotient.mkₐ_eq_mk] at this
  exact this

theorem exists_linear_parametrization (a b c : ℤ) (hbc : ¬ (b = 0 ∧ c = 0)) :
    ∃ (u v : Polynomial ℚ) (j : Polynomial ℚ →ₐ[ℚ] MvPolynomial (Fin 2) ℚ),
      linearForm7 ℚ a b c ∣ X 0 - j u ∧ linearForm7 ℚ a b c ∣ X 1 - j v ∧ aeval ![u, v] (linearForm7 ℚ a b c) = 0 := by
  by_cases hc : c = 0
  · subst hc
    have hb : b ≠ 0 := fun h => hbc ⟨h, rfl⟩
    have hb' : (b : ℚ) ≠ 0 := by exact_mod_cast hb
    have e1 : C (b : ℚ) * C (b : ℚ)⁻¹ = (1 : MvPolynomial (Fin 2) ℚ) := by
      rw [← map_mul, mul_inv_cancel₀ hb', map_one]
    have e2 : Polynomial.C (b : ℚ) * Polynomial.C (b : ℚ)⁻¹ = 1 := by
      rw [← map_mul, mul_inv_cancel₀ hb', map_one]
    refine ⟨Polynomial.C (-(a : ℚ) / b), Polynomial.X, Polynomial.aeval (X 1), ⟨C (b : ℚ)⁻¹, ?_⟩,
      ⟨0, by simp⟩, ?_⟩
    · simp only [linearForm7, Polynomial.aeval_C, MvPolynomial.algebraMap_eq, div_eq_mul_inv, map_mul,
        map_neg, Int.cast_zero, map_zero, zero_mul, add_zero]
      linear_combination (-(X 0 : MvPolynomial (Fin 2) ℚ)) * e1
    · simp only [linearForm7, map_add, map_mul, aeval_C, aeval_X, Matrix.cons_val_zero,
        Polynomial.algebraMap_eq, div_eq_mul_inv, Int.cast_zero, map_zero, zero_mul, add_zero,
        map_neg]
      linear_combination (-(Polynomial.C (a : ℚ))) * e2
  · have hc' : (c : ℚ) ≠ 0 := by exact_mod_cast hc
    have e1 : C (c : ℚ) * C (c : ℚ)⁻¹ = (1 : MvPolynomial (Fin 2) ℚ) := by
      rw [← map_mul, mul_inv_cancel₀ hc', map_one]
    have e2 : Polynomial.C (c : ℚ) * Polynomial.C (c : ℚ)⁻¹ = 1 := by
      rw [← map_mul, mul_inv_cancel₀ hc', map_one]
    refine ⟨Polynomial.X, Polynomial.C (-(a : ℚ) / c) + Polynomial.C (-(b : ℚ) / c) * Polynomial.X,
      Polynomial.aeval (X 0), ⟨0, by simp⟩, ⟨C (c : ℚ)⁻¹, ?_⟩, ?_⟩
    · simp only [linearForm7, map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_X,
        MvPolynomial.algebraMap_eq, div_eq_mul_inv, map_neg]
      linear_combination (-(X 1 : MvPolynomial (Fin 2) ℚ)) * e1
    · simp only [linearForm7, map_add, map_mul, aeval_C, aeval_X, Matrix.cons_val_zero,
        Matrix.cons_val_one, Polynomial.algebraMap_eq, div_eq_mul_inv, map_neg]
      linear_combination (-(Polynomial.C (a : ℚ) + Polynomial.C (b : ℚ) * Polynomial.X)) * e2

theorem factor_not_dvd_nonvanishing_form {F : Type} [Field F] [CharZero F] (Ψ : MvPolynomial (Fin 2) ℤ)
    (hirr : Irreducible (map (Int.castRingHom ℚ) Ψ)) (x y : F) (hPoint4 : aeval ![x, y] Ψ = 0)
    (Φ : MvPolynomial (Fin 2) ℂ) (hΦ : ¬ IsUnit Φ) (hdvd : Φ ∣ map (Int.castRingHom ℂ) Ψ)
    (a b c : ℤ) (hWitness : (a : F) + b * x + c * y ≠ 0) : ¬ Φ ∣ linearForm7 ℂ a b c := by
  intro hl
  by_cases hbc : b = 0 ∧ c = 0
  · obtain ⟨rfl, rfl⟩ := hbc
    have ha : (a : ℂ) ≠ 0 := by
      intro h
      apply hWitness
      have : a = 0 := by exact_mod_cast h
      simp [this]
    apply hΦ
    refine isUnit_of_dvd_unit hl ?_
    have e : linearForm7 ℂ a 0 0 = C (a : ℂ) := by simp [linearForm7]
    rw [e]
    exact (isUnit_iff_ne_zero.2 ha).map C
  have hLowerBound : linearForm7 ℂ a b c ≠ 0 := fun h0 => hbc (linear_coeffs_zero_of_affine_const (K := ℂ) a b c 0 (by rw [h0, map_zero]))
  obtain ⟨G', hG'⟩ := hl
  have hPhi : Φ ≠ 0 := by rintro rfl; rw [zero_mul] at hG'; exact hLowerBound hG'
  have hGPrimeNonneg : G' ≠ 0 := by rintro rfl; rw [mul_zero] at hG'; exact hLowerBound hG'
  have hd := totalDegree_mul_of_isDomain hPhi hGPrimeNonneg
  rw [← hG'] at hd
  have hBasicBound := affine_form_total_degree_le_one (K := ℂ) a b c
  have hpos : 1 ≤ Φ.totalDegree := by
    by_contra h
    push Not at h
    have e := totalDegree_eq_zero_iff_eq_C.1 (by omega : Φ.totalDegree = 0)
    apply hΦ
    rw [e]
    refine (isUnit_iff_ne_zero.2 fun h0 => hPhi ?_).map C
    rw [e, h0, map_zero]
  obtain ⟨g, hG2⟩ : ∃ g, G' = C g := ⟨_, totalDegree_eq_zero_iff_eq_C.1 (by omega)⟩
  have hg : g ≠ 0 := by rintro rfl; apply hGPrimeNonneg; rw [hG2, map_zero]
  have hLogP2 : linearForm7 ℂ a b c ∣ map (Int.castRingHom ℂ) Ψ := by
    refine dvd_trans ⟨C g⁻¹, ?_⟩ hdvd
    rw [hG', hG2, mul_assoc, ← map_mul, mul_inv_cancel₀ hg, map_one, mul_one]
  obtain ⟨u, v, j, h0, h1, hℓ⟩ := exists_linear_parametrization a b c hbc
  have hρ : aeval ![u.map (algebraMap ℚ ℂ), v.map (algebraMap ℚ ℂ)]
      (map (Int.castRingHom ℂ) Ψ) = 0 := by
    obtain ⟨H, hH⟩ := hLogP2
    rw [hH, map_mul, ← map_rat_affine_form_complex, aeval_map_rat_to_complex, hℓ, Polynomial.map_zero, zero_mul]
  rw [← map_int_rat_complex2, aeval_map_rat_to_complex] at hρ
  have hRhoBound2 : aeval ![u, v] (map (Int.castRingHom ℚ) Ψ) = 0 :=
    Polynomial.map_injective (algebraMap ℚ ℂ) (algebraMap ℚ ℂ).injective
      (by rw [hρ, Polynomial.map_zero])
  obtain ⟨H, hH⟩ := dvd_of_aeval_zero_mod_coordinates _ _ u v j h0 h1 hRhoBound2
  rcases hirr.isUnit_or_isUnit hH with hu | hu
  · obtain ⟨r, -, hr⟩ := isUnit_iff_eq_C_of_isReduced.1 hu
    exact hbc (linear_coeffs_zero_of_affine_const a b c r hr)
  · obtain ⟨r, hr0, hr⟩ := isUnit_iff_eq_C_of_isReduced.1 hu
    apply hWitness
    have e := congrArg (aeval ![x, y]) hH
    rw [← algebraMap_int_eq, aeval_map_algebraMap, hPoint4, map_mul, hr, aeval_C, aeval_rat_affine_form] at e
    have hr' : algebraMap ℚ F r ≠ 0 := (map_ne_zero _).2 hr0.ne_zero
    exact (mul_eq_zero.1 e.symm).resolve_right hr'

theorem cover_of_left_factor {c : Fin 4 → Fin 3 → ℤ} {f : Polynomial ℤ} {Φ G P : MvPolynomial (Fin 2) ℂ}
    (h : SingularRootsCondition c f P) (hP : Φ * G = P) : SingularRootsCondition c f Φ := by
  intro x y h0 h1
  subst hP
  apply h x y (by rw [map_mul, h0, zero_mul])
  rcases h1 with h1 | h1
  · left
    rw [Derivation.leibniz, map_add, smul_eq_mul, smul_eq_mul, map_mul, map_mul, h0, h1]
    ring
  · exact Or.inr h1

theorem exists_irreducible_list_prod {R : Type} [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R] (P : R)
    (h0 : P ≠ 0) (h1 : ¬ IsUnit P) : ∃ l : List R, l.prod = P ∧ ∀ q ∈ l, Irreducible q := by
  obtain ⟨u, hu⟩ := UniqueFactorizationMonoid.factors_prod h0
  have hNonzero : UniqueFactorizationMonoid.factors P ≠ 0 := by
    intro h
    apply h1
    rw [h, Multiset.prod_zero, one_mul] at hu
    rw [← hu]
    exact u.isUnit
  obtain ⟨a, ha⟩ := Multiset.exists_mem_of_ne_zero hNonzero
  obtain ⟨t, ht⟩ := Multiset.exists_cons_of_mem ha
  have hirr : ∀ q ∈ UniqueFactorizationMonoid.factors P, Irreducible q :=
    fun q hq => UniqueFactorizationMonoid.irreducible_of_factor q hq
  refine ⟨(a * u) :: t.toList, ?_, ?_⟩
  · rw [List.prod_cons, Multiset.prod_toList, ← hu, ht, Multiset.prod_cons]
    ring
  · intro q hq
    rcases List.mem_cons.1 hq with rfl | hq
    · exact Associated.irreducible ⟨u, rfl⟩ (hirr a ha)
    · exact hirr q (by rw [ht]; exact Multiset.mem_cons_of_mem (Multiset.mem_toList.1 hq))

attribute [local instance] span_is_prime_of_irreducible

theorem exists_chart_of_irreducible_factor {F : Type} [Field F] [NumberField F] {n : ℕ} {Ψ : MvPolynomial (Fin 2) ℤ}
    {c : Fin 4 → Fin 3 → ℤ} {s : Fin 4 → F} {b x y : F} (hF : Frame n Ψ c s b x y)
    {f : Polynomial ℤ} (hf : IsBoundedSeparablePolynomial n f) (hcov : SingularRootsCondition c f (map (Int.castRingHom ℂ) Ψ))
    (hP0 : map (Int.castRingHom ℂ) Ψ ≠ 0) {Φ G : MvPolynomial (Fin 2) ℂ} (hΦ : Irreducible Φ)
    (hG : Φ * G = map (Int.castRingHom ℂ) Ψ) :
    ∃ (L : Type) (_ : Field L) (_ : Algebra ℂ L) (x y : L), IsPlaneCurveModel n c f Φ L x y := by
  have : Fact (Irreducible Φ) := ⟨hΦ⟩
  have hPhi := hΦ.ne_zero
  have hGNonneg : G ≠ 0 := by rintro rfl; rw [mul_zero] at hG; exact hP0 hG.symm
  have hinj : Function.Injective (Int.castRingHom ℂ) := Int.cast_injective
  have hLogBound : (topForm (Φ * G)).natDegree = (Φ * G).totalDegree := by
    rw [hG, complex_top_form_eq_map_rat_top, Polynomial.natDegree_map, total_degree_map_of_injective _ hinj]
    exact hF.inf.1
  obtain ⟨hNormBound13, hdvd⟩ := top_form_degree_and_dvd_of_mul Φ G hPhi hGNonneg hLogBound
  rw [hG, complex_top_form_eq_map_rat_top] at hdvd
  have hpos := one_le_total_degree_of_irreducible Φ hΦ
  have hTotalDegreeLe3 : Φ.totalDegree ≤ n := by
    have h1 := totalDegree_mul_of_isDomain hPhi hGNonneg
    rw [hG, total_degree_map_of_injective _ hinj] at h1
    have h2 := hF.size.1.1
    omega
  have hStepError := first_coordinate_transcendental Φ hNormBound13 hpos
  refine ⟨CurveFunctionField Φ, inferInstance, inferInstance, ι Φ (X 0), ι Φ (X 1),
    ⟨⟨hΦ, hTotalDegreeLe3⟩, ?_, hF.jet_block_map_eq_top, ⟨hf, cover_of_left_factor hcov hG⟩, ?_⟩⟩
  · intro t ht
    rw [ht]
    refine ⟨hNormBound13, (hF.inf.2.1.map (f := algebraMap ℚ ℂ)).of_dvd hdvd, fun i => ?_⟩
    have h3 := (hF.inf.2.2 i).map (Polynomial.mapRingHom (algebraMap ℚ ℂ))
    rw [Polynomial.coe_mapRingHom] at h3
    have h4 := h3.of_isCoprime_of_dvd_left hdvd
    convert h4 using 2 <;> simp [ratio_scalar_descends, topForm]
  · have hι : ∀ a b' c' : ℤ, ι Φ (linearForm7 ℂ a b' c') =
        (a : CurveFunctionField Φ) * 1 + b' * ι Φ (X 0) + c' * ι Φ (X 1) := by
      intro a b' c'
      simp [linearForm7]
    have hWitness : ∀ a b' c' : ℤ, (a : F) + b' * x + c' * y ≠ 0 →
        (a : CurveFunctionField Φ) * 1 + b' * ι Φ (X 0) + c' * ι Φ (X 1) ≠ 0 := by
      intro a b' c' h h0
      rw [← hι, image_eq_zero_iff_dvd] at h0
      exact factor_not_dvd_nonvanishing_form Ψ hF.exists_torsion_mul_eval_ne_zero x y hF.point.2.2 Φ hΦ.not_isUnit ⟨G, hG.symm⟩ a b' c' h h0
    refine ⟨⟨⟨_, hStepError, finite_dimensional_over_first_coord Φ hStepError⟩, algebraic_mem_range_algebraMap Φ⟩, hStepError, adjoin_coordinates_eq_top Φ,
      by rw [aeval_coordinates_eq_image, (image_eq_zero_iff_dvd Φ Φ).2 dvd_rfl], ?_, fun i => ?_, fun i j hij => ?_⟩
    · have e : ∀ j, (∑ i, (c i j : CurveFunctionField Φ)) = 0 := fun j => by
        rw [← Int.cast_sum, hF.sum j, Int.cast_zero]
      simp only [ratio_scalar_descends, Finset.sum_add_distrib, ← Finset.sum_mul, e, zero_mul, add_zero]
    · refine hWitness _ _ _ fun h => hF.point.1.2.1 i ?_
      rw [hF.point.2.1 i]
      simp only [ratio_scalar_descends, mul_one]
      rw [h, mul_zero]
    · have h4 := hWitness (c i 0 + c j 0) (c i 1 + c j 1) (c i 2 + c j 2) (fun h => by
        apply hF.point.1.2.2 i j hij
        rw [hF.point.2.1 i, hF.point.2.1 j]
        simp only [ratio_scalar_descends]
        push_cast at h
        linear_combination b * h)
      intro h5
      apply h4
      simp only [ratio_scalar_descends] at h5
      push_cast
      linear_combination h5

end split_frame_into_complex_charts

theorem split_frame_into_complex_charts : ExistsComplexCurveModel := by
  intro F _ _ n Ψ c s b x y hF f hf hcov
  have hMapInj : Function.Injective (Int.castRingHom ℂ) := Int.cast_injective
  have hAtZero2 : Ψ ≠ 0 := by
    rintro rfl
    exact hF.exists_torsion_mul_eval_ne_zero.ne_zero (map_zero _)
  have hP0 : map (Int.castRingHom ℂ) Ψ ≠ 0 := by
    intro h
    exact hAtZero2 (map_injective _ hMapInj (by rw [h, map_zero]))
  have hPolyBound3 : (map (Int.castRingHom ℂ) Ψ).totalDegree = Ψ.totalDegree :=
    split_frame_into_complex_charts.total_degree_map_of_injective _ hMapInj
  have hpos : 1 ≤ Ψ.totalDegree := by
    have := split_frame_into_complex_charts.one_le_total_degree_of_irreducible _ hF.exists_torsion_mul_eval_ne_zero
    rwa [split_frame_into_complex_charts.total_degree_map_of_injective _ Int.cast_injective] at this
  have hMapNotUnit : ¬ IsUnit (map (Int.castRingHom ℂ) Ψ) := by
    intro hu
    obtain ⟨r, -, hr⟩ := isUnit_iff_eq_C_of_isReduced.1 hu
    have : (map (Int.castRingHom ℂ) Ψ).totalDegree = 0 := by rw [hr, totalDegree_C]
    omega
  obtain ⟨l, hFactorMem7, hFactorSpec5⟩ := split_frame_into_complex_charts.exists_irreducible_list_prod _ hP0 hMapNotUnit
  have hProdBound : ∏ j : Fin l.length, l.get j = map (Int.castRingHom ℂ) Ψ := by
    rw [← Fin.prod_ofFn, List.ofFn_get, hFactorMem7]
  have hmem : ∀ j : Fin l.length, Irreducible (l.get j) := fun j => hFactorSpec5 _ (List.get_mem l j)
  refine ⟨l.length, ?_, fun j => l.get j, hProdBound, fun j => ?_⟩
  · have hsum := split_frame_into_complex_charts.total_degree_prod_eq_sum (fun j => l.get j) fun j => (hmem j).ne_zero
    rw [hProdBound, hPolyBound3] at hsum
    calc l.length = ∑ _j : Fin l.length, 1 := by simp
      _ ≤ ∑ j : Fin l.length, (l.get j).totalDegree :=
        Finset.sum_le_sum fun j _ => split_frame_into_complex_charts.one_le_total_degree_of_irreducible _ (hmem j)
      _ = Ψ.totalDegree := hsum.symm
      _ ≤ n := hF.size.1.1
  · obtain ⟨G, hG⟩ := Finset.dvd_prod_of_mem (fun j => l.get j) (Finset.mem_univ j)
    rw [hProdBound] at hG
    exact split_frame_into_complex_charts.exists_chart_of_irreducible_factor hF hf hcov hP0 (hmem j) hG.symm

end ArithmeticCore.DiophantineExamples.Field
