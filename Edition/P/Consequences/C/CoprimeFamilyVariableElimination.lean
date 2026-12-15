/- Reading edition
Shows that a rationally coprime family of integer polynomials admits an integral linear
combination equal to a nonzero polynomial independent of the first variable.
-/

module

public import P.Consequences.M.MultivariateSquareSieveReductions

public section

noncomputable section

namespace ArithmeticResults.PolynomialSieveBounds

open Polynomial

private theorem exists_common_factor_of_span_ne_top {A K : Type*} [CommRing A] [IsDomain A]
    [IsGCDMonoid A] [Field K] [Algebra A K] [IsFractionRing A K] {s : ℕ} (f : Fin s → A[X])
    (hf : ∃ i, f i ≠ 0)
    (hSpanNeTop : Ideal.span (Set.range fun i => (f i).map (algebraMap A K)) ≠ ⊤) :
    ∃ p : A[X], 0 < p.natDegree ∧ ∀ i, p ∣ f i := by
  have := Classical.arbitrary (NormalizedGCDMonoid A)
  have hinj : Function.Injective (algebraMap A K) := IsFractionRing.injective A K
  set I := Ideal.span (Set.range fun i => (f i).map (algebraMap A K)) with hI
  set h := Submodule.IsPrincipal.generator I
  have hgen : I = Ideal.span {h} := (Ideal.span_singleton_generator I).symm
  have hdvd : ∀ i, h ∣ (f i).map (algebraMap A K) := fun i => by
    rw [← Ideal.mem_span_singleton, ← hgen]
    exact Ideal.subset_span ⟨i, rfl⟩
  obtain ⟨i₀, hi₀⟩ := hf
  have hHNeZero : h ≠ 0 := by
    intro h0
    apply hi₀
    have h1 := hdvd i₀
    rw [h0, zero_dvd_iff] at h1
    exact (Polynomial.map_eq_zero_iff hinj).mp h1
  have hNotUnit : ¬ IsUnit h := fun hu => hSpanNeTop (by rw [hgen, Ideal.span_singleton_eq_top.mpr hu])
  have hDegPos : 0 < h.natDegree :=
    natDegree_pos_iff_degree_pos.mpr (degree_pos_of_ne_zero_of_nonunit hHNeZero hNotUnit)
  obtain ⟨b, hb, hNormSpec⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors A) h
  rw [Algebra.smul_def, Polynomial.algebraMap_apply] at hNormSpec
  have hbNe : algebraMap A K b ≠ 0 := (map_ne_zero_iff _ hinj).mpr (nonZeroDivisors.ne_zero hb)
  set p₀ := IsLocalization.integerNormalization (nonZeroDivisors A) h
  refine ⟨p₀.primPart, ?_, fun i => ?_⟩
  · rw [natDegree_primPart, ← natDegree_map_eq_of_injective hinj, hNormSpec, natDegree_C_mul hbNe]
    exact hDegPos
  · apply (isPrimitive_primPart p₀).dvd_of_fraction_map_dvd_fraction_map (K := K)
    refine (Polynomial.map_dvd _ (primPart_dvd p₀)).trans ?_
    rw [hNormSpec]
    exact (isUnit_C.mpr (isUnit_iff_ne_zero.mpr hbNe)).mul_left_dvd.mpr (hdvd i)

private theorem fin_succ_equiv_rename_succ7 {n : ℕ} (r : MvPolynomial (Fin n) ℤ) :
    MvPolynomial.finSuccEquiv ℤ n (MvPolynomial.rename Fin.succ r) = Polynomial.C r := by
  induction r using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p j hp => simp [hp, MvPolynomial.finSuccEquiv_X_succ]

theorem coprime_family_elimination : CoprimeFamilyElimination := by
  intro n s G hG
  classical
  set φ := MvPolynomial.finSuccEquiv ℤ n with hφ
  have hExistsNe : ∃ i, G i ≠ 0 := by
    by_contra hAllZero7
    push Not at hAllZero7
    exact not_isUnit_zero (hG 0 fun i => by simp [hAllZero7 i])
  have hinj : Function.Injective
      (algebraMap (MvPolynomial (Fin n) ℤ) (FractionRing (MvPolynomial (Fin n) ℤ))) :=
    IsFractionRing.injective _ _
  by_cases hSpanNeTop : Ideal.span (Set.range fun i => (φ (G i)).map
      (algebraMap (MvPolynomial (Fin n) ℤ) (FractionRing (MvPolynomial (Fin n) ℤ)))) = ⊤
  · have h1 : (1 : (FractionRing (MvPolynomial (Fin n) ℤ))[X]) ∈ Ideal.span (Set.range fun i =>
        (φ (G i)).map (algebraMap (MvPolynomial (Fin n) ℤ)
          (FractionRing (MvPolynomial (Fin n) ℤ)))) := by
      rw [hSpanNeTop]; trivial
    obtain ⟨c, hc⟩ := Ideal.mem_span_range_iff_exists_fun.mp h1
    choose b hb hq using fun i => IsLocalization.integerNormalization_spec
      (nonZeroDivisors (MvPolynomial (Fin n) ℤ)) (c i)
    set d := ∏ i, b i with hd
    let u' : Fin s → Polynomial (MvPolynomial (Fin n) ℤ) := fun i =>
      Polynomial.C (∏ j ∈ Finset.univ.erase i, b j) *
        IsLocalization.integerNormalization (nonZeroDivisors (MvPolynomial (Fin n) ℤ)) (c i)
    have hu : ∀ i, (u' i).map (algebraMap (MvPolynomial (Fin n) ℤ)
        (FractionRing (MvPolynomial (Fin n) ℤ))) =
        Polynomial.C (algebraMap _ (FractionRing (MvPolynomial (Fin n) ℤ)) d) * c i := by
      intro i
      have hqi := hq i
      rw [Algebra.smul_def, Polynomial.algebraMap_apply] at hqi
      simp only [u', Polynomial.map_mul, Polynomial.map_C, hqi]
      rw [← mul_assoc, ← Polynomial.C_mul, ← map_mul,
        Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
    have hsum : ∑ i, u' i * φ (G i) = Polynomial.C d := by
      apply Polynomial.map_injective _ hinj
      rw [← Polynomial.coe_mapRingHom, map_sum]
      simp only [Polynomial.coe_mapRingHom, Polynomial.map_mul, hu, Polynomial.map_C, mul_assoc,
        ← Finset.mul_sum, hc, mul_one]
    refine ⟨fun i => φ.symm (u' i), d, ?_, ?_⟩
    · exact Finset.prod_ne_zero_iff.mpr fun i _ => nonZeroDivisors.ne_zero (hb i)
    · apply φ.injective
      rw [map_sum, hφ, fin_succ_equiv_rename_succ7, ← hφ]
      simpa only [map_mul, AlgEquiv.apply_symm_apply] using hsum
  · obtain ⟨i₀, hi₀⟩ := hExistsNe
    obtain ⟨p, hp, hdvd⟩ := exists_common_factor_of_span_ne_top (fun i => φ (G i))
      ⟨i₀, fun h => hi₀ (φ.injective (by rw [h, map_zero]))⟩ hSpanNeTop
    have hQ : ∀ i, φ.symm p ∣ G i := fun i => by
      simpa using map_dvd φ.symm (hdvd i)
    have hunit := hG ((φ.symm p).map (Int.castRingHom ℚ)) fun i => map_dvd _ (hQ i)
    have h0 := Polynomial.natDegree_eq_zero_of_isUnit (hunit.map (MvPolynomial.finSuccEquiv ℚ n))
    rw [MvPolynomial.natDegree_finSuccEquiv, MvPolynomial.degreeOf_eq_sup,
      MvPolynomial.support_map_of_injective _ Int.cast_injective, ← MvPolynomial.degreeOf_eq_sup,
      ← MvPolynomial.natDegree_finSuccEquiv, hφ, AlgEquiv.apply_symm_apply] at h0
    omega

end ArithmeticResults.PolynomialSieveBounds
