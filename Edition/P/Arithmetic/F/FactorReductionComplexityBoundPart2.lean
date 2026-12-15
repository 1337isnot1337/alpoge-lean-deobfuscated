/- Reading edition
Defines an explicit complexity constant and proves dehomogenization, base-change, and
logarithmic inequalities, assembling rank-reduction and factorization-degree inputs into
an explicit height-bound statement.
-/

import P.Arithmetic.D.DifferentialWitnessesForFactorizationPart2
import P.Arithmetic.D.DehomogenizationOfBinaryFormsPart2
import P.Arithmetic.W.WittSpecializationBoundAssemblyPart2

noncomputable section
namespace ArithmeticCore.D
open NumberField Polynomial AuxiliaryTheory
open AuxiliaryTheory.PrimeCoordinates (PrimeFieldClosure)

def quarticBound (a N d : ℕ) : ℕ :=
  d * ((3 * N + 1) * (3 * a * N + 1) + differentialColumnCount a N) *
      (sexticBound a N + (3 * N + 1) * (3 * a * N + 1) + differentialColumnCount a N + 3) +
    d * ((2 * N + 1) * (2 * a * N + 1) + syzygyColumnCount a N) *
      (sexticBound a N + (2 * N + 1) * (2 * a * N + 1) + syzygyColumnCount a N + 3)

theorem dehomogRingPoly_map {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) (G : (MvPolynomial (Fin 2) R)[X]) :
    dehomogenizeCoefficients (G.map (MvPolynomial.map φ)) = (dehomogenizeCoefficients G).map (mapRingHom φ) := by
  unfold dehomogenizeCoefficients
  rw [Polynomial.map_map, Polynomial.map_map]
  congr 1
  refine MvPolynomial.ringHom_ext (fun r => ?_) (fun i => ?_)
  · simp
  · fin_cases i <;> simp

theorem growth_bound_props {K : Type} [Field K] {a N : ℕ} {G : (BinaryPolynomial K)[X]} (hG : WeightedMonicForm a N G) :
    (dehomogenizePermuted G).Monic ∧ (dehomogenizePermuted G).natDegree = N ∧ bidegreeAtMost N (a * N) (dehomogenizePermuted G) ∧ LaurentPoly a (a * N : ℕ) (dehomogenizePermuted G) := by
  have hc : ∀ i, (dehomogenizePermuted G).coeff i ≠ 0 → i ≤ N ∧ ((dehomogenizePermuted G).coeff i).natDegree ≤ a * (N - i) := by
    intro i hi
    have hILeN : i ≤ N := by
      by_contra h
      exact hi (coeff_eq_zero_of_natDegree_lt (by rw [nat_degree_dehomogenize_permuted hG]; omega))
    exact ⟨hILeN, by rw [coeff_dehomogenizePermuted]; exact nat_degree_dehomogenize_le2 (hG.hom i hILeN)⟩
  refine ⟨dehomogenize_permuted_monic hG, nat_degree_dehomogenize_permuted hG, ⟨(nat_degree_dehomogenize_permuted hG).le, fun i => ?_⟩, fun i hi => ?_⟩
  · by_cases h : (dehomogenizePermuted G).coeff i = 0
    · rw [h, natDegree_zero]; exact Nat.zero_le _
    · obtain ⟨h1, h2⟩ := hc i h
      exact h2.trans (Nat.mul_le_mul_left a (Nat.sub_le N i))
  · obtain ⟨h1, h2⟩ := hc i hi
    have : a * (N - i) + a * i = a * N := by rw [← mul_add, Nat.sub_add_cancel h1]
    have h3 : ((dehomogenizePermuted G).coeff i).natDegree + a * i ≤ a * N := by omega
    exact_mod_cast h3

theorem le_bound_aux {a N d : ℕ} (ha : 1 ≤ a) : N ≤ scaledPrimeThreshold a N d := by
  have h1 : N ≤ N ^ 4 := by
    rcases Nat.eq_zero_or_pos N with h | h
    · simp [h]
    · exact Nat.le_self_pow (by norm_num) N
  have h2 : N ^ 4 ≤ a ^ 2 * N ^ 4 := Nat.le_mul_of_pos_left _ (by positivity)
  unfold scaledPrimeThreshold hCompat8
  nlinarith

theorem log_height_arithmetic_bound (d m n C : ℕ) (Λ : ℝ) (hΛ : 0 ≤ Λ) (hC : 1 ≤ C) :
    (d : ℝ) * ((m : ℝ) + n) * ((2 * Λ + Real.log C) + Real.log ((m : ℝ) + n + 1)) ≤
      ((d * (m + n) * (C + m + n + 3) : ℕ) : ℝ) * (1 + Λ) := by
  have h1 : Real.log C ≤ C := Real.log_le_self (by positivity)
  have h2 : Real.log ((m : ℝ) + n + 1) ≤ (m : ℝ) + n + 1 := Real.log_le_self (by positivity)
  have hd : (0 : ℝ) ≤ (d : ℝ) * ((m : ℝ) + n) := by positivity
  have h3 : (2 * Λ + Real.log C) + Real.log ((m : ℝ) + n + 1) ≤ ((C : ℝ) + m + n + 3) * (1 + Λ) := by
    have : (0 : ℝ) ≤ ((C : ℝ) + m + n + 1) * Λ := by positivity
    nlinarith
  push_cast
  calc (d : ℝ) * ((m : ℝ) + n) * ((2 * Λ + Real.log C) + Real.log ((m : ℝ) + n + 1))
      ≤ (d : ℝ) * ((m : ℝ) + n) * (((C : ℝ) + m + n + 3) * (1 + Λ)) := mul_le_mul_of_nonneg_left h3 hd
    _ = _ := by ring

theorem form_bound_map_field {K L : Type} [Field K] [Field L] (f : K →+* L) {a N : ℕ} {G : (BinaryPolynomial K)[X]} (hG : WeightedMonicForm a N G) :
    WeightedMonicForm a N (G.map (MvPolynomial.map f)) where
  monic := hG.monic.map _
  deg := by rw [hG.monic.natDegree_map, hG.deg]
  hom i hi := by rw [Polynomial.coeff_map]; exact (hG.hom i hi).map f

theorem factorReduction_bound_holds (hb : specializedMatrixRankCriteria) (hs : matrixEntryHeightBounds) (hr : RankPreservingDenominatorStatement) (hk : IrreducibleDerivativeDivisionStatement) (hw : FactorizationDegreeBound) :
    IrreducibleModPStatement quarticBound := by
  have h0 := rigidity_of_absolute_irreducibility
  have hp := bounded_witnesses_of_factorization
  intro a N d F _ _ hd coefficients α₁ β₁ lamInt Λ hΛ hFBound hData hHeightNonpos hMonoEq
  have hN1 : 1 ≤ N := by have := hData.N2; omega
  have hC : 1 ≤ sexticBound a N := Nat.succ_le_of_lt (by unfold sexticBound; positivity)
  have hl : 0 ≤ 2 * Λ + Real.log (sexticBound a N) := by
    have := Real.log_nonneg (by exact_mod_cast hC : (1 : ℝ) ≤ sexticBound a N); linarith
  obtain ⟨hFirstEntryBound, hSecondEntryBound⟩ := hs a N F coefficients Λ hΛ hFBound hMonoEq
  obtain ⟨firstInteger, hFirstWithin, hFirstRankSize, hFirstRestriction⟩ := hr d F hd _ _ (differentialMatrix a N (dehomogenizeCoefficients coefficients)) _ hl hFirstEntryBound
  obtain ⟨secondInteger, hSecondWithin, hSecondRankSize, hSecondRestriction⟩ := hr d F hd _ _ (syzygyMatrix a N (dehomogenizeCoefficients coefficients)) _ hl hSecondEntryBound
  have hMappedFBound : WeightedMonicForm a N (chartTransform coefficients) := hFBound.coord_dual_map (algebraMap (𝓞 F) F)
  have hDehomogMap : (dehomogenizeCoefficients coefficients).map (mapRingHom (algebraMap (𝓞 F) F)) = dehomogenizePermuted (chartTransform coefficients) := (dehomogRingPoly_map _ coefficients).symm
  obtain ⟨hLeading, hNormBound, hbF, -⟩ := growth_bound_props hMappedFBound
  have hMappedWeightedForm := form_bound_map_field (algebraMap F (AlgebraicClosure F)) hMappedFBound
  have hClosureProperty := irreducible_dehomogenize_permuted hMappedWeightedForm hData.geometricallyIrreducible
  have hDehomogClosureMap : dehomogenizePermuted ((chartTransform coefficients).map (MvPolynomial.map (algebraMap F (AlgebraicClosure F)))) =
      (dehomogenizePermuted (chartTransform coefficients)).map (mapRingHom (algebraMap F (AlgebraicClosure F))) := dehomogRingPoly_map _ _
  rw [hDehomogClosureMap] at hClosureProperty
  obtain ⟨hDifferentialBound, hSyzygyBound⟩ := h0 hk F N (dehomogenizePermuted (chartTransform coefficients)) hLeading hNormBound hN1 hClosureProperty
  obtain ⟨hFirstFieldBound, -, hSecondFieldBound, -⟩ := hb a N (𝓞 F) (dehomogenizeCoefficients coefficients) F (algebraMap (𝓞 F) F) hN1 (by rw [hDehomogMap]; exact hbF)
  rw [hDehomogMap] at hFirstFieldBound hSecondFieldBound
  have hFieldResult := hFirstFieldBound fun u w hu _ hR => hDifferentialBound u w hu.1 hR
  have hIrredResult := hSecondFieldBound fun x y _ hy hxy => hSyzygyBound x y (lt_of_le_of_lt hy.1 (by omega)) hxy
  refine ⟨firstInteger * secondInteger, mul_ne_zero hFirstWithin hSecondWithin, ?_, ?_⟩
  · calc integerLogHeight (firstInteger * secondInteger) ≤ integerLogHeight firstInteger + integerLogHeight secondInteger := HeightElimination.logHeight_mul_le2 _ _
      _ ≤ _ := add_le_add (hFirstRankSize.trans (log_height_arithmetic_bound _ _ _ _ Λ hΛ hC)) (hSecondRankSize.trans (log_height_arithmetic_bound _ _ _ _ Λ hΛ hC))
      _ = (quarticBound a N d : ℝ) * (1 + Λ) := by unfold quarticBound; push_cast; ring
  · intro p _ σ hPrimeNotDvd hkp
    have hCastNeZero : ∀ E : ℤ, ¬ (p : ℤ) ∣ E → (E : PrimeFieldClosure p) ≠ 0 := fun E hE h =>
      hE ((CharP.intCast_eq_zero_iff (PrimeFieldClosure p) p E).mp h)
    have rR := hFirstRestriction (PrimeFieldClosure p) (wittConstCoeff.comp σ) (hCastNeZero firstInteger fun h => hPrimeNotDvd (dvd_mul_of_dvd_left h secondInteger))
    have hResidueRestriction := hSecondRestriction (PrimeFieldClosure p) (wittConstCoeff.comp σ) (hCastNeZero secondInteger fun h => hPrimeNotDvd (dvd_mul_of_dvd_right h firstInteger))
    have hResidueFBound : WeightedMonicForm a N (reduceForm σ coefficients) := by rw [reduce_mod_p_eq_map]; exact hFBound.coord_dual_map _
    have hResidueDehomogMap : (dehomogenizeCoefficients coefficients).map (mapRingHom (wittConstCoeff.comp σ)) = dehomogenizePermuted (reduceForm σ coefficients) := by
      rw [reduce_mod_p_eq_map]; exact (dehomogRingPoly_map _ coefficients).symm
    obtain ⟨-, hnp, hResidueBound, hwp⟩ := growth_bound_props hResidueFBound
    obtain ⟨-, hFirstResidueBound, -, hSecondResidueBound⟩ := hb a N (𝓞 F) (dehomogenizeCoefficients coefficients) (PrimeFieldClosure p) (wittConstCoeff.comp σ) hN1 (by rw [hResidueDehomogMap]; exact hResidueBound)
    rw [hResidueDehomogMap] at hFirstResidueBound hSecondResidueBound
    have hNLtP : N < p := lt_of_le_of_lt (le_bound_aux hData.a1) hkp
    by_contra hni
    rw [hResidueFBound.monic.irreducible_iff_natDegree] at hni
    push Not at hni
    obtain ⟨f, g, hf, hg, hfg, hf0, hg0⟩ := hni fun h1 => by
      have := hResidueFBound.deg; rw [h1, natDegree_one] at this; omega
    have hfac : dehomogenizePermuted (reduceForm σ coefficients) = dehomogenizePermuted f * dehomogenizePermuted g := by rw [← hfg]; exact Polynomial.map_mul _
    obtain ⟨hFactorProperty, hFactorCases⟩ := hp hw (PrimeFieldClosure p) p a N _ (dehomogenizePermuted f) (dehomogenizePermuted g) hfac (hf.map _) (hg.map _)
      (by unfold dehomogenizePermuted; rw [hf.natDegree_map]; omega) (by unfold dehomogenizePermuted; rw [hg.natDegree_map]; omega) hnp hNLtP hwp
    rcases hFactorCases with ⟨u, w, hu, hw', hR, hCaseConclusion⟩ | ⟨x, y, hx, hy, hxy, hCaseConclusion⟩
    · have := hFirstResidueBound hFactorProperty u w hu hw' hR hCaseConclusion; omega
    · have := hSecondResidueBound x y hx hy hxy hCaseConclusion; omega

end ArithmeticCore.D
