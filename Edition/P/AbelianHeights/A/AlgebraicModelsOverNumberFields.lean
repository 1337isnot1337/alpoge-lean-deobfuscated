/- Reading edition
Use relative algebraic closedness of the number field in the function field,
finiteness over coordinates and compatibility of top forms to descend models.
Track integrality and the valuation of the multiplier under base change.
-/

module
public import P.AbelianHeights.M.ModelDescentHypotheses
public import P.AbelianHeights.A.AlgebraicallyClosedBaseInEmbedding
public import P.AbelianHeights.F.FinitenessOverCoordinateField
public import P.AbelianHeights.P.PrimitiveElementWithDiscriminant
public import P.AbelianHeights.G.GoodReductionAwayFromFinitePlaces
public import P.AbelianHeights.G.GaussValuationHenselData
public import P.AbelianHeights.C.ChartFromGaussValuation
public import P.AbelianHeights.G.GaussValuationExtension

@[expose] public section

noncomputable section
namespace ArithmeticCore.AbelianHeights2.Dual.IntegralModelDescent
open NumberField IsDedekindDomain MvPolynomial
open ArithmeticCore.AbelianHeights2.Neron2.thetaFormIdealBound

open scoped IntermediateField.algebraAdjoinAdjoin in
theorem exists_integral_multiple_of_algebraic {L K : Type} [Field L] [Field K] [Algebra L K] {g : ℕ} {u : Fin g → K}
    (hu : AlgebraicIndependent L u) {x : K} (hx : IsAlgebraic (IntermediateField.adjoin L (Set.range u)) x) :
    ∃ P : MvPolynomial (Fin g) L, P ≠ 0 ∧ IsIntegral (Algebra.adjoin L (Set.range u)) (aeval u P * x) := by
  have h : IsAlgebraic (Algebra.adjoin L (Set.range u)) x :=
    (IsFractionRing.isAlgebraic_iff (Algebra.adjoin L (Set.range u)) (IntermediateField.adjoin L (Set.range u))
      K).2 hx
  obtain ⟨y, hy, hint⟩ := h.exists_integral_multiple
  have hyr : (y : K) ∈ (MvPolynomial.aeval u : MvPolynomial (Fin g) L →ₐ[L] K).range := by
    rw [← Algebra.adjoin_range_eq_range_aeval]
    exact y.2
  obtain ⟨P, hP⟩ := hyr
  replace hP : aeval u P = (y : K) := hP
  refine ⟨P, fun h0 => hy (Subtype.ext ?_), ?_⟩
  · rw [← hP, h0, map_zero]
    rfl
  · rw [hP]
    exact hint

theorem valuation_aeval_eq_one_of_unit_coeff {L K : Type} [Field L] [NumberField L] [Field K] [Algebra L K] {g : ℕ}
    {w : HeightOneSpectrum (𝓞 L)} {u : Fin g → K} {O : ValuationSubring K} (hu : AlgebraicIndependent L u)
    (hG : integralAtPlace w u O) (hMemIff21 : ∀ c : L, algebraMap L K c ∈ O ↔ w.valuation L c ≤ 1)
    (hValEq14 : ∀ x : K, ∃ c : L, O.valuation x = O.valuation (algebraMap L K c)) {P : MvPolynomial (Fin g) L}
    (hle : ∀ d, w.valuation L (P.coeff d) ≤ 1) {d₀ : Fin g →₀ ℕ} (hd₀ : w.valuation L (P.coeff d₀) = 1) :
    O.valuation (aeval u P) = 1 := by
  have hValLeOne : O.valuation (aeval u P) ≤ 1 := (O.valuation_le_one_iff _).2 ((hG P).2 hle)
  refine le_antisymm hValLeOne ?_
  by_contra hlt
  push_neg at hlt
  obtain ⟨c, hc⟩ := hValEq14 (aeval u P)
  have hAevalNe : aeval u P ≠ 0 := by
    intro h0
    have hP0 : P = 0 := hu (by rw [h0, map_zero])
    rw [hP0] at hd₀
    simp at hd₀
  have hc0 : c ≠ 0 := by
    rintro rfl
    rw [map_zero, map_zero, Valuation.zero_iff] at hc
    exact hAevalNe hc
  have hcValNe : O.valuation (algebraMap L K c) ≠ 0 := by
    rw [Ne, Valuation.zero_iff]
    exact (map_ne_zero _).2 hc0
  have hQ : aeval u (C c⁻¹ * P) ∈ O := by
    rw [← O.valuation_le_one_iff, map_mul (aeval u), aeval_C, map_mul O.valuation, hc, map_inv₀ (algebraMap L K),
      map_inv₀ O.valuation, inv_mul_cancel₀ hcValNe]
  have hTermLe10 := (hG _).1 hQ d₀
  rw [MvPolynomial.coeff_C_mul, map_mul, hd₀, mul_one] at hTermLe10
  have hinv : algebraMap L K c⁻¹ ∈ O := (hMemIff21 _).2 hTermLe10
  rw [← O.valuation_le_one_iff, map_inv₀ (algebraMap L K), map_inv₀ O.valuation, ← hc] at hinv
  have hValNe : O.valuation (aeval u P) ≠ 0 := by
    rw [Ne, Valuation.zero_iff]
    exact hAevalNe
  have h1 : (O.valuation (aeval u P))⁻¹ * O.valuation (aeval u P) ≤ 1 * O.valuation (aeval u P) :=
    mul_le_mul' hinv le_rfl
  rw [inv_mul_cancel₀ hValNe, one_mul] at h1
  exact absurd (h1.trans_lt hlt) (lt_irrefl 1)

theorem finite_dimensional_of_monic_relation {L K : Type} [Field L] [Field K] [Algebra L K] {g : ℕ} {v : Fin g → K} {θ : K}
    {f : Polynomial (MvPolynomial (Fin g) L)} (hadj : IntermediateField.adjoin L (Set.range v ∪ {θ}) = ⊤)
    (hMonic48 : f.Monic) (hRootEval7 : f.eval₂ (MvPolynomial.aeval v).toRingHom θ = 0) :
    FiniteDimensional (IntermediateField.adjoin L (Set.range v)) K := by
  set E := IntermediateField.adjoin L (Set.range v)
  let adjoinElems : Fin g → E := fun j => ⟨v j, IntermediateField.subset_adjoin _ _ ⟨j, rfl⟩⟩
  have hcomp : (algebraMap E K).comp (MvPolynomial.aeval (R := L) adjoinElems).toRingHom = (MvPolynomial.aeval (R := L) v).toRingHom := by
    refine MvPolynomial.ringHom_ext (fun r => ?_) (fun j => ?_)
    · simp [adjoinElems]
    · simp [adjoinElems]
  have hθ : IsIntegral E θ := by
    refine ⟨f.map (MvPolynomial.aeval (R := L) adjoinElems).toRingHom, hMonic48.map _, ?_⟩
    rw [Polynomial.eval₂_map, hcomp]
    exact hRootEval7
  have htop : IntermediateField.adjoin E {θ} = ⊤ := by
    apply IntermediateField.restrictScalars_injective L
    rw [IntermediateField.adjoin_adjoin_left, IntermediateField.restrictScalars_top]
    exact hadj
  have hfin : FiniteDimensional E (IntermediateField.adjoin E {θ}) := IntermediateField.adjoin.finiteDimensional hθ
  haveI : FiniteDimensional E (⊤ : IntermediateField E K) := htop ▸ hfin
  exact IntermediateField.topEquiv.toLinearEquiv.finiteDimensional

theorem algebra_map_aeval_map {L K L' K' : Type} [Field L] [Field K] [Algebra L K] [Field L'] [Field K'] [Algebra L' K']
    [Algebra K K'] {b : L →+* L'} (hb : (algebraMap L' K').comp b = (algebraMap K K').comp (algebraMap L K)) {g : ℕ}
    (u : Fin g → K) (P : MvPolynomial (Fin g) L) :
    algebraMap K K' (aeval u P) = aeval (algebraMap K K' ∘ u) (P.map b) := by
  rw [aeval_def, aeval_def, MvPolynomial.eval₂_comp_left, MvPolynomial.eval₂_map, hb]

theorem multiplier_valuation_le_one {L' K' : Type} [Field L'] [NumberField L'] [Field K'] [Algebra L' K'] {g : ℕ}
    (hCompat53 : TopFormCoordinates) {w' : HeightOneSpectrum (𝓞 L')} {O' : Subalgebra (𝓞 L') K'} {T : Fin g → K'} {φ : K'}
    (hChart14 : Neron2.IsSmoothFrameAbove w' O' T) (hPhiNe6 : φ ≠ 0) (hφ' : φ⁻¹ ∈ O') {c : L'}
    (hc : c ∈ Neron2.smoothMultipliers2 L' (𝓞 L')
      (φ • exteriorPower.ιMulti K' g fun j => KaehlerDifferential.D L' K' (T j))) :
    w'.valuation L' c ≤ 1 := by
  have hreg := hc O' hChart14.smooth fun r => by
    first
    | exact O'.algebraMap_mem r
    | (rw [← IsScalarTower.algebraMap_apply]; exact O'.algebraMap_mem r)
  obtain ⟨G, hG, heq⟩ := SmoothMultiplierValuationBound.regular_form_eq_mul_wedge O'.toSubring T hChart14.span _ hreg
  have hι : exteriorPower.ιMulti K' g (fun j => KaehlerDifferential.D L' K' (T j)) ≠ 0 := by
    have := ((hCompat53 L' K' g T).2.1).1 hChart14.indep
    simpa [tripleForm] using this
  rw [smul_smul, ← sub_eq_zero, ← sub_smul, smul_eq_zero] at heq
  have hcMulEq : algebraMap L' K' c * φ = G := sub_eq_zero.1 (heq.resolve_right hι)
  have hcMem : algebraMap L' K' c ∈ O' := by
    have : algebraMap L' K' c = G * φ⁻¹ := by rw [← hcMulEq, mul_assoc, mul_inv_cancel₀ hPhiNe6, mul_one]
    rw [this]
    exact O'.mul_mem hG hφ'
  exact (hChart14.above c).1 hcMem

theorem model_descent_of_parts (hA : AlgebraicElementsDescend) (hB : ModelFiniteOverCoordinates) (hCompat53 : TopFormCoordinates) : IntegralModelDescent := by
  intro L K F _ _ _ _ _ _ a ψ hPsiSpec g m
  classical
  have halg := hA L K F a ψ hPsiSpec
  set u : Fin g → K := fun j => (m.coord j : K) with hu
  have hTransBasis : IsTranscendenceBasis L u := m.isTranscendenceBasis
  have hind : AlgebraicIndependent L u := hTransBasis.1
  have hfin : FiniteDimensional (IntermediateField.adjoin L (Set.range u)) K := hB L K g m
  obtain ⟨θ, f, A, B, D, hadj, hMonic48, hRootEval7, hBSpec, hD⟩ :=
    scaledChartsAwayFromFinite.primitive_element_discriminant L K g u hind hfin
  set φ : K := (m.coeff : K) with hPhiEq4
  have hφ : φ ≠ 0 := fun h => m.coeff_ne_zero (Subtype.ext h)
  obtain ⟨P₁, hP₁, hs₁⟩ := exists_integral_multiple_of_algebraic hind (Algebra.IsAlgebraic.isAlgebraic φ)
  obtain ⟨P₂, hP₂, hs₂⟩ := exists_integral_multiple_of_algebraic hind (Algebra.IsAlgebraic.isAlgebraic φ⁻¹)
  obtain ⟨d₁, hd₁⟩ := MvPolynomial.ne_zero_iff.1 hP₁
  obtain ⟨d₂, hd₂⟩ := MvPolynomial.ne_zero_iff.1 hP₂
  let s : Fin 2 → K := ![aeval u P₁ * φ, aeval u P₂ * φ⁻¹]
  let e : (P₁.support ⊕ P₂.support) ⊕ Fin 2 → L :=
    Sum.elim (Sum.elim (fun d => P₁.coeff d) (fun d => P₂.coeff d)) ![(P₁.coeff d₁)⁻¹, (P₂.coeff d₂)⁻¹]
  have hint : ∀ i, IsIntegral (Algebra.adjoin L (Set.range u)) (s i) := by
    intro i
    fin_cases i
    · exact hs₁
    · exact hs₂
  obtain ⟨S, hS⟩ := scaledChartsAwayFromFinite.good_reduction_off_finite L K g u θ f A B D (Fin 2) _ s e hTransBasis halg hadj hRootEval7 hD hint
  refine ⟨S, L, inferInstance, inferInstance, RingHom.id L, ?_⟩
  intro L' K' _ _ _ _ _ b hb j hj w' c hc hw'
  have hbj : b = j := by
    ext x
    apply (algebraMap L' K').injective
    exact (RingHom.congr_fun hb.1 x).symm.trans (RingHom.congr_fun hj x).symm
  subst hbj
  have hcomp : IsCompositum2 b (algebraMap L K) (algebraMap L' K') (algebraMap K K') := by
    rwa [RingHom.comp_id] at hb
  obtain ⟨hIndep, hAdjoinEq, hRootMem, hf, hB', hDBound, hDAux, he, hs⟩ := hS L' K' b (algebraMap K K') hcomp w' hw'
  have hFinDim : FiniteDimensional (IntermediateField.adjoin L' (Set.range (algebraMap K K' ∘ u))) K' :=
    finite_dimensional_of_monic_relation hAdjoinEq (hMonic48.map _) hRootMem
  obtain ⟨O, hOSpec, hMemIff21, hrank⟩ := ArithmeticCore.AbelianHeights2.exists_gauss_valuation_extension L' K' g (algebraMap K K' ∘ u) w' hIndep
    (Algebra.IsAlgebraic.of_finite _ _)
  have hCombination : A.map (MvPolynomial.map b) * f.map (MvPolynomial.map b) +
      B.map (MvPolynomial.map b) * Polynomial.derivative (f.map (MvPolynomial.map b)) =
      Polynomial.C (MvPolynomial.map b D) := by
    have h := congrArg (Polynomial.map (MvPolynomial.map b)) hBSpec
    simpa [Polynomial.map_add, Polynomial.map_mul, Polynomial.derivative_map] using h
  obtain ⟨hValEq14, hres⟩ := scaledChartsAwayFromFinite.gauss_valuation_hensel_data L' K' g (algebraMap K K' ∘ u) (algebraMap K K' θ) w'
    (f.map (MvPolynomial.map b)) (A.map (MvPolynomial.map b)) (B.map (MvPolynomial.map b))
    (MvPolynomial.map b D) O hAdjoinEq (hMonic48.map _) hRootMem hCombination
    (fun i d => by simpa [Polynomial.coeff_map, MvPolynomial.coeff_map] using hf i d)
    (fun i d => by simpa [Polynomial.coeff_map, MvPolynomial.coeff_map] using hB' i d)
    (fun d => by simpa [MvPolynomial.coeff_map] using hDBound d)
    (by obtain ⟨d, hd⟩ := hDAux; exact ⟨d, by simpa [MvPolynomial.coeff_map] using hd⟩)
    hOSpec hMemIff21 hrank
  obtain ⟨O', hOPrimeSpec, hChart14⟩ := Neron2.chart_of_gauss_valuation L' K' g w' O (algebraMap K K' ∘ u) hIndep hFinDim hOSpec hValEq14 hres
  have hTermLe10 : ∀ (P : MvPolynomial (Fin g) L), (∀ d ∈ P.support, w'.valuation L' (b (P.coeff d)) ≤ 1) →
      ∀ d, w'.valuation L' ((P.map b).coeff d) ≤ 1 := by
    intro P hP d
    rw [MvPolynomial.coeff_map]
    by_cases hd : d ∈ P.support
    · exact hP d hd
    · rw [MvPolynomial.notMem_support_iff.1 hd, map_zero, map_zero]
      exact zero_le'
  have hunit : ∀ (x : L), x ≠ 0 → w'.valuation L' (b x) ≤ 1 → w'.valuation L' (b x⁻¹) ≤ 1 →
      w'.valuation L' (b x) = 1 := by
    intro x hx h1 h2
    have hValMulInv : w'.valuation L' (b x) * w'.valuation L' (b x⁻¹) = 1 := by
      rw [← map_mul, ← map_mul, mul_inv_cancel₀ hx, map_one, map_one]
    refine le_antisymm h1 ?_
    calc (1 : _) = w'.valuation L' (b x) * w'.valuation L' (b x⁻¹) := hValMulInv.symm
      _ ≤ w'.valuation L' (b x) * 1 := mul_le_mul' le_rfl h2
      _ = w'.valuation L' (b x) := mul_one _
  have hv₁ : O.valuation (aeval (algebraMap K K' ∘ u) (P₁.map b)) = 1 :=
    valuation_aeval_eq_one_of_unit_coeff hIndep hOSpec hMemIff21 hValEq14 (hTermLe10 P₁ fun d hd => he (Sum.inl (Sum.inl ⟨d, hd⟩)))
      (d₀ := d₁) (by rw [MvPolynomial.coeff_map]; exact hunit _ hd₁ (he (Sum.inl (Sum.inl ⟨d₁, MvPolynomial.mem_support_iff.2 hd₁⟩))) (he (Sum.inr 0)))
  have hv₂ : O.valuation (aeval (algebraMap K K' ∘ u) (P₂.map b)) = 1 :=
    valuation_aeval_eq_one_of_unit_coeff hIndep hOSpec hMemIff21 hValEq14 (hTermLe10 P₂ fun d hd => he (Sum.inl (Sum.inr ⟨d, hd⟩)))
      (d₀ := d₂) (by rw [MvPolynomial.coeff_map]; exact hunit _ hd₂ (he (Sum.inl (Sum.inr ⟨d₂, MvPolynomial.mem_support_iff.2 hd₂⟩))) (he (Sum.inr 1)))
  have hb' : (algebraMap L' K').comp b = (algebraMap K K').comp (algebraMap L K) := hcomp.1.symm
  have hmem : ∀ (P : MvPolynomial (Fin g) L) (x : K), O.valuation (aeval (algebraMap K K' ∘ u) (P.map b)) = 1 →
      algebraMap K K' (aeval u P * x) ∈ O → algebraMap K K' x ∈ O := by
    intro P x hxMem hx
    rw [map_mul, algebra_map_aeval_map hb'] at hx
    rw [← O.valuation_le_one_iff] at hx ⊢
    rwa [map_mul, hxMem, one_mul] at hx
  have hPhiMem : algebraMap K K' φ ∈ O := hmem P₁ φ hv₁ (hs O hOSpec 0)
  have hMapInvMem : (algebraMap K K' φ)⁻¹ ∈ O := by
    rw [← map_inv₀]
    exact hmem P₂ φ⁻¹ hv₂ (hs O hOSpec 1)
  refine multiplier_valuation_le_one hCompat53 hChart14 ((map_ne_zero _).2 hφ)
    (by rw [← SetLike.mem_coe, hOPrimeSpec]; exact hMapInvMem) ?_
  exact hc

end ArithmeticCore.AbelianHeights2.Dual.IntegralModelDescent

namespace ArithmeticCore.AbelianHeights2.Dual

public theorem integral_model_descent_holds : topFormIdealStep :=
  IntegralModelDescent.model_descent_of_parts IntegralModelDescent.algebraic_elements_descend_holds IntegralModelDescent.model_finite_over_coordinates_holds

end ArithmeticCore.AbelianHeights2.Dual
