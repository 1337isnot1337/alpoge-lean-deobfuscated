/- Reading edition
Shows the theta ratios generate their field and compute embedded linear combinations, then
combines Noether normalization, a primitive element discriminant, Gauss valuation Hensel
data and good reduction to get scaled charts outside finitely many places.
-/

module
public import P.AbelianHeights.N.NormalizationAndReductionStatements
public import P.AbelianHeights.C.ChartDeterminantWedgeLemmas
public import P.AbelianHeights.L.LinearShiftNoetherNormalization
public import P.AbelianHeights.P.PrimitiveElementWithDiscriminant
public import P.AbelianHeights.G.GaussValuationHenselData
public import P.AbelianHeights.G.GoodReductionAwayFromFinitePlaces

@[expose] public section

noncomputable section
namespace ArithmeticCore.AbelianHeights2.Neron2.thetaFormIdealBound.scaledChartsAwayFromFinite
open NumberField IsDedekindDomain MvPolynomial

variable {g M : ℕ} {hM : 0 < M} {L : Type} [Field L] {F : Type} [Field F] [Algebra L F]
  {ρ : MvPolynomial (ThetaCharacteristic g M) L →ₐ[L] F}

theorem base_ratio_eq_one (hρ : ρ (X (zeroCharacteristic hM)) ≠ 0) :
    thetaRatio2 hM ρ (zeroCharacteristic hM) = 1 :=
  Subtype.ext (div_self hρ)

theorem adjoin_thetaRatio_eq_top : IntermediateField.adjoin L (Set.range (thetaRatio2 hM ρ)) = ⊤ := by
  apply IntermediateField.map_injective (thetaFunctionField hM ρ).val
  rw [IntermediateField.adjoin_map, ← AlgHom.fieldRange_eq_map, IntermediateField.fieldRange_val,
    ← Set.range_comp]
  rfl

theorem thetaEmbed_map_eq {L' K' : Type} [Field L'] [Field K'] [Algebra L' K']
    [Algebra (thetaFunctionField hM ρ) K'] (j : L →+* L')
    (hj : (algebraMap L' K').comp j =
      (algebraMap (thetaFunctionField hM ρ) K').comp (algebraMap L (thetaFunctionField hM ρ)))
    (a : ThetaCharacteristic g M → L) :
    linearThetaCombination hM ρ (fun c => j (a c)) = algebraMap (thetaFunctionField hM ρ) K'
      (∑ c, algebraMap L (thetaFunctionField hM ρ) (a c) * thetaRatio2 hM ρ c) := by
  simp only [linearThetaCombination, map_sum, map_mul]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [← RingHom.comp_apply (algebraMap L' K') j, hj, RingHom.comp_apply]

theorem thetaEmbed_self (a : ThetaCharacteristic g M → L) :
    linearThetaCombination hM ρ (L' := L) (K' := thetaFunctionField hM ρ) a =
      ∑ c, algebraMap L (thetaFunctionField hM ρ) (a c) * thetaRatio2 hM ρ c := by
  simp [linearThetaCombination]

theorem sum_indicator_thetaRatio_eq_one (hρ : ρ (X (zeroCharacteristic hM)) ≠ 0) :
    ∑ c, algebraMap L (thetaFunctionField hM ρ)
      (if c = zeroCharacteristic hM then 1 else 0) * thetaRatio2 hM ρ c = 1 := by
  simp [apply_ite, ite_mul, base_ratio_eq_one hρ]

theorem of_sufficient_conditions (hA : linearNoetherNormalization) (hP : primitiveElementDiscriminant) (hU : gaussValuationHenselData)
    (hG : GoodReductionPlaceExists) : scaledChartsAwayFromFinite := by
  intro hValuationLe _ hDiscrAux _ g M hM L _ _ F _ _ ρ δ hρ hHomogRel halg hStepError
  obtain ⟨transBasis, hind, hint⟩ := hA L (thetaFunctionField hM ρ) g _ (thetaRatio2 hM ρ)
    adjoin_thetaRatio_eq_top hStepError
  obtain ⟨u, hu⟩ : ∃ u : Fin g → thetaFunctionField hM ρ,
      u = fun j => ∑ c, algebraMap L _ (transBasis j c) * thetaRatio2 hM ρ c := ⟨_, rfl⟩
  rw [← hu] at hind hint
  let a' : Fin (g + 1) → ThetaCharacteristic g M → L :=
    Fin.cons (fun c => if c = zeroCharacteristic hM then 1 else 0) transBasis
  have hSumOne : ∑ c, algebraMap L (thetaFunctionField hM ρ) (a' 0 c) * thetaRatio2 hM ρ c = 1 :=
    sum_indicator_thetaRatio_eq_one hρ
  have hSumRel : ∀ i, ∑ c, algebraMap L (thetaFunctionField hM ρ) (a' i.succ c) *
      thetaRatio2 hM ρ c = u i := fun i => by simp [a', hu]
  have hu' : (fun i : Fin g => linearThetaCombination hM ρ (L' := L) (K' := thetaFunctionField hM ρ)
      (a' i.succ) / linearThetaCombination hM ρ (a' 0)) = u := by
    funext i
    rw [thetaEmbed_self, thetaEmbed_self, hSumOne, div_one, hSumRel]
  have hfin : FiniteDimensional (IntermediateField.adjoin L (Set.range u))
      (thetaFunctionField hM ρ) := by
    have h := (hHomogRel L (thetaFunctionField hM ρ) a' (by simp) (by rw [hu']; exact hind)).1
    rwa [hu'] at h
  have hTransBasis : IsTranscendenceBasis L u := by
    obtain ⟨x, hx⟩ := hStepError
    exact hind.isTranscendenceBasis_of_trdeg_le_of_finite hx.cardinalMk_eq_trdeg.ge
  obtain ⟨θ, f, A, B, D, hadj, hMon, hFDeg, hRootAux, hD⟩ := hP L _ g u hind hfin
  obtain ⟨S, hS⟩ := hG L (thetaFunctionField hM ρ) g u θ f A B D (ThetaCharacteristic g M)
    (Fin g × ThetaCharacteristic g M) (thetaRatio2 hM ρ) (fun p => transBasis p.1 p.2) hTransBasis halg hadj hFDeg hD
    hint
  refine ⟨S, L, inferInstance, inferInstance, RingHom.id L, ?_⟩
  intro L' K' _ _ _ _ _ b hb j hj w' hw'
  have hbj : b = j := by
    ext x
    apply (algebraMap L' K').injective
    exact (RingHom.congr_fun hb.1 x).symm.trans (RingHom.congr_fun hj x).symm
  subst hbj
  have hc : IsCompositum2 b (algebraMap L (thetaFunctionField hM ρ)) (algebraMap L' K')
      (algebraMap (thetaFunctionField hM ρ) K') := by
    rwa [RingHom.comp_id] at hb
  obtain ⟨hIndep, hAdjoinEq, hRootMem, hf, hB', hDBound, hDAux, he, hs⟩ :=
    hS L' K' b (algebraMap _ K') hc w' hw'
  letI : Algebra L L' := b.toAlgebra
  letI : Algebra L K' := ((algebraMap (thetaFunctionField hM ρ) K').comp
    (algebraMap L (thetaFunctionField hM ρ))).toAlgebra
  haveI : IsScalarTower L (thetaFunctionField hM ρ) K' := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : IsScalarTower L L' K' := IsScalarTower.of_algebraMap_eq fun x => (RingHom.congr_fun hj x).symm
  let a'' : Fin (g + 1) → ThetaCharacteristic g M → L' := fun i c => b (a' i c)
  have hMapEq : ∀ i, linearThetaCombination hM ρ (K' := K') (a'' i) = algebraMap _ K'
      (∑ c, algebraMap L (thetaFunctionField hM ρ) (a' i c) * thetaRatio2 hM ρ c) :=
    fun i => thetaEmbed_map_eq b hj (a' i)
  have hT : (fun i : Fin g => linearThetaCombination hM ρ (K' := K') (a'' i.succ) /
      linearThetaCombination hM ρ (K' := K') (a'' 0)) = algebraMap _ K' ∘ u := by
    funext i
    rw [hMapEq, hMapEq, hSumOne, map_one, div_one, hSumRel]
    rfl
  have htop := SmoothMultiplierValuationBound.compositum_adjoin_range_eq_top b hc
  have hFinDim : FiniteDimensional (IntermediateField.adjoin L' (Set.range (algebraMap _ K' ∘ u))) K' := by
    have h := (hHomogRel L' K' a'' htop (by rw [hT]; exact hIndep)).1
    rwa [hT] at h
  obtain ⟨O, hSubMem, hRankAux, hrank⟩ := hValuationLe L' K' g (algebraMap _ K' ∘ u) w' hIndep
    (Algebra.IsAlgebraic.of_finite _ _)
  have hCombination : A.map (MvPolynomial.map b) * f.map (MvPolynomial.map b) +
      B.map (MvPolynomial.map b) * Polynomial.derivative (f.map (MvPolynomial.map b)) =
      Polynomial.C (MvPolynomial.map b D) := by
    have h := congrArg (Polynomial.map (MvPolynomial.map b)) hRootAux
    simpa [Polynomial.map_add, Polynomial.map_mul, Polynomial.derivative_map] using h
  obtain ⟨witness, hres⟩ := hU L' K' g (algebraMap _ K' ∘ u) (algebraMap _ K' θ) w'
    (f.map (MvPolynomial.map b)) (A.map (MvPolynomial.map b)) (B.map (MvPolynomial.map b))
    (MvPolynomial.map b D) O hAdjoinEq (hMon.map _) hRootMem hCombination
    (fun i d => by simpa [Polynomial.coeff_map, MvPolynomial.coeff_map] using hf i d)
    (fun i d => by simpa [Polynomial.coeff_map, MvPolynomial.coeff_map] using hB' i d)
    (fun d => by simpa [MvPolynomial.coeff_map] using hDBound d)
    (by obtain ⟨d, hd⟩ := hDAux; exact ⟨d, by simpa [MvPolynomial.coeff_map] using hd⟩)
    hSubMem hRankAux hrank
  obtain ⟨O', hOProp, hOAux⟩ := hDiscrAux L' K' g w' O (algebraMap _ K' ∘ u) hIndep hFinDim hSubMem witness hres
  refine ⟨a'', 0, 1, O', by simp, ?_, ?_, ?_, ?_⟩
  · intro i c
    refine Fin.cases ?_ (fun i => ?_) i
    · by_cases h : c = zeroCharacteristic hM <;> simp [a'', a', h]
    · simpa [a'', a'] using he (i, c)
  · rw [hMapEq, hSumOne, map_one]
    exact one_ne_zero
  · intro c
    rw [hMapEq, hSumOne, map_one, div_one, ← SetLike.mem_coe, hOProp]
    exact hs O hSubMem c
  · convert hOAux using 1
    rw [← hT]
    funext i
    simp

end ArithmeticCore.AbelianHeights2.Neron2.thetaFormIdealBound.scaledChartsAwayFromFinite

namespace ArithmeticCore.AbelianHeights2.Neron2.thetaFormIdealBound

public theorem scaled_charts_away_from_finite_holds : scaledChartsAwayFromFinite :=
  scaledChartsAwayFromFinite.of_sufficient_conditions scaledChartsAwayFromFinite.right_extension_condition_holds scaledChartsAwayFromFinite.primitive_element_discriminant
    scaledChartsAwayFromFinite.gauss_valuation_hensel_data scaledChartsAwayFromFinite.good_reduction_off_finite

end ArithmeticCore.AbelianHeights2.Neron2.thetaFormIdealBound
