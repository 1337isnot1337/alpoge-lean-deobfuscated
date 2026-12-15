/- Reading edition
Evaluates an explicit rational function at a Laurent expansion and combines extension
degree and reduction results to establish good genus reduction for covers of the sextic
family.
-/

import P.GeometricBounds.C.CurveArithmeticStatementsAndAssembly

noncomputable section

namespace ArithmeticCore.MilnorWood2.Algebra3

open NumberField Module Polynomial MeasureTheory Height IntermediateField Filter
open scoped LaurentSeries ENNReal Real
open ArithmeticCore.MilnorWood2.Field ArithmeticCore.MilnorWood2.Genus2

namespace SexticCoverConstruction

def embedNumerator {R : Type} [CommRing R] (t x y : R) : R :=
  (5 * t ^ 2 - 6 * t + 5) * x ^ 4 - (18 * t ^ 2 - 12 * t + 2) * x ^ 3 +
    (27 * t ^ 2 - 18 * t + 3) * x ^ 2 - (20 * t ^ 2 - 12 * t) * x + 6 * t ^ 2 -
      ((2 * t - 2) * x - 2 * t) * y

def den {R : Type} [CommRing R] (t x : R) : R := (t - 3) ^ 2 * x ^ 4

theorem embed_eq_numerator_div_den {K : Type} [Field K] (t x y : K) : quarticRationalFunction t x y = embedNumerator t x y / den t x := rfl

theorem map_discriminant_estimates_le_bound {R S F : Type} [CommRing R] [CommRing S] [FunLike F R S] [RingHomClass F R S]
    (φ : F) (t x y : R) :
    φ (embedNumerator t x y) = embedNumerator (φ t) (φ x) (φ y) := by
  simp only [embedNumerator, map_sub, map_add, map_mul, map_pow, map_ofNat]

theorem map_den {R S F : Type} [CommRing R] [CommRing S] [FunLike F R S] [RingHomClass F R S]
    (φ : F) (t x : R) :
    φ (den t x) = den (φ t) (φ x) := by
  simp only [den, map_sub, map_mul, map_pow, map_ofNat]

theorem map_sexticFamily_intCast (κ : Type) [Field κ] (t : ℕ) :
    (sexticFamily (t : ℤ)).map (Int.castRingHom κ) = sexticFamily (t : κ) := by
  simp [sexticFamily]

theorem ofPowerSeries_coeff_neg {k : Type} [Field k] (q : PowerSeries k) (n : ℤ) (hn : n < 0) :
    (HahnSeries.ofPowerSeries ℤ k q).coeff n = 0 := by
  rw [HahnSeries.ofPowerSeries_apply]
  apply HahnSeries.embDomain_of_notMem_range
  rintro ⟨m, rfl⟩
  simp at hn
  omega

theorem ofPowerSeries_coeff_zero2 {k : Type} [Field k] (q : PowerSeries k) :
    (HahnSeries.ofPowerSeries ℤ k q).coeff 0 = PowerSeries.constantCoeff q := by
  have h0 := HahnSeries.ofPowerSeries_apply_coeff (Γ := ℤ) q 0
  simp only [Nat.cast_zero] at h0
  rw [h0, PowerSeries.coeff_zero_eq_constantCoeff_apply]

theorem order_ofPowerSeries_eq_zero {k : Type} [Field k] (q : PowerSeries k)
    (hq : PowerSeries.constantCoeff q ≠ 0) : (HahnSeries.ofPowerSeries ℤ k q).order = 0 := by
  have h0 : (HahnSeries.ofPowerSeries ℤ k q).coeff 0 ≠ 0 := by rw [ofPowerSeries_coeff_zero2]; exact hq
  refine le_antisymm (HahnSeries.order_le_of_coeff_ne_zero h0) ?_
  by_contra hlt
  rw [not_le] at hlt
  have h1 := ofPowerSeries_coeff_neg q _ hlt
  rw [HahnSeries.coeff_order_eq_zero] at h1
  exact h0 (by rw [h1]; rfl)

theorem order_zero_constant_coeff {K : Type} [Field K] [Algebra ℚ K] (t : ℕ) (x y : K) (a b : ℚ)
    (j : K →ₐ[ℚ] ℚ⸨X⸩) (h : IsLocalExpansionAt j x y a b) (hd : den (t : ℚ) a ≠ 0)
    (hn : embedNumerator (t : ℚ) a b ≠ 0) :
    (j (quarticRationalFunction (algebraMap ℚ K t) x y)).order = 0 ∧
      (j (quarticRationalFunction (algebraMap ℚ K t) x y)).coeff 0 = embedNumerator (t : ℚ) a b / den (t : ℚ) a := by
  obtain ⟨hx, hy0, hyb, hb⟩ := h
  set ι := HahnSeries.ofPowerSeries ℤ ℚ
  set w := (j y).powerSeriesPart with hw
  have hwy : ι w = j y := by
    rw [hw, LaurentSeries.ofPowerSeries_powerSeriesPart, hy0, neg_zero, HahnSeries.single_zero_one,
      one_mul]
  have hw0 : PowerSeries.constantCoeff w = b := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, hw, LaurentSeries.powerSeriesPart_coeff,
      hy0]
    simpa using hyb
  have hxs : j x = ι (PowerSeries.C a + PowerSeries.X) := by
    rw [hx, map_add, HahnSeries.ofPowerSeries_X]
    rfl
  have hjRat : j (algebraMap ℚ K t) = ι (t : PowerSeries ℚ) := by
    simp only [map_natCast]
  have hc0 : PowerSeries.constantCoeff (PowerSeries.C a + PowerSeries.X) = a := by simp
  set P := embedNumerator (t : PowerSeries ℚ) (PowerSeries.C a + PowerSeries.X) w
  set Q := den (t : PowerSeries ℚ) (PowerSeries.C a + PowerSeries.X)
  have hP : PowerSeries.constantCoeff P = embedNumerator (t : ℚ) a b := by
    rw [map_discriminant_estimates_le_bound, map_natCast, hc0, hw0]
  have hQ : PowerSeries.constantCoeff Q = den (t : ℚ) a := by
    rw [map_den, map_natCast, hc0]
  have hConstNe : PowerSeries.constantCoeff Q ≠ 0 := hQ ▸ hd
  have hjEmbed : j (quarticRationalFunction (algebraMap ℚ K t) x y) = ι (P * Q⁻¹) := by
    rw [embed_eq_numerator_div_den, map_div₀, map_discriminant_estimates_le_bound j, map_den j, hjRat, hxs, ← hwy, ← map_discriminant_estimates_le_bound ι, ← map_den ι,
      map_mul, div_eq_mul_inv]
    congr 1
    symm
    apply eq_inv_of_mul_eq_one_right
    rw [← map_mul, PowerSeries.mul_inv_cancel _ hConstNe, map_one]
  have hPQ : PowerSeries.constantCoeff (P * Q⁻¹) = embedNumerator (t : ℚ) a b / den (t : ℚ) a := by
    rw [map_mul, PowerSeries.constantCoeff_inv, hP, hQ, div_eq_mul_inv]
  refine ⟨?_, ?_⟩
  · rw [hjEmbed]
    apply order_ofPowerSeries_eq_zero
    rw [hPQ]
    exact div_ne_zero hn hd
  · rw [hjEmbed, ofPowerSeries_coeff_zero2, hPQ]

theorem inv_mem_of_residue_ne_zero {K L : Type} [Field K] [Field L] {V : ValuationSubring K} (ρ : V →+* L)
    (hρ : Function.Surjective ρ) (z : V) (hz : ρ z ≠ 0) : (z : K)⁻¹ ∈ V := by
  have hKerEq : RingHom.ker ρ = IsLocalRing.maximalIdeal V :=
    IsLocalRing.eq_maximalIdeal (RingHom.ker_isMaximal_of_surjective ρ hρ)
  have hu : IsUnit z := by
    by_contra hu
    apply hz
    rw [← RingHom.mem_ker, hKerEq, IsLocalRing.mem_maximalIdeal]
    exact hu
  obtain ⟨v, hWitness⟩ := hu.exists_right_inv
  have hv' : (z : K) * (v : K) = 1 := by
    have := congrArg Subtype.val hWitness
    simpa using this
  rw [← eq_inv_of_mul_eq_one_right hv']
  exact v.2

theorem finrank_adjoin_algebraMap_eq_mul {K K' : Type} [Field K] [Field K'] [Algebra ℚ K] [Algebra K K']
    [Algebra ℚ K'] [IsScalarTower ℚ K K'] (x : K) (d n : ℕ) (hx : finrank ℚ⟮x⟯ K = d)
    (hd : 0 < d) (hK : finrank K K' = n) (hn : 0 < n) :
    finrank ℚ⟮algebraMap K K' x⟯ K' = d * n := by
  set E := ℚ⟮x⟯
  haveI : FiniteDimensional E K := Module.finite_of_finrank_pos (by omega)
  haveI : FiniteDimensional K K' := Module.finite_of_finrank_pos (by omega)
  have h1 : finrank E K' = d * n := by rw [← Module.finrank_mul_finrank E K K', hx, hK]
  set ι := IsScalarTower.toAlgHom ℚ K K'
  have hMapEq : E.map ι = ℚ⟮algebraMap K K' x⟯ := by
    rw [IntermediateField.adjoin_map, Set.image_singleton]
    rfl
  let f : E →+* ↥(E.map ι) := (ι.toRingHom.comp (algebraMap E K)).codRestrict
    (E.map ι).toSubring (fun z => ⟨z, z.2, rfl⟩)
  have hf : Function.Bijective f := by
    refine ⟨fun a b h => ?_, fun ⟨z, hz⟩ => ?_⟩
    · apply Subtype.ext
      have := congrArg Subtype.val h
      exact ι.toRingHom.injective this
    · obtain ⟨y, hy, rfl⟩ := hz
      exact ⟨⟨y, hy⟩, rfl⟩
  have h2 : finrank (E.map ι) K' = d * n := by
    rw [← h1]
    symm
    refine Algebra.finrank_eq_of_equiv_equiv (RingEquiv.ofBijective f hf) (RingEquiv.refl K') ?_
    ext z
    rfl
  rw [hMapEq] at h2
  exact h2

theorem hasGoodGenusReduction_of_place_unit (b : CurveArithmeticPrerequisites) (regular5 : RadicalExtensionExistence) (hyp : CurveReductionExistence) (red : RadicalReductionGenus)
    (specializationCriterion : SexticCoverPowerAndGenus) (n t : ℕ) (hn : 0 < n) {K0 K' : Type} [Field K0] [Field K']
    [Algebra ℚ K0] [Algebra K0 K'] [Algebra ℚ K'] [IsScalarTower ℚ K0 K'] {x y : K0}
    (hH : IsHyperellipticPresentation (sexticFamily (t : ℚ)) x y) {w : K'}
    (hw : IsPureRadicalExtension n (quarticRationalFunction (algebraMap ℚ K0 t) x y) w) (v : FinitePlace ℚ)
    (hWitness : v (6 * n * (t * (t + 1) * (3 * t - 1) * (t - 3))) = 1) :
    HasGoodGenusReduction K' (2 * n + 1 - n.gcd 4) v.1 := by
  set N : ℤ := 6 * n * ((t : ℤ) * (t + 1) * (3 * t - 1) * (t - 3)) with hN
  have hvN : v (N : ℚ) = 1 := by
    rw [hN]
    push_cast
    exact hWitness
  have hfac : ∀ (κ : Type) [Field κ], (N : κ) ≠ 0 → (6 : κ) ≠ 0 ∧ (n : κ) ≠ 0 ∧
      (t : κ) * (t + 1) * (3 * t - 1) * (t - 3) ≠ 0 := by
    intro κ _ h
    rw [hN] at h
    push_cast at h
    obtain ⟨h', hP⟩ := mul_ne_zero_iff.mp h
    obtain ⟨hQuadNe, hn'⟩ := mul_ne_zero_iff.mp h'
    exact ⟨hQuadNe, hn', hP⟩
  have hSlotProp : ∀ (κ : Type) [Field κ], (N : κ) ≠ 0 → IsSplitEvenHyperellipticPolynomial 2 (sexticFamily (t : κ)) := by
    intro κ _ h
    obtain ⟨hQuadNe, -, hP⟩ := hfac κ h
    exact (b.extensionData κ t hQuadNe).1 hP
  have hSlotMap : IsHyperellipticPresentation ((sexticFamily (t : ℤ)).map (Int.castRingHom ℚ)) x y := by
    rw [map_sexticFamily_intCast]
    exact hH
  obtain ⟨V, κ, L, _, _, _, ρ, hxV, hyV, hfin, hNAux, hReductionBound, hModel⟩ :=
    hyp ℚ K0 (sexticFamily (t : ℤ)) N x y v (fun κ _ h => by
      have hg := hSlotProp κ h
      rw [map_sexticFamily_intCast]
      exact ⟨hg.1, hg.2.1, by rw [hg.2.2.1]; norm_num⟩) hvN hSlotMap
  rw [map_sexticFamily_intCast] at hModel
  obtain ⟨hSix, hLower22, hValLt⟩ := hfac κ hNAux
  haveI := hfin
  set xV : V := ⟨x, hxV⟩
  set yV : V := ⟨y, hyV⟩
  have hRhoXNe : ρ xV ≠ 0 := fun h0 => hReductionBound.2.2.2.1 (RingHom.mem_range.mpr ⟨0, by rw [map_zero, h0]⟩)
  have htSub3Ne : (t : L) - 3 ≠ 0 := by
    have e : (t : L) - 3 = algebraMap κ L ((t : κ) - 3) := by
      simp only [map_sub, map_natCast, map_ofNat]
    rw [e]
    exact (_root_.map_ne_zero _).mpr (right_ne_zero_of_mul hValLt)
  set denV : V := den (t : V) xV
  have hRhoDen : ρ denV = den (t : L) (ρ xV) := by
    rw [map_den]
    simp only [map_natCast]
  have hRhoDenNe : ρ denV ≠ 0 := by
    rw [hRhoDen]
    exact mul_ne_zero (pow_ne_zero _ htSub3Ne) (pow_ne_zero _ hRhoXNe)
  have hinv := inv_mem_of_residue_ne_zero ρ hReductionBound.2.1 denV hRhoDenNe
  set discV : V := embedNumerator (t : V) xV yV * ⟨(denV : K0)⁻¹, hinv⟩
  have hCoeEval2 : ((embedNumerator (t : V) xV yV : V) : K0) = embedNumerator (t : K0) x y := by
    have e := map_discriminant_estimates_le_bound V.subtype (t : V) xV yV
    simp only [map_natCast] at e
    exact e
  have hCoeDen : (denV : K0) = den (t : K0) x := by
    have e := map_den V.subtype (t : V) xV
    simp only [map_natCast] at e
    exact e
  have hDenNe : (denV : K0) ≠ 0 := fun h0 => hRhoDenNe (by rw [show denV = 0 from Subtype.ext h0, map_zero])
  have hDiscEq : (discV : K0) = quarticRationalFunction (algebraMap ℚ K0 t) x y := by
    show ((embedNumerator (t : V) xV yV : V) : K0) * (denV : K0)⁻¹ = _
    rw [hCoeEval2, embed_eq_numerator_div_den, map_natCast, ← hCoeDen, div_eq_mul_inv]
  have hRhoDisc : ρ discV = quarticRationalFunction (algebraMap κ L t) (ρ xV) (ρ yV) := by
    have hmul : discV * denV = embedNumerator (t : V) xV yV := Subtype.ext (by
      show ((embedNumerator (t : V) xV yV : V) : K0) * (denV : K0)⁻¹ * denV = _
      rw [inv_mul_cancel_right₀ hDenNe])
    have e : ρ discV = ρ (embedNumerator (t : V) xV yV) / ρ denV := by
      rw [eq_div_iff hRhoDenNe, ← map_mul, hmul]
    rw [e, map_discriminant_estimates_le_bound, hRhoDen, embed_eq_numerator_div_den]
    simp only [map_natCast]
  have hSixProdNeZero2 : 6 * ((t : κ) * (t + 1) * (3 * t - 1) * (t - 3)) ≠ 0 := mul_ne_zero hSix hValLt
  have hSpecialized3 := specializationCriterion κ L L n (t : κ) (ρ xV) (ρ yV) inferInstance hLower22 hSixProdNeZero2 hModel
  obtain ⟨L', _, _, w', hw'⟩ := regular5 L n (ρ discV) hn (by rw [hRhoDisc]; exact hSpecialized3.1)
  letI : Algebra κ L' := ((algebraMap L L').comp (algebraMap κ L)).toAlgebra
  haveI : IsScalarTower κ L L' := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have hCriterion := (specializationCriterion κ L L' n (t : κ) (ρ xV) (ρ yV) inferInstance hLower22 hSixProdNeZero2 hModel).2 w'
    (by rw [← hRhoDisc]; exact hw')
  exact red ℚ K0 K' κ L L' v.1 V ρ xV discV _ n w w' hn hReductionBound (by rw [hDiscEq]; exact hw) hw' hCriterion

end SexticCoverConstruction

theorem sextic_cover_from_prerequisites : ExplicitFamilyReduction := by
  intro b regular5 hBound hyp red specializationCriterion n t a hn ht ha
  have ht' : (13 : ℚ) ≤ t := by exact_mod_cast ht
  set discQ : ℚ := (3 * (t : ℚ) ^ 2 - 10 * t - 1) * (3 * (t : ℚ) ^ 2 + 2 * t + 3) *
    ((t : ℚ) ^ 2 + 10 * t - 3) / (32 * ((t : ℚ) - 1) ^ 3 * ((t : ℚ) + 1) ^ 2) with hbSq
  have h1 : (t : ℚ) - 1 ≠ 0 := by intro h; linarith
  have h2 : (t : ℚ) + 1 ≠ 0 := by intro h; linarith
  have h3 : (t : ℚ) - 3 ≠ 0 := by intro h; linarith
  have h4 : (t : ℚ) ^ 2 - 1 ≠ 0 := by intro h; nlinarith
  have h5 : 3 * (t : ℚ) ^ 2 + 6 * t - 1 ≠ 0 := by intro h; nlinarith
  have hQuadNe : 3 * (t : ℚ) ^ 2 - 10 * t - 1 ≠ 0 := by intro h; nlinarith
  have h7 : 3 * (t : ℚ) ^ 2 + 2 * t + 3 ≠ 0 := by intro h; nlinarith
  have hQuadNe2 : (t : ℚ) ^ 2 + 10 * t - 3 ≠ 0 := by intro h; nlinarith
  have htNe : (t : ℚ) ≠ 0 := by intro h; linarith
  have h3tSub1Ne : 3 * (t : ℚ) - 1 ≠ 0 := by intro h; linarith
  have hDegNe : discQ ≠ 0 := by
    rw [hbSq]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero hQuadNe h7) hQuadNe2)
      (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ h1)) (pow_ne_zero _ h2))
  have ha0 : a ≠ 0 := by
    rw [ha]
    exact div_ne_zero h5 (mul_ne_zero four_ne_zero h4)
  have hden : SexticCoverConstruction.den (t : ℚ) a ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ h3) (pow_ne_zero _ ha0)
  have hcov : SexticCoverConstruction.embedNumerator (t : ℚ) a discQ = SexticCoverConstruction.den (t : ℚ) a := by
    rw [ha, hbSq]
    unfold SexticCoverConstruction.embedNumerator SexticCoverConstruction.den
    field_simp
    ring
  have hb2 : discQ ^ 2 = (sexticFamily (t : ℚ)).eval a := by
    rw [ha, hbSq]
    simp only [sexticFamily, eval_mul, eval_add, eval_sub, eval_pow, eval_X, eval_C, eval_ofNat, eval_one]
    field_simp
    ring
  have hProdNe : (t : ℚ) * (t + 1) * (3 * t - 1) * (t - 3) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero htNe h2) h3tSub1Ne) h3
  obtain ⟨K0, _, _, x, y, hH⟩ := b.matching2 ℚ (sexticFamily (t : ℚ))
  have hParamCondition : IsSplitEvenHyperellipticPolynomial 2 (sexticFamily (t : ℚ)) := (b.extensionData ℚ (t : ℚ) (by norm_num)).1 hProdNe
  have hDegPos : 0 < (sexticFamily (t : ℚ)).natDegree := by rw [hParamCondition.2.2.1]; norm_num
  have hnorm : finrank ℚ⟮x⟯ K0 = 2 :=
    (b.normal ℚ K0 (sexticFamily (t : ℚ)) x y hParamCondition.1 hParamCondition.2.1 hDegPos hH).1
  obtain ⟨jMap, hj0⟩ :=
    b.forward2 ℚ K0 (sexticFamily (t : ℚ)) x y hParamCondition.1 hParamCondition.2.1 hDegPos hH a discQ hDegNe hb2
  have hnNe : (n : ℚ) ≠ 0 := by exact_mod_cast hn.ne'
  have hSixProdNeZero : 6 * ((t : ℚ) * (t + 1) * (3 * t - 1) * (t - 3)) ≠ 0 :=
    mul_ne_zero (by norm_num) hProdNe
  have hSpec := specializationCriterion ℚ K0 K0 n (t : ℚ) x y inferInstance hnNe hSixProdNeZero hH
  obtain ⟨K', _, _, w, hw⟩ := regular5 K0 n _ hn hSpec.1
  letI : Algebra ℚ K' := ((algebraMap K0 K').comp (algebraMap ℚ K0)).toAlgebra
  haveI : IsScalarTower ℚ K0 K' := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have hcg := specializationCriterion ℚ K0 K' n (t : ℚ) x y inferInstance hnNe hSixProdNeZero hH
  obtain ⟨hAction, hActionSpec⟩ := SexticCoverConstruction.order_zero_constant_coeff t x y a discQ jMap hj0 hden (hcov ▸ hden)
  obtain ⟨j', hj', -, -⟩ := hBound ℚ K0 K' n _ w jMap 1 hnNe hw one_ne_zero hAction
    (by rw [hActionSpec, hcov, div_self hden, one_pow])
  refine ⟨K', inferInstance, inferInstance, algebraMap K0 K' x, algebraMap K0 K' y, j', discQ,
    ?_, ?_, ?_, hcg.2 w hw, ?_⟩
  · have hy := hH.2.1
    rw [← SexticCoverConstruction.map_sexticFamily_intCast ℚ t, ← algebraMap_int_eq, Polynomial.aeval_map_algebraMap] at hy
    rw [← map_pow, hy, Polynomial.aeval_algebraMap_apply]
  · refine ⟨?_, ?_, ?_, hDegNe⟩ <;> rw [hj']
    exacts [hj0.1, hj0.2.1, hj0.2.2.1]
  · exact SexticCoverConstruction.finrank_adjoin_algebraMap_eq_mul x 2 n hnorm two_pos hw.2.2 hn
  · intro v hWitness
    exact SexticCoverConstruction.hasGoodGenusReduction_of_place_unit b regular5 hyp red specializationCriterion n t hn hH hw v hWitness

end ArithmeticCore.MilnorWood2.Algebra3
