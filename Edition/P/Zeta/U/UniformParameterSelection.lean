/- Reading edition
Combines band approximation, independent sites and a Chebotarev-type bound to choose
uniform constants guaranteeing that suitable data exists for all sufficiently large
parameters.
-/

module

public import P.Zeta.R.RefinedSetupPiecesAndOutputs
public import P.Zeta.C.ChebotarevStylePrimeSums
public import P.Zeta.G.GatheringConstructionFromBandApproximants
public import P.Zeta.D.DyadicSplitPrimeExistence
public import P.Zeta.P.PlaceFrobeniusExistence
public import P.Zeta.R.RingHomAndPlaceCounting
public import P.Zeta.P.PrimeGridParameterBounds
public import P.Zeta.R.RefinedGridPointBounds
public import P.Zeta.B.BoundedHeightTransferSites
public import P.Zeta.A.AuxiliaryScaleBounds
public import P.Zeta.L.LargeScaleHierarchyBounds
public import P.Zeta.Q.QuantitativeApproximationMonotonicity
public import P.Zeta.A.AuxiliaryPrimeAndScaleBounds

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace ZetaTheory

open ZeroEstimates ZeroEstimates.Field AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]


open PrimeScaleAux

open Classical in
theorem exists_uniform_constants_nonempty (hH : ZeroEstimates.Field.Quantitative2.BandApproximantExists L) (hR : ExistsIndependentSites L) (hC : ChebotarevEquidistributed (frobeniusShare L)) :
    ∃ K₀ Q cH : ℕ, ∀ (β₀ A a : ℝ), 0 < β₀ → β₀ ≤ 1 / 10 → 12 ≤ A → 0 ≤ a → ∀ bound5 : ℕ,
    ∃ windowProfileFamily2 upperExponent c₁ : ℕ, ∀ c : ℕ, c₁ ≤ c → ∀ B : ℝ, ∃ x₀ : ℝ,
    ∀ Support2 : ZeroDensityData L β₀ A a c B, x₀ ≤ Support2.x → 1 ≤ Support2.I → Nonempty (RefinedSetup Support2 K₀ Q cH windowProfileFamily2 bound5 upperExponent) := by
  obtain ⟨Q, hQp, hQCondition, hQSpec⟩ := exists_prime_ge_five_not_dvd_discr L
  obtain ⟨k0, hKZeroSpec⟩ := exists_approximant_constant L hH 20
  obtain ⟨powerExponent, hExponentBound, hScaleInv⟩ := exists_symmetry_transfer_sites hR
  obtain ⟨X₀, hXZero⟩ := exists_split_prime_in_dyadic hC
  refine ⟨max Q (NumberField.discr L).natAbs, Q, max k0 1, ?_⟩
  intro β₀ A a hβ₀ hBetaZeroAux hA ha bound5
  have hOneLeAutCard : 1 ≤ Fintype.card (L ≃ₐ[ℚ] L) := Fintype.card_pos
  obtain ⟨c', hCPrimeBound, hCPrimeSpec⟩ := ZetaTheory.RealizationSystem.exists_gathering_of_band_approximants hH (bound5 + 8) (by omega)
  have hScaledExponentLeCeil : 5 * ((bound5 + 2 : ℕ) : ℝ) * powerExponent + 1 ≤ ((5 * (bound5 + 2) * ⌈powerExponent⌉₊ + 1 : ℕ) : ℝ) := by
    have := Nat.le_ceil powerExponent
    push_cast
    nlinarith
  obtain ⟨xBase, hThresholdSpec⟩ := exists_scale_hierarchy_bounds a ha (max k0 1) (Fintype.card (L ≃ₐ[ℚ] L)) (bound5 + 2)
    (5 * (bound5 + 2) * ⌈powerExponent⌉₊ + 1) c' (bound5 + 8) bound5 powerExponent hExponentBound (by omega) (by omega) rfl hCPrimeBound hScaledExponentLeCeil
  refine ⟨bound5 + 2, 5 * (bound5 + 2) * ⌈powerExponent⌉₊ + 1, max xBase (max k0 1), fun c hc B => ?_⟩
  obtain ⟨xP, hxp⟩ := hThresholdSpec c (le_of_max_le_left hc) B
  obtain ⟨xThreshold, hxs⟩ := scaleBoundZ_asymptotic_bounds a ha (max k0 1) (Fintype.card (L ≃ₐ[ℚ] L)) (max Q (NumberField.discr L).natAbs)
    hOneLeAutCard powerExponent B
  obtain ⟨xG, hxg⟩ := primeAlignedGrid_bounds a ha
  obtain ⟨xT, hxt⟩ := refinedGridPoint_bounds a ha
  refine ⟨max (max (max xP xThreshold) (max xG xT)) (max X₀ 100), fun Support2 hx hI => ?_⟩
  simp only [max_le_iff] at hx
  obtain ⟨⟨⟨hXBase, hxs'⟩, hXGridBound, hXThreshold⟩, hNoNondegenerate, hHundredBound⟩ := hx
  have hS := Support2.hSieve2
  have hx1 : (1 : ℝ) ≤ Support2.x := by linarith
  have hx0 : (0 : ℝ) < Support2.x := by linarith
  have hcpos : 1 ≤ c := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hc)
  have hOneLeT : (1 : ℝ) ≤ Support2.sc.T := by linarith [Support2.sc.hundred_le_T]
  have hOneLeH : (1 : ℝ) ≤ Support2.h := le_trans (one_le_pow₀ hOneLeT) hS.hPowLeH
  have hHPos : (0 : ℝ) < Support2.h := by linarith
  have hOneLeHT : (1 : ℝ) ≤ Support2.h * Support2.sc.T := by nlinarith
  have hOneLeLo : (1 : ℝ) ≤ Support2.sc.lo := le_trans (one_le_pow₀ hOneLeHT) hS.lamLower
  have hLoLeY : Support2.sc.lo ≤ Support2.sc.Y := by
    obtain ⟨P, hP⟩ : Support2.sc.ω.S.Nonempty := by
      by_contra hNonzero
      rw [Finset.not_nonempty_iff_eq_empty] at hNonzero
      have := Support2.sc.ω.weightSum3
      rw [hNonzero, Finset.sum_empty] at this
      exact zero_ne_one this
    exact le_trans (Support2.sc.bounded2 P hP).1 (Support2.sc.bounded2 P hP).2
  have hOneLeExponent : (1 : ℝ) ≤ primeBaseExponent a (max k0 1) := by
    unfold primeBaseExponent
    have : (0 : ℝ) ≤ ((max k0 1 : ℕ) : ℝ) := Nat.cast_nonneg _
    nlinarith
  have hXZeroLeXPow : X₀ ≤ Support2.x ^ primeBaseExponent a (max k0 1) := by
    refine le_trans hNoNondegenerate ?_
    calc Support2.x = Support2.x ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ Support2.x ^ primeBaseExponent a (max k0 1) := Real.rpow_le_rpow_of_exponent_le hx1 hOneLeExponent
  obtain ⟨q₀, hQZeroPrime, hQZeroCondition, hQZeroAux, hQZeroSpec⟩ := hXZero _ hXZeroLeXPow
  obtain ⟨hZLePow, hHundredLeZ, hXBound, hBoxBoundPowTenLeZ, hQ1, hZ, hTenExponentLeZ, hQ0Large, hxq, hQ3_2, hQ4_2, hQ2_2, hScale14, hQScale⟩ :=
    hxs Support2.x hxs' Support2.sc.lo Support2.sc.Y Support2.w.supportedSet Support2.q q₀ hOneLeLo hLoLeY hS.hLogBound18 hS.scale_le_S Support2.xsq_le_log (Nat.cast_pos.2 (Nat.pos_of_ne_zero Support2.qNeZero.out)) hQZeroAux hQZeroSpec
  have hCapacity : 10 * powerExponent * max Support2.w.supportedSet 1 ≤ scaleBoundZ (Fintype.card (L ≃ₐ[ℚ] L)) q₀ Support2.x a := by
    rwa [abs_of_pos (by linarith : (0 : ℝ) < powerExponent)] at hTenExponentLeZ
  set Z := scaleBoundZ (Fintype.card (L ≃ₐ[ℚ] L)) q₀ Support2.x a with blockMatrix
  obtain ⟨hTFirst, hTPowTwenty, hTAux, hAddMem, hScaleCondition, hScaleMonoPremise, hB2_3, hNLog, hB1, hTLeB, hBAux, hBFurtherBound, hB3_2, hThetaAux, hγ, hβ₁⟩ :=
    hxp Support2.x Support2.sc.T Support2.h Support2.sc.lo Support2.sc.Y Support2.sc.ω.Λ Support2.w.supportedSet Z hXBase hS.hundred_le_T hS.hPowLeH hS.lamLower hS.lambdaLe hLoLeY
      hS.hLogBound18 hXBound hZLePow hCapacity
  have hOneLeZ : (1 : ℝ) ≤ Z := by linarith
  have hZLeZPow : Z ≤ Z ^ (bound5 + 2) := le_self_pow₀ hOneLeZ (by omega)
  have hHundredLeZPow : (100 : ℝ) ≤ Z ^ (bound5 + 2) := le_trans hHundredLeZ hZLeZPow
  have hBoxBoundPowTenLeZPow : Support2.w.supportedSet ^ 10 ≤ Z ^ (bound5 + 2) := le_trans hBoxBoundPowTenLeZ hZLeZPow
  have hn1 : 1 ≤ ⌈Z⌉₊ := Nat.one_le_iff_ne_zero.mpr (by positivity)
  obtain ⟨c'', sc', hCAux, hOmega, hLo, hY', hn', hT', hEBound, hτ', hG', ⟨ℛ⟩⟩ :=
    hCPrimeSpec Support2.w Support2.sc (Z ^ (bound5 + 2)) ⌈Z⌉₊ (Support2.h * Support2.x * Z ^ (bound5 + 2))
      (ZeroEstimates.Field.Quantitative2.Setup2.HasVanishingLift.mono (w := Support2.w) hB2_3 hS.hActive2) hS.tauLe hS.lowerBound4 hHundredLeZPow hBoxBoundPowTenLeZPow hTAux hn1 hNLog
      hB1 hTLeB hBAux
  have hZPowPos : (0 : ℝ) < Z ^ (bound5 + 2) := lt_of_lt_of_le one_pos (le_trans hOneLeZ hZLeZPow)
  have hZPos : (0 : ℝ) < Z := lt_of_lt_of_le one_pos hOneLeZ
  have he'' : sc'.e = (sc'.T ^ (bound5 + 8))⁻¹ := by rw [hEBound, hT']
  have hEtaPos : 0 < Support2.η := lt_of_lt_of_le (Real.rpow_pos_of_pos hx0 _) Support2.hEtaLower4
  have hCeilGe : Support2.x ^ 6 ≤ ((⌈Support2.x ^ 6⌉₊ : ℕ) : ℝ) := Nat.le_ceil _
  have hCeilLe3 : ((⌈Support2.x ^ 6⌉₊ : ℕ) : ℝ) ≤ Support2.x ^ 7 := by
    have h1 : ((⌈Support2.x ^ 6⌉₊ : ℕ) : ℝ) < Support2.x ^ 6 + 1 := Nat.ceil_lt_add_one (by positivity)
    have hOneLeXPowSix : (1 : ℝ) ≤ Support2.x ^ 6 := one_le_pow₀ hx1
    have h2 : Support2.x ^ 6 + 1 ≤ Support2.x ^ 7 := by
      rw [pow_succ]
      have h7 : Support2.x ^ 6 * 2 ≤ Support2.x ^ 6 * Support2.x := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      linarith
    linarith
  have hCeilPos : (0 : ℝ) < ((⌈Support2.x ^ 6⌉₊ : ℕ) : ℝ) := lt_of_lt_of_le (by positivity) hCeilGe
  have hCeilPosNat : 0 < ⌈Support2.x ^ 6⌉₊ := by exact_mod_cast hCeilPos
  have hXNegSixEqInv : Support2.x ^ (-6 : ℝ) = (Support2.x ^ 6)⁻¹ := by rw [Real.rpow_neg hx0.le]; norm_cast
  have hXNegSevenEqInv : Support2.x ^ (-7 : ℝ) = (Support2.x ^ 7)⁻¹ := by rw [Real.rpow_neg hx0.le]; norm_cast
  have hEtaDivGe : Support2.η * Support2.x ^ (-7 : ℝ) ≤ Support2.η / ((⌈Support2.x ^ 6⌉₊ : ℕ) : ℝ) := by
    rw [hXNegSevenEqInv, ← div_eq_mul_inv]
    exact div_le_div_of_nonneg_left hEtaPos.le hCeilPos hCeilLe3
  have hEtaDivLe : Support2.η / ((⌈Support2.x ^ 6⌉₊ : ℕ) : ℝ) ≤ Support2.η * Support2.x ^ (-6 : ℝ) := by
    rw [hXNegSixEqInv, ← div_eq_mul_inv]
    exact div_le_div_of_nonneg_left hEtaPos.le (by positivity) hCeilGe
  have hEtaDivCeilPos : 0 < Support2.η / ((⌈Support2.x ^ 6⌉₊ : ℕ) : ℝ) := div_pos hEtaPos hCeilPos
  have hEtaDivSmall : Support2.η / ((⌈Support2.x ^ 6⌉₊ : ℕ) : ℝ) ≤ 1 / 50 :=
    le_trans (div_le_self hEtaPos.le (by exact_mod_cast hCeilPosNat)) Support2.etaLe
  have hK₁ : ((⌈Support2.x ^ 6⌉₊ * Support2.K : ℕ) : ℝ) * (Support2.η / ((⌈Support2.x ^ 6⌉₊ : ℕ) : ℝ)) = Real.log Support2.x := by
    rw [← Support2.primeField]; push_cast; field_simp
  obtain ⟨hxtA, hQZeroPowTenLeZ, hxtC, hxtD⟩ := hxt Support2.x hXThreshold Support2.η (Support2.η / ((⌈Support2.x ^ 6⌉₊ : ℕ) : ℝ)) Support2.h Z q₀
    (⌈Support2.x ^ 6⌉₊ * Support2.K) hHPos hEtaDivCeilPos hEtaDivSmall Support2.hEtaLower4 hEtaDivGe hK₁ hxq hQ3_2
  have hOneLeQZero : (1 : ℝ) ≤ q₀ := le_trans hx1 hxq
  have hOneLeXScaledPow : (1 : ℝ) ≤ Support2.x ^ (4 * (a + 30)) := Real.one_le_rpow hx1 (by linarith)
  have hQ0Cube : (q₀ : ℝ) ^ 3 ≤ Z := by
    have h3 : (q₀ : ℝ) ^ 3 ≤ (q₀ : ℝ) ^ 10 := pow_le_pow_right₀ hOneLeQZero (by norm_num)
    have hQPowTenLeMulXPow : (q₀ : ℝ) ^ 10 ≤ (q₀ : ℝ) ^ 10 * Support2.x ^ (4 * (a + 30)) :=
      le_mul_of_one_le_right (by positivity) hOneLeXScaledPow
    linarith
  have hQZeroSqLeZ : (q₀ : ℝ) ^ 2 ≤ Z := le_trans (pow_le_pow_right₀ hOneLeQZero (by norm_num)) hQ0Cube
  have hHMulXNonneg : 0 ≤ Support2.h * Support2.x := by positivity
  have hApplyGridPoint : ∀ g : ExtendedGridPoint, (g.K : ℝ) ≤ Z → Real.exp (g.K * g.η) ≤ Z → Support2.h * Support2.x / (Real.exp 1 * Z) ≤ g.β →
      g.β ≤ Support2.h * Support2.x → Support2.w.HasBalancedWitness (bound5 + 8) sc' g := by
    intro g hK hE hb1 hb2
    obtain ⟨hBetaFirst, hBeta2_2, hBetaLeLo, hBetaAux, -, -⟩ := hβ₁ g.β hb1 hb2
    have hScaleMono := ZeroEstimates.Field.Quantitative2.Setup2.HasVanishingLift.mono (w := Support2.w) hScaleMonoPremise hS.hActive2
    have hw : GridParameters (bound5 + 8) sc' g sc'.T := by
      unfold ZeroEstimates.GridParameters
      rw [hT', hLo, hY', hOmega]
      exact ⟨le_trans hK hZLeZPow, le_trans hE hZLeZPow, hBeta2_2, hBetaLeLo, hBetaAux, hS.lowerBound4, hScaleMono.has_uniform_box_bound, hS.tauLe⟩
    refine ⟨⟨⟨le_of_eq he'', ?_⟩, hw⟩, hw, ?_, ?_⟩
    · rw [hτ']
      exact inv_anti₀ (pow_pos hZPowPos _) (le_trans (pow_le_pow_right₀ (le_trans hOneLeZ hZLeZPow) hCAux) hBetaFirst)
    · rw [hT', hOmega, hLo]; exact hScaleMono
    · rw [hT']; exact hBoxBoundPowTenLeZPow
  obtain ⟨cp, hcp⟩ := hScaleInv Support2.w.toLocalExpansionData Support2.w.supportedSet Support2.w.m0 Support2.w.growthBound4
  obtain ⟨s, hs, hscard⟩ := exists_finset_places_card_le (L := L) (q₀ ^ 2)
  have hQLeMaxDiscr : Q ≤ max Q (NumberField.discr L).natAbs := le_max_left _ _
  have hQ0Gt : max Q (NumberField.discr L).natAbs < q₀ := by exact_mod_cast hQ0Large
  have hQ0Sq : q₀ ≤ q₀ ^ 2 := Nat.le_self_pow (by norm_num) _
  have hmem : ∀ p : Place2 L, p ∈ s.filter (fun p : Place2 L => max Q (NumberField.discr L).natAbs < (p.1.P : ℕ) ∨
      (p.1.P : ℕ) = Q) ↔ (max Q (NumberField.discr L).natAbs < (p.1.P : ℕ) ∧ (p.1.P : ℕ) ≤ q₀ ^ 2) ∨
      (p.1.P : ℕ) = Q := by
    intro p
    rw [Finset.mem_filter, hs]
    constructor
    · rintro ⟨h1, h2 | h2⟩
      · exact Or.inl ⟨h2, h1⟩
      · exact Or.inr h2
    · rintro (⟨h1, h2⟩ | h2)
      · exact ⟨h2, Or.inl h1⟩
      · exact ⟨by omega, Or.inr h2⟩
  set supp := s.filter (fun p : Place2 L => max Q (NumberField.discr L).natAbs < (p.1.P : ℕ) ∨ (p.1.P : ℕ) = Q)
    with hsupp
  have hFiveLeSuppPrime : ∀ p ∈ supp, 5 ≤ (p.1.P : ℕ) := by
    intro p hp
    rcases (hmem p).1 hp with ⟨h1, -⟩ | h2 <;> omega
  have hleq : ∀ p ∈ supp, (p.1.P : ℕ) ≤ q₀ ^ 2 := fun p hp => (hs p).1 (Finset.mem_filter.1 hp).1
  have hGridForSupp := fun (p : Place2 L) (hp : p ∈ supp) =>
    hxg Support2.x hXGridBound Support2.h Z q₀ (p.1.P : ℕ) hHPos (hFiveLeSuppPrime p hp) (hleq p hp) hxq hQ3_2
  have hQZeroFactorPos : 0 < scaledProductDivCube Support2.h Support2.x q₀ := by unfold scaledProductDivCube; positivity
  have hLowerEst : Support2.h * Support2.x / (Real.exp 1 * Z) ≤ scaledProductDivCube Support2.h Support2.x q₀ := by
    unfold scaledProductDivCube
    refine div_le_div_of_nonneg_left hHMulXNonneg (by positivity) ?_
    have : Z ≤ Real.exp 1 * Z := le_mul_of_one_le_left hZPos.le (by linarith [Real.add_one_le_exp (1 : ℝ)])
    linarith
  have hUpperEst : scaledProductDivCube Support2.h Support2.x q₀ ≤ Support2.h * Support2.x := by
    unfold scaledProductDivCube
    exact div_le_self hHMulXNonneg (one_le_pow₀ hOneLeQZero)
  have hBoundT : ((bound5 + 8 : ℕ) : ℝ) ≤ sc'.T := by
    rw [hT']; exact le_trans (by exact_mod_cast hCPrimeBound) hB3_2
  have hLeExpTPowFive : ∀ y : ℝ, y ≤ Z → y ≤ Real.exp (sc'.T ^ 5) := by
    intro y hy
    have h1 : Z ≤ sc'.T ^ 5 := by
      rw [hT']
      exact le_trans hZLeZPow (le_self_pow₀ (le_trans hOneLeZ hZLeZPow) (by norm_num))
    linarith [Real.add_one_le_exp (sc'.T ^ 5)]
  have hWExp : Support2.w.supportedSet ≤ Real.exp (sc'.T ^ 5) := by
    refine hLeExpTPowFive _ (le_trans (le_max_left _ 1) (le_trans ?_ hCapacity))
    have : (1 : ℝ) ≤ 10 * powerExponent := by linarith
    have h0 : (0 : ℝ) ≤ max Support2.w.supportedSet 1 := le_trans zero_le_one (le_max_right _ _)
    exact le_mul_of_one_le_left h0 this
  have hGExp : sc'.G ≤ Real.exp (sc'.T ^ 5) := by
    rw [hG', hT']
    have hc : (Z ^ (bound5 + 2)) ^ c'' ≤ (Z ^ (bound5 + 2)) ^ c' := pow_le_pow_right₀ (le_trans hOneLeZ hZLeZPow) hCAux
    calc Support2.h * Support2.x * Z ^ (bound5 + 2) * (Z ^ (bound5 + 2)) ^ c''
        ≤ Support2.h * Support2.x * Z ^ (bound5 + 2) * (Z ^ (bound5 + 2)) ^ c' :=
          mul_le_mul_of_nonneg_left hc (mul_nonneg hHMulXNonneg hZPowPos.le)
      _ = Support2.h * Support2.x * (Z ^ (bound5 + 2)) ^ (c' + 1) := by ring
      _ ≤ _ := hBFurtherBound
  let G : ∀ p : Place2 L, p ∈ supp → ExtendedGridPoint := fun p hp =>
    primeAlignedGrid Support2.x a Support2.h q₀ (p.1.P : ℕ) hQZeroFactorPos (hGridForSupp p hp).1 (hGridForSupp p hp).2.1
  have hGood4 : ∀ p (hp : p ∈ supp), Support2.w.HasBalancedWitness (bound5 + 8) sc' (G p hp) := fun p hp =>
    hApplyGridPoint _ (hGridForSupp p hp).2.2.2.2.2.2.2.1 (hGridForSupp p hp).2.2.2.2.2.2.2.2.1 hLowerEst hUpperEst
  have hBetaT3 : ∀ g : ExtendedGridPoint, g.β ≤ Support2.h * Support2.x → g.β * sc'.T ≤ Support2.h * Support2.x * Z ^ (bound5 + 2) := by
    intro g hg
    rw [hT']
    exact mul_le_mul_of_nonneg_right hg hZPowPos.le
  have hExistsS : ∀ p : Place2 L, ∃ S : ImportedHeightTransferSite Support2.w.toLocalExpansionData cp p, ∀ hp : p ∈ supp,
      S.len ≤ Real.exp ((sc'.T ^ 5) ^ powerExponent * powerExponent) ∧
      Indep S (gatheredPairSet ℛ (G p hp)) ((G p hp).β * Z).toNNReal sc'.T
        (powerExponent * max Support2.w.supportedSet 1 * sc'.T ^ 2 * (10 * (sc'.e * sc'.T ^ 2))) := by
    intro p
    by_cases hp : p ∈ supp
    · obtain ⟨hA1, hASecond⟩ := (hβ₁ _ hLowerEst hUpperEst).2.2.2.2
      obtain ⟨S, h1, h2⟩ := exists_transferSite_at_scaling ℛ hExponentBound hcp p (G p hp) Z (by omega) hBoundT he''
        (by rw [hLo, hY']; exact hLoLeY) (hGood4 p hp) (hBetaT3 _ hUpperEst) hA1 (by rw [hT']; exact hASecond) hGExp hWExp
      exact ⟨S, fun _ => ⟨h1, h2⟩⟩
    · exact ⟨(nonempty_height_transfer_site hcp p).some, fun h => absurd h hp⟩
  have hQZeroPos : (0 : ℝ) < q₀ := by linarith
  have hu : (0 : ℝ) < (q₀ : ℝ) ^ Support2.sc.n * Support2.sc.lo ^ 3 := mul_pos (pow_pos hQZeroPos _) (pow_pos (by linarith) _)
  have hQZeroPowMulLoCubeLeQ : (q₀ : ℝ) ^ Support2.sc.n * Support2.sc.lo ^ 3 ≤ Support2.q := by rw [hS.n_eq]; exact hQScale
  obtain ⟨r', hRPrimeCondition, hRPrimeSpec⟩ := exists_pow_mul_bracket (by omega : 2 ≤ Q) hu hQZeroPowMulLoCubeLeQ
  have hℓ : 0 ≤ Real.exp ((sc'.T ^ 5) ^ powerExponent * powerExponent) := (Real.exp_pos _).le
  have hcard : (supp.card : ℝ) ≤ Z := by
    have h1 : (supp.card : ℝ) ≤ s.card := by exact_mod_cast Finset.card_filter_le _ _
    have h2 : (Module.finrank ℚ L : ℝ) = Fintype.card (L ≃ₐ[ℚ] L) := by
      rw [← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank]
    have h3 := hscard
    rw [h2] at h3
    push_cast at h3
    linarith
  have hChooseLe : doubleLowerThreshold (fun p => Classical.choose (hExistsS p)) supp ≤
      Real.exp (Z ^ (5 * (bound5 + 2) * ⌈powerExponent⌉₊ + 1)) := by
    have h1 := sum_bound_le_card_log_mul_len (fun p => Classical.choose (hExistsS p)) supp hℓ (M := (q₀ : ℝ) ^ 2)
      (fun p hp => by exact_mod_cast hleq p hp) (fun p hp => ((Classical.choose_spec (hExistsS p)) hp).1)
    refine le_trans h1 (le_trans ?_ hThetaAux)
    have hLogQSqMulExpNonneg : 0 ≤ Real.log ((q₀ : ℝ) ^ 2) * Real.exp ((sc'.T ^ 5) ^ powerExponent * powerExponent) :=
      mul_nonneg (Real.log_nonneg (one_le_pow₀ hOneLeQZero)) hℓ
    calc (supp.card : ℝ) * (Real.log ((q₀ : ℝ) ^ 2) * Real.exp ((sc'.T ^ 5) ^ powerExponent * powerExponent))
        ≤ Z * (Z * Real.exp ((sc'.T ^ 5) ^ powerExponent * powerExponent)) :=
          mul_le_mul hcard (mul_le_mul_of_nonneg_right hScale14 hℓ) hLogQSqMulExpNonneg hZPos.le
      _ = Z ^ 2 * Real.exp (((Z ^ (bound5 + 2)) ^ 5) ^ powerExponent * powerExponent) := by rw [hT']; ring
  refine ⟨{
    I_pos := hI
    hAOne8 := hA
    ha0_2 := ha
    hBeta0Pos := hβ₀
    hBetaLe11 := hBetaZeroAux
    hQK0 := hQLeMaxDiscr
    hDiscrLe := by rw [Int.abs_eq_natAbs]; exact_mod_cast le_max_right _ _
    hNotDvd5 := hQSpec
    exists_nondegenerate_residue_approx := quantApprox_mono_right (hKZeroSpec Support2.w) (le_max_left _ _)
    hOneLeCH := le_max_right _ _
    hCHLeC := le_trans (le_max_right _ _) hc
    hXPowLeT := hAddMem
    hQPrime := hQp
    hFiveLeQ := hQCondition
    M₀ := ⌈Support2.x ^ 6⌉₊
    hMZeroPos := hCeilPosNat
    hEtaDivLower := hEtaDivGe
    hEtaDivUpper := hEtaDivLe
    q₀ := q₀
    hqZeroPrime := hQZeroPrime
    hValOne12 := hQZeroCondition
    hqZeroLower := hQZeroAux
    hLogQBound5 := hQZeroSpec
    Z := Z
    hZLower := le_of_eq rfl
    hZLe9 := hZLePow
    hundred_le := hHundredLeZ
    sc' := sc'
    B' := Support2.h * Support2.x * Z ^ (bound5 + 2)
    depth6 := bound5 + 8
    ℛ := ℛ
    hTPrimeEq := hT'
    n'_eq := hn'
    hOmegaPrimeEq := hOmega
    hLoPrimeEq := hLo
    Y'_eq := hY'
    scale_le_S := hBoxBoundPowTenLeZ
    hZLeNPrime := by rw [hn']; exact Nat.le_ceil _
    hLoPrimeBound := by rw [hLo]; exact hQ1
    degreeBound11 := by rw [hY']; exact hZ
    hKZeroLtQZero := hQ0Gt
    hZPowLeH := hTFirst
    hTPowLe10 := by rw [hT']; exact hTPowTwenty
    hFourLeExponent := by omega
    e'_eq := he''
    power_bound := by
      calc Support2.sc.e ≤ (Support2.sc.T ^ c)⁻¹ := hS.power_bound
        _ ≤ ((Z ^ (bound5 + 2)) ^ (bound5 + 8 + 2))⁻¹ := hScaleCondition
        _ = sc'.e / sc'.T ^ 2 := by rw [hEBound, hT', pow_add, mul_inv, div_eq_mul_inv]
    gridPoint := refinedGridPoint Support2.x (Support2.η / ((⌈Support2.x ^ 6⌉₊ : ℕ) : ℝ)) Support2.h q₀ (⌈Support2.x ^ 6⌉₊ * Support2.K) hHPos hEtaDivCeilPos hEtaDivSmall
    gridOffset := shiftStepCount Support2.x (Support2.η / ((⌈Support2.x ^ 6⌉₊ : ℕ) : ℝ)) q₀
    hGridEtaEq := rfl
    hGridBetaEq := rfl
    hGridBetaLower := hxtA
    hGridBetaUpper := hQZeroPowTenLeZ
    hGridAdmissible := by
      refine hApplyGridPoint _ hxtC hxtD (le_trans ?_ hxtA) (le_trans hQZeroPowTenLeZ (div_le_self hHMulXNonneg (one_le_pow₀ hOneLeQZero)))
      refine div_le_div_of_nonneg_left hHMulXNonneg (by positivity) ?_
      exact mul_le_mul_of_nonneg_left hQZeroSqLeZ (Real.exp_pos 1).le
    hBetaTLeBPrime := hBetaT3 _ (le_trans hQZeroPowTenLeZ (div_le_self hHMulXNonneg (one_le_pow₀ hOneLeQZero)))
    hGridKEq := rfl
    cp := cp
    chain2 := fun p => Classical.choose (hExistsS p)
    supp := supp
    mem_supp := hmem
    β := scaledProductDivCube Support2.h Support2.x q₀
    β_eq := rfl
    γ := powerExponent * max Support2.w.supportedSet 1 * sc'.T ^ 2 * (10 * (sc'.e * sc'.T ^ 2))
    pl := fun p hp => {
      primeBound := hFiveLeSuppPrime p hp
      pow_le := by
        rw [card_basisIndex_eq_card_galois Support2.w.toLocalExpansionData]
        refine le_trans (pow_le_pow_left₀ (Nat.cast_nonneg _) ?_ _) hQ4_2
        exact_mod_cast hleq p hp
      Frame2 := Classical.choose (exists_frob_at_place p)
      frob := Classical.choose_spec (exists_frob_at_place p)
      g := G p hp
      width_params_exist := hGood4 p hp
      hAdmit := hBetaT3 _ hUpperEst
      hKLe12 := (hGridForSupp p hp).2.2.2.2.2.2.2.1
      scaled_bound_le := (hGridForSupp p hp).2.2.2.2.2.2.2.2.1
      N₁ := gridStepFactor Support2.x a
      m₁ := primeLogSteps Support2.x a (p.1.P : ℕ)
      index7 := totalGridSteps Support2.x a q₀ (p.1.P : ℕ)
      hFiberCondition := (hGridForSupp p hp).2.2.1
      hFiberBound2 := (hGridForSupp p hp).2.2.2.1
      hFiberRange := (hGridForSupp p hp).2.2.2.2.1
      hFiberEstimate := (hGridForSupp p hp).2.2.2.2.2.1
      clippedFloor := (hGridForSupp p hp).2.2.2.2.2.2.1
      primeField := rfl
      υ := primePowerThreshold Support2.sc.lo (p.1.P : ℕ)
      hLoLower := by rw [hLo]; exact (primePowerThreshold_bounds hOneLeLo (by have := hFiveLeSuppPrime p hp; omega)).1
      hLoUpper := by rw [hLo]; exact (primePowerThreshold_bounds hOneLeLo (by have := hFiveLeSuppPrime p hp; omega)).2
      γ := powerExponent * max Support2.w.supportedSet 1 * sc'.T ^ 2 * (10 * (sc'.e * sc'.T ^ 2))
      hRadiusPos5 := by
        have h1 : (0 : ℝ) < max Support2.w.supportedSet 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
        have h2 : (0 : ℝ) < sc'.T := by rw [hT']; exact hZPowPos
        have h3 : (0 : ℝ) < sc'.e := by rw [he'']; positivity
        have h4 : (0 : ℝ) < powerExponent := by linarith
        positivity
      indep := ((Classical.choose_spec (hExistsS p)) hp).2 }
    hPlanBetaEq := fun _ _ => rfl
    hPlanGammaEq := fun _ _ => rfl
    hPlanNOneEq := fun _ _ => rfl
    hPlanMOneEq := fun _ _ => rfl
    hExpThreshold := fun p hp => (hGridForSupp p hp).2.2.2.2.2.2.2.2.2.1
    hPrevExpLt := fun p hp => (hGridForSupp p hp).2.2.2.2.2.2.2.2.2.2
    hPlanWithinBounds := fun p hp => ⟨by show bound5 ≤ bound5 + 8; omega,
      by show Z ^ bound5 ≤ sc'.T; rw [hT']; exact pow_le_pow_right₀ hOneLeZ (by omega),
      by
        show powerExponent * max Support2.w.supportedSet 1 * sc'.T ^ 2 * (10 * (sc'.e * sc'.T ^ 2)) ≤ (sc'.T ^ bound5)⁻¹
        rw [hEBound, hT']; exact hγ⟩
    logHeight_le_bound := hChooseLe
    r' := r'
    hqLower2 := by rw [mul_assoc]; exact hRPrimeCondition
    hqUpper := by rw [mul_assoc]; exact hRPrimeSpec }⟩

end ZetaTheory
