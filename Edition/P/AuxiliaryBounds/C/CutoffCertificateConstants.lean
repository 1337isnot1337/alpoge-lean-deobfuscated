/- Reading edition
Collects monotonicity of decreasing profiles, cell indicator sums, band constancy of
indicators and elementary power bounds, then assembles thresholds producing certificates
for every eligible prime.
-/

module
public import P.AuxiliaryBounds.S.SphereCapPrimePowerModulusConditions
public import P.AuxiliaryBounds.Q.QuantitativeApproximantExistenceStatements
public import P.AuxiliaryBounds.R.ResidueRepresentativesAndFrobenius
public import P.AuxiliaryBounds.I.IntermediateScalingBandApproximants
public import P.AuxiliaryBounds.C.CarryLiftParameterAssembly
public import P.AuxiliaryBounds.C.CopyProfileGridProperties

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal

namespace ZeroEstimates.Field.Quantitative2.LowerBound.ParameterAssembly
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZeroEstimates ZeroEstimates.Field ZeroEstimates.Field.Quantitative2 ZeroEstimates.Field.Quantitative2.LowerBound

theorem decreasingProfile_mono {n n' : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : IsDecreasingProfile n a) (h : n ≤ n') : IsDecreasingProfile n' a :=
  ⟨ha.1, ha.2.1, ha.2.2.1, fun m hm => ha.2.2.2 m (le_trans h hm)⟩

theorem sum_cell_indicator_eq (g : ExtendedGridPoint) (s : Finset ℕ) {i : ℕ} {μ : ℝ} (hμ : μ ∈ g.windowBand i) :
    ∑ j ∈ s, (g.windowBand j).indicator (1 : ℝ → ℝ≥0) μ = if i ∈ s then 1 else 0 := by
  by_cases hi : i ∈ s
  · rw [Finset.sum_eq_single_of_mem i hi fun j _ hj =>
      Set.indicator_of_notMem (fun h' => Set.disjoint_left.mp (g.cells_disjoint hj) h' hμ) _]
    simp [hi, Set.indicator_of_mem hμ]
  · rw [if_neg hi]
    exact Finset.sum_eq_zero fun j hj => Set.indicator_of_notMem
      (fun h' => Set.disjoint_left.mp (g.cells_disjoint (by rintro rfl; exact hi hj)) h' hμ) _

theorem bandIndicator_isBandConstant (g : ExtendedGridPoint) {i₀ i₁ : ℕ} (h : i₁ ≤ g.K) : g.IsBandConstant (g.bandIndicatorProfile i₀ i₁) := by
  refine ⟨fun m i _ μ hμ μ' hμ' => ?_, fun m μ hμ => ?_⟩
  · unfold ExtendedGridPoint.bandIndicatorProfile
    split_ifs
    · rw [sum_cell_indicator_eq g _ hμ, sum_cell_indicator_eq g _ hμ']
    · rfl
  · unfold ExtendedGridPoint.bandIndicatorProfile
    split_ifs
    · refine Finset.sum_eq_zero fun j hj => Set.indicator_of_notMem (hμ j ?_) _
      exact lt_of_lt_of_le (Finset.mem_Ico.mp hj).2 h
    · rfl

theorem mul_inv_pow_add_le_inv_pow {t a : ℝ} (ht : 1 ≤ t) {m k : ℕ} (h : a ≤ t ^ k) :
    a * (t ^ (m + k))⁻¹ ≤ (t ^ m)⁻¹ := by
  have hTPowKPos : 0 < t ^ k := pow_pos (by linarith) _
  have htm : 0 < t ^ m := pow_pos (by linarith) _
  rw [pow_add, mul_inv, ← mul_assoc, mul_comm a, mul_assoc]
  exact mul_le_of_le_one_right (inv_nonneg.mpr htm.le)
    (by rw [← div_eq_mul_inv]; exact div_le_one_of_le₀ h hTPowKPos.le)

theorem le_and_sq_le_of_pow_ten_le {x T : ℝ} (hT : 1 ≤ T) (h : x ^ 10 ≤ T) : x ≤ T ∧ x ^ 2 ≤ T := by
  constructor
  · by_cases hx : x ≤ 1
    · linarith
    · exact le_trans (le_self_pow₀ (le_of_lt (not_le.mp hx)) (by norm_num)) h
  · by_cases hx : x ^ 2 ≤ 1
    · linarith
    · have : x ^ 2 ≤ (x ^ 2) ^ 5 := le_self_pow₀ (le_of_lt (not_le.mp hx)) (by norm_num)
      calc x ^ 2 ≤ (x ^ 2) ^ 5 := this
        _ = x ^ 10 := by ring
        _ ≤ T := h

end ZeroEstimates.Field.Quantitative2.LowerBound.ParameterAssembly

namespace ZeroEstimates.Field.Quantitative2.LowerBound
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZeroEstimates ZeroEstimates.Field ZeroEstimates.Field.Quantitative2

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem exists_cutoff_certificates (hH : BandApproximantExists L) (c₂ : ℕ) (hc₂ : 10 ≤ c₂) : ∃ cFThreshold : ℕ, c₂ ≤ cFThreshold ∧ ∀ cF : ℕ, cFThreshold ≤ cF → ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (w : Setup2 L) (sc : InfiniteDepthScaling) (g : ExtendedGridPoint) (σ : L ≃ₐ[ℚ] L) (κ : Type) [Fintype κ] [DecidableEq κ]
      (iA tA : κ → ℕ) (S : κ → RectangleRepresentation g) (q : κ → ℕ) [∀ α, NeZero (q α)]
      (J : ∀ α, w.VanishingWeightsFamily sc (q α) (fun τ' => (twoConjugateRectangles σ (g.intervalRect (iA α) (tA α)) (S α) τ').toBoundedStep))
      (Θ : κ → Type) [∀ α, Fintype (Θ α)] [∀ α, DecidableEq (Θ α)] [∀ α, Nonempty (Θ α)]
      (X : ∀ α, SampleDomain → ResidueVector w.D (q α)) (V : ∀ α, SampleDomain → Θ α) (Ps : Finset (Place2 L)) (s : κ → Place2 L → ℝ),
      SphereCapInput w c sc g σ iA tA S q X V Ps s →
    ∀ sc₂ : InfiniteDepthScaling, IsCompatibleRescaling w sc sc₂ g c₂ cF →
      ∀ p ∈ Ps, ∃ K : PrimePowerSetup w c₂ cF sc₂ (extendedGrid g sc.T) sc.T σ p κ,
        K.iA = iA ∧ K.Γ = powerCeiling (underlyingPrime p) (copyScale g sc.T) ∧
          K.IsAdmissibleProfileFamily (copyModulus (Ps := Ps) g sc.T sc.n q) (copyProfile g σ sc.n iA tA S) := by
  obtain ⟨cH, hCHBound, hForLargeCF⟩ := exists_intermediate_band_approximants hH c₂ hc₂
  refine ⟨cH + 10, by omega, fun cF hcF => ?_⟩
  obtain ⟨c₁, hc₁⟩ := hForLargeCF cF hcF
  obtain ⟨c₃, hc₃⟩ := ParameterAssembly.exists_assembly_constant (L := L) cF
  refine ⟨max c₁ c₃, fun c hc w sc g σ κ _ _ iA tA S q _ J Θ _ _ _ X V Ps s h sc₂ hI p hp => ?_⟩
  obtain ⟨sc₁, ⟨hScaleOneOmega, hCOne, hScaleOneLo, hScaleOneHi⟩, hOneLeTPow, hScaleOneTau, hOneAux, hScaleOneAux, hScaleOneSpec, hScaleComparison, hAgreeLower, hAgreeUpper⟩ :=
    hc₁ c (le_of_max_le_left hc) w sc sc₂ g h.hGood14 h.eta hI
  have hCThreeApplied := hc₃ c (le_of_max_le_right hc) w sc g σ κ iA tA S q X V Ps s h fun α => (J α 1).q_le
  obtain ⟨⟨hScaleTwoOmega, h2n, hScaleTwoAux, hScaleTwoY, hTwoDivT⟩, hExpBound, ⟨hFirstCondition, hMiddleCondition, hLastCondition⟩, hInductionPremise, hInductionAux, hApply⟩ := hI
  obtain ⟨hFrob, hPrimeDivisorAux, hNatDegEq, -⟩ := h.primeDivisors p hp
  have hT : (100 : ℝ) ≤ sc.T := sc.hundred_le_T
  have hOneLeT : (1 : ℝ) ≤ sc.T := by linarith
  have hTPos : (0 : ℝ) < sc.T := by linarith
  have hTLeTTwo : sc.T ≤ sc₂.T := by rw [hTwoDivT]; exact le_self_pow₀ hOneLeT (by norm_num)
  have hOneLeTTwo : (1 : ℝ) ≤ sc₂.T := le_trans hOneLeT hTLeTTwo
  have hHundredLeTTwo : (100 : ℝ) ≤ sc₂.T := le_trans hT hTLeTTwo
  have hExpKEtaLeT : Real.exp (g.K * g.η) ≤ sc.T := h.hGood14.2.1.2.1
  have hTPowLeBeta : sc.T ^ c ≤ g.β := h.hGood14.2.1.2.2.1
  have hOneLeBeta : (1 : ℝ) ≤ g.β := le_trans (one_le_pow₀ hOneLeT) hTPowLeBeta
  have hDPowTenLeT : w.supportedSet ^ 10 ≤ sc.T := h.hGood14.2.2.2
  obtain ⟨hDLeT, hDSqBound⟩ := ParameterAssembly.le_and_sq_le_of_pow_ten_le hOneLeT hDPowTenLeT
  have hP2 : 2 ≤ underlyingPrime p := (p.1.P).2.two_le
  have hP1 : (1 : ℝ) ≤ (underlyingPrime p : ℝ) := by exact_mod_cast le_trans (by norm_num) hP2
  have hCardDEqFinrank : Fintype.card w.D = Module.finrank ℚ L := (Module.finrank_eq_card_basis w.b).symm
  have hOneLeCardD : 1 ≤ Fintype.card w.D := by rw [hCardDEqFinrank]; exact Module.finrank_pos
  have hPLeT : (underlyingPrime p : ℝ) ≤ sc.T :=
    le_trans (le_self_pow₀ hP1 (by omega)) hNatDegEq
  have hCardDLeT : (Fintype.card w.D : ℝ) ≤ sc.T := by
    have hCardDLeTwoPowCard : (Fintype.card w.D : ℝ) ≤ (2 : ℝ) ^ Fintype.card w.D := by
      exact_mod_cast (Nat.lt_two_pow_self (n := Fintype.card w.D)).le
    refine le_trans hCardDLeTwoPowCard (le_trans ?_ hNatDegEq)
    exact pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hP2) _
  have hAutCardLeT : (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) ≤ sc.T := by
    rw [← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank ℚ L, ← hCardDEqFinrank]; exact hCardDLeT
  have hCardKappaLeT : (Fintype.card κ : ℝ) ≤ sc.T := h.card
  set Q := residuePrimePower p with hQ
  have hOneLeQ : 1 ≤ Q := one_le_pow₀ hP1
  have hQLeT : Q ≤ sc.T := by
    refine le_trans (pow_le_pow_right₀ hP1 ?_) hNatDegEq
    have := (absNorm_eq_pow_and_degree_bounds p).2.2
    rw [← hCardDEqFinrank] at this
    exact le_trans (Nat.sub_le _ _) this
  have htop : ∀ α, upperBandIndex (extendedGrid g sc.T) (iA α) Q ≤ (extendedGrid g sc.T).K := by
    intro α
    have hIALeK : iA α ≤ g.K := le_trans (h.tiles α).1 (h.tiles α).2
    have hfl : ⌊Real.log Q / g.η⌋₊ ≤ ⌈Real.log sc.T / g.η⌉₊ :=
      le_trans (Nat.floor_mono (div_le_div_of_nonneg_right
        (Real.log_le_log (by linarith) hQLeT) g.eta_pos.le)) (Nat.floor_le_ceil _)
    show iA α + ⌊Real.log Q / g.η⌋₊ - 1 ≤ g.K + ⌈Real.log sc.T / g.η⌉₊
    omega
  have hTileNSpec : ∀ α, IsDecreasingProfile sc.n (interiorBandProfile (extendedGrid g sc.T) (iA α) Q) := fun α =>
    ParameterAssembly.decreasingProfile_mono (interior_band_profile_bounds (extendedGrid g sc.T) (iA α) hOneLeQ).2.1 sc.one_le_n
  have hTileGridSpec : ∀ α, (extendedGrid g sc.T).IsBandConstant (interiorBandProfile (extendedGrid g sc.T) (iA α) Q) := fun α =>
    ParameterAssembly.bandIndicator_isBandConstant _ (htop α)
  have hTileLeOne : ∀ α, ∀ m μ, interiorBandProfile (extendedGrid g sc.T) (iA α) Q m μ ≤ 1 := fun α =>
    (interior_band_profile_bounds (extendedGrid g sc.T) (iA α) hOneLeQ).2.2.1
  have hOneLeBetaMulTTwo : (1 : ℝ) ≤ g.β * sc₂.T := one_le_mul_of_one_le_of_one_le hOneLeBeta hOneLeTTwo
  have hadm : ∀ N : ℕ, sc₁.Y ^ sc₁.n * (g.β * sc₁.T) ^ (cF : ℝ) ≤ N →
      sc.Y ^ sc.n * (g.β * sc₂.T) ^ cH ≤ N := by
    intro N hN
    rw [hScaleOneHi, hCOne, hOneLeTPow, Real.rpow_natCast] at hN
    rcases le_or_gt 0 (sc.Y ^ sc.n) with hYPowNonneg3 | hYPowNonneg3
    · exact le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hOneLeBetaMulTTwo (by omega)) hYPowNonneg3) hN
    · exact le_trans (mul_nonpos_of_nonpos_of_nonneg hYPowNonneg3.le (pow_nonneg (by linarith) _))
        (Nat.cast_nonneg _)
  let U : w.UniformScaleFamily sc₁ σ κ (fun α => interiorBandProfile (extendedGrid g sc.T) (iA α) Q) g.β cF :=
    { familyOfModulus := fun α N _ hN hLogBound28 => Classical.choose
        (hAgreeUpper σ (interiorBandProfile (extendedGrid g sc.T) (iA α) Q) N (hTileNSpec α) (hTileGridSpec α) (hTileLeOne α) (hadm N hN)
          (by rw [← hOneLeTPow]; exact hLogBound28)) }
  have he₂ : sc₂.e ≤ 1 / 100 := by
    rw [hExpBound, one_div]
    exact inv_anti₀ (by norm_num) (le_trans hHundredLeTTwo (le_self_pow₀ hOneLeTTwo (by omega)))
  have hETwoNonneg : 0 ≤ sc₂.e := sc₂.tPowInvPos.le
  have hCardKappaNonneg : (0 : ℝ) ≤ Fintype.card κ := Nat.cast_nonneg _
  have he : 3600 * (Fintype.card κ : ℝ) * sc₁.e ≤ sc₂.e := by
    rw [hOneAux, hExpBound]
    refine ParameterAssembly.mul_inv_pow_add_le_inv_pow hOneLeTTwo ?_
    calc 3600 * (Fintype.card κ : ℝ) ≤ sc₂.T ^ 2 * sc₂.T := by
          have hTTwoSqLower : (3600 : ℝ) ≤ sc₂.T ^ 2 :=
            le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hHundredLeTTwo 2)
          exact mul_le_mul hTTwoSqLower (le_trans hCardKappaLeT hTLeTTwo) hCardKappaNonneg (pow_nonneg (by linarith) 2)
      _ = sc₂.T ^ 3 := by ring
      _ ≤ sc₂.T ^ 10 := pow_le_pow_right₀ hOneLeTTwo (by norm_num)
  have hε : (Fintype.card κ : ℝ) * sc₁.e + sc₂.e / 2 ≤ 1 / 10 := by
    have hEOneNonneg : 0 ≤ sc₁.e := sc₁.tPowInvPos.le
    have : 0 ≤ (Fintype.card κ : ℝ) * sc₁.e := mul_nonneg hCardKappaNonneg hEOneNonneg
    linarith
  have hG : (50 * w.supportedSet * (Fintype.card κ : ℝ) ^ 2 * sc₂.T) ^ 2 * sc₁.G ≤ sc₂.G := by
    have hGNonneg : 0 ≤ sc₁.G := by linarith [sc₁.threshold_le_half, sc₁.hundred_le_T]
    refine le_trans (mul_le_mul_of_nonneg_right ?_ hGNonneg) hScaleComparison
    have hc : 2500 * w.supportedSet ^ 2 * (Fintype.card κ : ℝ) ^ 4 ≤ sc₂.T := by
      calc 2500 * w.supportedSet ^ 2 * (Fintype.card κ : ℝ) ^ 4 ≤ sc.T ^ 2 * sc.T * sc.T ^ 4 := by
            have hTSqLower : (2500 : ℝ) ≤ sc.T ^ 2 :=
              le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hT 2)
            have e1 : 2500 * w.supportedSet ^ 2 ≤ sc.T ^ 2 * sc.T :=
              mul_le_mul hTSqLower hDSqBound (sq_nonneg _) (pow_nonneg hTPos.le 2)
            have e2 : (Fintype.card κ : ℝ) ^ 4 ≤ sc.T ^ 4 := pow_le_pow_left₀ hCardKappaNonneg hCardKappaLeT 4
            exact mul_le_mul e1 e2 (pow_nonneg hCardKappaNonneg 4) (mul_nonneg (pow_nonneg hTPos.le 2) hTPos.le)
        _ = sc.T ^ 7 := by ring
        _ ≤ sc.T ^ 30 := pow_le_pow_right₀ hOneLeT (by norm_num)
        _ = sc₂.T := hTwoDivT.symm
    calc (50 * w.supportedSet * (Fintype.card κ : ℝ) ^ 2 * sc₂.T) ^ 2
        = (2500 * w.supportedSet ^ 2 * (Fintype.card κ : ℝ) ^ 4) * sc₂.T ^ 2 := by ring
      _ ≤ sc₂.T * sc₂.T ^ 2 := mul_le_mul_of_nonneg_right hc (sq_nonneg _)
      _ = sc₂.T ^ 3 := by ring
  have ho : 1000 * (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) ^ 2 * sc₁.e * sc₁.T ^ 2 ≤ (sc₂.T ^ 5)⁻¹ := by
    rw [hOneAux, hOneLeTPow, show c₂ + 10 = 5 + (c₂ + 5) by omega]
    have hGNonneg : (0 : ℝ) ≤ Fintype.card (L ≃ₐ[ℚ] L) := Nat.cast_nonneg _
    have : 1000 * (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) ^ 2 * sc₂.T ^ 2 ≤ sc₂.T ^ (c₂ + 5) := by
      calc 1000 * (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) ^ 2 * sc₂.T ^ 2 ≤ sc₂.T * sc₂.T ^ 2 * sc₂.T ^ 2 := by
            have hTTwoNonneg : (0 : ℝ) ≤ sc₂.T := by linarith
            have hThousandLeTTwo : (1000 : ℝ) ≤ sc₂.T :=
              le_trans (by norm_num) (le_trans (pow_le_pow_left₀ (by norm_num) hT 2)
                (by rw [hTwoDivT]; exact pow_le_pow_right₀ hOneLeT (by norm_num)))
            have e1 : 1000 * (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) ^ 2 ≤ sc₂.T * sc₂.T ^ 2 :=
              mul_le_mul hThousandLeTTwo (pow_le_pow_left₀ hGNonneg (le_trans hAutCardLeT hTLeTTwo) 2) (pow_nonneg hGNonneg 2) hTTwoNonneg
            exact mul_le_mul e1 le_rfl (pow_nonneg hTTwoNonneg 2) (mul_nonneg hTTwoNonneg (pow_nonneg hTTwoNonneg 2))
        _ = sc₂.T ^ 5 := by ring
        _ ≤ sc₂.T ^ (c₂ + 5) := pow_le_pow_right₀ hOneLeTTwo (by omega)
    calc 1000 * (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) ^ 2 * (sc₂.T ^ (5 + (c₂ + 5)))⁻¹ * sc₂.T ^ 2
        = (1000 * (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) ^ 2 * sc₂.T ^ 2) * (sc₂.T ^ (5 + (c₂ + 5)))⁻¹ := by ring
      _ ≤ (sc₂.T ^ 5)⁻¹ := ParameterAssembly.mul_inv_pow_add_le_inv_pow hOneLeTTwo this
  have hUScaleTwo : U.Good sc₂ (sc₂.T ^ 5)⁻¹ := by
    refine Setup2.UniformScaleFamily.is_growth_function w U (Setup2.HasVanishingLift.supported4 (w := w) hApply.2.2.1) ?_ (hScaleOneOmega.trans hScaleTwoOmega.symm)
      (hCOne.trans h2n.symm) hScaleOneTau (hScaleOneHi.trans hScaleTwoY.symm) (le_of_eq hOneLeTPow.symm) ?_ hε he hAgreeLower ?_ hG
      (inv_le_one_of_one_le₀ (one_le_pow₀ hOneLeTTwo)) ho
    · rw [hOneLeTPow]; exact le_trans hDLeT hTLeTTwo
    · intro α; rw [h2n]; exact hTileNSpec α
    · exact le_trans (le_trans hCardKappaLeT hTLeTTwo) (le_trans (by linarith) (Real.add_one_le_exp _))
  have hx1 : 1 < copyScale g sc.T := by
    unfold copyScale
    have hBetaMulTLower := mul_le_mul hOneLeBeta hT (by norm_num) g.beta_pos.le
    have : (1 : ℝ) < g.β * sc.T := by linarith
    exact one_lt_pow₀ this (by norm_num)
  obtain ⟨hPFirst, hPSecond, -⟩ := power_ceiling_bounds_and_dvd hP2 hx1
  have hPLeBetaMulT : (underlyingPrime p : ℝ) ≤ g.β * sc.T := le_trans hPLeT (le_mul_of_one_le_left hTPos.le hOneLeBeta)
  have hCTwoLeCF : c₂ ≤ cF := by omega
  have hInvTLeEta : sc.T⁻¹ ≤ (extendedGrid g sc.T).η := h.eta
  have hNTwoLogYTwoLeT : (sc₂.n : ℝ) * Real.log sc₂.Y ≤ sc.T := by rw [h2n, hScaleTwoY]; exact sc.depthBound2
  have hBetaExpTileBound : ∀ α, (extendedGrid g sc.T).β * Real.exp (iA α * (extendedGrid g sc.T).η) ≤
      (extendedGrid g sc.T).β * sc.T := fun α =>
    mul_le_mul_of_nonneg_left (le_trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
      (by exact_mod_cast le_trans (h.tiles α).1 (h.tiles α).2) g.eta_pos.le)) hExpKEtaLeT) g.beta_pos.le
  have hScaleFieldsEq : sc₁.ω = sc₂.ω ∧ sc₁.n = sc₂.n ∧ sc₁.Y = sc₂.Y ∧ sc₁.T = sc₂.T ∧ sc₁.τ = sc₂.τ :=
    ⟨hScaleOneOmega.trans hScaleTwoOmega.symm, hCOne.trans h2n.symm, hScaleOneHi.trans hScaleTwoY.symm, hOneLeTPow, hScaleOneTau⟩
  refine ⟨⟨hApply, hCTwoLeCF, hTwoDivT, hT, hInvTLeEta, hDPowTenLeT, hFrob, hPrimeDivisorAux, hNatDegEq, hCardKappaLeT, hNTwoLogYTwoLeT, iA, htop, hBetaExpTileBound, sc₁, hScaleFieldsEq,
    U, hUScaleTwo, powerCeiling (underlyingPrime p) (copyScale g sc.T), ⟨_, rfl⟩, hPFirst, ?_⟩, rfl, rfl, ?_, ?_⟩
  · refine le_trans hPSecond.le ?_
    show (underlyingPrime p : ℝ) * (g.β * sc.T) ^ 3 ≤ (g.β * sc.T) ^ 4
    rw [pow_succ' (g.β * sc.T) 3]
    exact mul_le_mul_of_nonneg_right hPLeBetaMulT (pow_nonneg (mul_nonneg g.beta_pos.le hTPos.le) 3)
  · intro i
    have := ParameterAssembly.copy_profile_properties g sc.T σ sc.n sc.one_le_n κ Ps iA tA S h.depth h.below i
    rw [h2n]; exact this
  · intro γ
    obtain ⟨h0, hY, hLogBound28⟩ := hCThreeApplied γ
    refine ⟨h0, ?_, hLogBound28⟩
    show sc₁.Y ^ sc₁.n * (g.β * sc₁.T) ^ (cF : ℝ) ≤ _
    rw [hScaleOneHi, hCOne, hOneLeTPow, hTwoDivT]
    exact hY

end ZeroEstimates.Field.Quantitative2.LowerBound
