/- Reading edition
Shows that integral coordinate closeness persists when both tolerances increase and sets
up the grid approximation entry theorem under profile and modulus bounds.
-/

module

public import P.Zeta.C.ControlledConeApproximationSetup
public import P.Zeta.C.ContractedBinomialConeApproximation
public import P.Zeta.I.IntegralCoordinateClosenessCalculus
public import P.ZeroEstimates.C.CombinedPointsAndRenamedBoxSums
public import P.ZeroEstimates.I.IndependentDigitFamiliesAndEntropy
public import P.ZeroEstimates.P.PlainLimitApproximationDefinitions

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField

noncomputable section

namespace ZetaTheory.GridApproximation

open ZeroEstimates ZeroEstimates.Field ZeroEstimates.Field.Quantitative2 AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem integral_coordinates_close_mono {w : Setup2 L} {ω : PrimeWeights2} {y : w.W.M.F} {x : ∀ P : Nat.Primes, (w.A.res P).M.F}
    {e e' δ δ' : ℝ} (h : HasWeightedReductionApproximation w ω y x e δ) (he : e ≤ e') (hδ : δ ≤ δ') : HasWeightedReductionApproximation w ω y x e' δ' := by
  obtain ⟨g, hg0, hGBound, hm⟩ := h
  exact ⟨g, hg0, hGBound.trans he, PrimeWeights2.ForMostGoodPrimes.mono ω hm hδ fun P _ hP => hP.trans (by linarith)⟩

open Classical in
theorem enter {w : Setup2 L} {ω : PrimeWeights2} {S G : ℝ} (hreg : w.GrowthScale ω S G) {n N k M r : ℕ}
    (f : Fin N → ℤ → ℕ) (h η : ℝ) {c₀ : ℝ≥0} (hc₀ : 0 < c₀) (hCZeroLeOne2 : c₀ ≤ 1)
    (hcard : (Fintype.card (((Fin N × Fin k × Fin M) × Fin (r + 1)) × (L ≃ₐ[ℚ] L)) : ℝ) ≤ S)
    (hRLtP3 : ∀ P ∈ ω.S, r < (P : ℕ)) {q₂ q₃ m : ℕ} [NeZero q₂] [NeZero q₃] (hQMul2 : q₃ = q₂ * m) (hEventually17 : PrimePowersSmallRelativeToModulus ω S n q₂)
    (hm : (4 : ℝ) ^ r * S ^ 30 ≤ m) (hq₂ : w.SizeParams ω S n fun _ : (Fin N × Fin k × Fin M) × Fin (r + 1) => q₂)
    (hQSpec9 : SizeParams ω S n fun _ : (Fin N × Fin k × Fin M) × Fin (r + 1) × w.D => q₃)
    (hK : HasUniformProfileBounds ω S n fun _ (ν : (Fin N × Fin k × Fin M) × Fin (r + 1) × w.D) =>
      c₀ • profileMonomialTable (n := k) f h η r ν.1 ν.2.1)
    {B₁ e₁ : ℝ} (hB : B₁ ≤ G) (he : e₁ ≤ 1)
    (hQ : w.toBase5.Has2 ω S n (fun _ (ν : (Fin N × Fin k × Fin M) × Fin (r + 1) × w.D) =>
      c₀ • profileMonomialTable (n := k) f h η r ν.1 ν.2.1) (fun _ => q₃) B₁ e₁)
    (v : ℤ) (hWitness : 1 ≤ v ∧ v ≤ 3) :
    ControlledApprox w ω S n (κ := Fin N × Fin k × Fin M) q₂ (fun β i => c₀ • profileMonomialTable (n := k) f h η r β i) (fun P _ => ((v : ℤ) : ZMod ((P : ℕ) ^ n)))
      (S ^ 5) (B₁ + S ^ 31) (e₁ + 1 / S) (S⁻¹ ^ 11) := by
  intro Z hZ2
  have hS : (100 : ℝ) ≤ S := hreg.1.1
  have hS0 : (0 : ℝ) ≤ S := by linarith
  haveI : NeZero m := ⟨fun h0 => by
    have h4 : (0 : ℝ) < 4 ^ r * S ^ 30 := by positivity
    rw [h0] at hm
    push_cast at hm
    linarith⟩
  obtain ⟨U₀, hU₀, hI⟩ := exists_nondegenerate_indep ((Fin N × Fin k × Fin M) × Fin (r + 1) → ResidueVector w.D m) hZ2.1
  have hZU : Uniform2 (pair2 (fun o ν => Z ν o) fun o (ν : (Fin N × Fin k × Fin M) × Fin (r + 1)) => U₀ o ν) := by
    have hZ' : Uniform2 (fun o (ν : (Fin N × Fin k × Fin M) × Fin (r + 1)) => Z ν o) :=
      ⟨hZ2.1, fun c => (hZ2.2 c).trans (by congr!)⟩
    have h2 := Locality.nondegenerate_comp_equiv (TowerApproximation.nondegenerate_pair_linear_forms hU₀ hZ' hI) (Equiv.prodComm _ _)
    exact ⟨h2.1, fun c => (h2.2 c).trans (by congr!)⟩
  obtain ⟨representative, hRepresentative, hoff⟩ := hU₀.exists_representative_of_blocks hI
  have hToNNRealLe : ((S.toNNReal : ℝ≥0) : ℝ) ≤ S := by rw [Real.coe_toNNReal _ hS0]
  have hPrimeIndexEstimate : ∀ P ∈ ω.S, ∀ (ν : (Fin N × Fin k × Fin M) × Fin (r + 1) × w.D) μ,
      (c₀ • profileMonomialTable (n := k) f h η r ν.1 ν.2.1) 0 μ ≤ S.toNNReal := fun P hP ν μ => by
    rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hS0]
    exact (hK.1 P hP).2 ν 0 μ
  have hX := BinomialDigitTransfer.joined_binomial_nondegenerate w hQMul2 v Z (fun ν o => U₀ o ν) hZU
  obtain ⟨y, hy, hYProperty⟩ := exists_rational_close_of_integerApprox hreg.2.1 (hQ _ hX)
  have hat : ∀ P, P ∈ ω.S → ∃ E' : (Fin N × Fin k × Fin M) × Fin (r + 1) × w.D → SampleDomain → ZMod ((P : ℕ) ^ n),
      ZeroEstimates.Bounds5 (tau2 S) E' (fun ν => AuxiliaryTheory.PrimeCoordinates.lift2 (BinomialDigitTransfer.joinedBinomialCoordinates w q₂ m q₃ v Z (fun ν o => U₀ o ν) ν)) ∧
      ∀ E : ((Fin N × Fin k × Fin M) × Fin (r + 1)) × (L ≃ₐ[ℚ] L) → SampleDomain → ZMod ((P : ℕ) ^ n),
        w.conjugatesNearResidues P n (tau2 S) E (fun ν => w.galoisIntegerLift 1 (Z ν)) →
        dist (ZetaTheory.GridApproximation.addScaledSignedDigits (w.A.res P) representative S.toNNReal
            (w.toBase5.coneSum2 P n (fun ν => c₀ • profileMonomialTable (n := k) f h η r ν.1 ν.2.1) E'))
          (binomialConePoint w P n (fun β i => c₀ • profileMonomialTable (n := k) f h η r β i)
            (fun _ => ((v : ℤ) : ZMod ((P : ℕ) ^ n))) E) ≤ 1 / (2 * S) := fun P hP =>
    BinomialDigitTransfer.dist_contracted_binomial_cone_le hreg (fun β i => c₀ • profileMonomialTable (n := k) f h η r β i) hK hcard hQMul2 hEventually17 hm hQSpec9 v hWitness Z
      (fun ν o => U₀ o ν) hZU representative hRepresentative hoff S.toNNReal hToNNRealLe hPrimeIndexEstimate hP
  choose! E' hShiftLift hShiftProp using hat
  have hc := hYProperty E' hShiftLift
  have hTopNormSqLeSSq : norm2 (representative.top w.W) ^ 2 ≤ S ^ 2 := by
    rw [hRepresentative.top, normFromZero_partitionElement_sq hRepresentative.compare_of_coordinate_dependence]
    refine (ZeroEstimates.entropy_le_log_card hRepresentative.compare_of_coordinate_dependence).trans ?_
    simp only [Fintype.card_pi, Finset.prod_const, Finset.card_univ, ZMod.card, Nat.cast_pow, Real.log_pow]
    have hd : (Fintype.card ((Fin N × Fin k × Fin M) × Fin (r + 1)) : ℝ) * Fintype.card w.D ≤ S := by
      rw [← ZeroEstimates.Field.ChainGluingData.card_galois_eq_card_basis w]
      simpa [Fintype.card_prod, Nat.cast_mul] using hcard
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne m)
    have hLogMNonneg : 0 ≤ Real.log m := Real.log_nonneg hm1
    rcases isEmpty_or_nonempty ((Fin N × Fin k × Fin M) × Fin (r + 1) × w.D) with hE | hN
    · have hc0 := Fintype.card_eq_zero (α := (Fin N × Fin k × Fin M) × Fin (r + 1) × w.D)
      have h0 : (Fintype.card ((Fin N × Fin k × Fin M) × Fin (r + 1)) : ℝ) * Fintype.card w.D = 0 := by
        simp only [Fintype.card_prod] at hc0 ⊢
        have hIndexCardBound : ((Fintype.card (Fin N) * (Fintype.card (Fin k) * Fintype.card (Fin M)) *
            (Fintype.card (Fin (r + 1)) * Fintype.card w.D) : ℕ) : ℝ) = 0 := by exact_mod_cast hc0
        push_cast at hIndexCardBound ⊢
        linarith [hIndexCardBound, show ((Fintype.card (Fin N) : ℝ) * (Fintype.card (Fin k) * Fintype.card (Fin M)) *
            (Fintype.card (Fin (r + 1)) * Fintype.card w.D)) = (Fintype.card (Fin N) : ℝ) *
            (Fintype.card (Fin k) * Fintype.card (Fin M) * Fintype.card (Fin (r + 1))) * Fintype.card w.D by ring]
      calc (Fintype.card ((Fin N × Fin k × Fin M) × Fin (r + 1)) : ℝ) * (Fintype.card w.D * Real.log m)
          = ((Fintype.card ((Fin N × Fin k × Fin M) × Fin (r + 1)) : ℝ) * Fintype.card w.D) * Real.log m := by
            ring
        _ ≤ S ^ 2 := by rw [h0, zero_mul]; positivity
    · obtain ⟨α⟩ := hN
      have hq := (hQSpec9 α).1
      have hMLeQThree : (m : ℝ) ≤ q₃ := by
        rw [hQMul2]
        push_cast
        have : (1 : ℝ) ≤ q₂ := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q₂)
        nlinarith
      have hLogMLeS : Real.log m ≤ S := (Real.log_le_log (by linarith) hMLeQThree).trans hq
      calc (Fintype.card ((Fin N × Fin k × Fin M) × Fin (r + 1)) : ℝ) * (Fintype.card w.D * Real.log m)
          = ((Fintype.card ((Fin N × Fin k × Fin M) × Fin (r + 1)) : ℝ) * Fintype.card w.D) * Real.log m := by
            ring
        _ ≤ S * S := mul_le_mul hd hLogMLeS hLogMNonneg hS0
        _ = S ^ 2 := by ring
  have hSCubeLeSeventh : S ^ 3 ≤ S ^ 7 := pow_le_pow_right₀ (by linarith) (by norm_num)
  obtain ⟨y', hy', hc'⟩ := HasWeightedReductionApproximation.addScaledSignedDigits hreg hy hSCubeLeSeventh hB hc representative hTopNormSqLeSSq hToNNRealLe
  refine ⟨y', ⟨hy'.fin, hy'.mean, hy'.range.mono ?_, hy'.ht.trans ?_⟩, fun E hE => ?_⟩
  · have hSCubeLeFourth : S ^ 3 ≤ S ^ 4 := pow_le_pow_right₀ (by linarith) (by norm_num)
    have hTwoSFourthLeFifth : 2 * S ^ 4 ≤ S ^ 5 := by
      rw [pow_succ]
      nlinarith [pow_pos (by linarith : (0 : ℝ) < S) 4]
    linarith
  · have hSThirtyLeThirtyOne : S ^ 30 ≤ S ^ 31 := pow_le_pow_right₀ (by linarith) (by norm_num)
    linarith
  · have hMoved := HasWeightedReductionApproximation.move hc' (η := 1 / (2 * S)) (by positivity) fun P hP => hShiftProp P hP (E P) (hE P hP)
    refine integral_coordinates_close_mono hMoved ?_ ?_
    · have : 1 / (2 * S) ≤ 1 / S := by gcongr; linarith
      linarith
    · have hInvSNonneg : (0 : ℝ) ≤ S⁻¹ := inv_nonneg.mpr hS0
      have hi1 : S⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
      have := pow_le_pow_of_le_one hInvSNonneg hi1 (show 11 ≤ 12 by norm_num)
      linarith

end ZetaTheory.GridApproximation
