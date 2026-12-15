/- Reading edition
Proves monotonicity of shifted Witt bounds, shows stacked cell-stable families satisfy
Witt polynomial input conditions, bounds an error by low digit sums, and states an
existence result for stacked families.
-/

module
public import P.Zeta.H.HarmonicBalanceParameterBundle
public import P.Zeta.P.PathApproximationStability
public import P.Zeta.C.CoordinateTransformWittInputs
public import P.Zeta.S.ShearCarryApproximationEstimates
public import P.Zeta.A.ApproximationAdditivityAndConeReduction
public import P.Zeta.B.BalancedStackFilteredShift
public import P.ZeroEstimates.M.ModularCouplingsAndConeDistanceFormula
public import P.PrimeCoordinates.R.RepresentsWithOppositeAlgebra
public import P.Zeta.S.StackedFamilyScaleBounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.StackedCellFamilies

open ZetaTheory.SieveParams

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate ZetaTheory.ProjectiveLineShells ZetaTheory.PartitionPath

section Aux

variable {w : ZeroEstimates.Setup2}

private theorem witt_shifted_mono {Γ : Type} [Fintype Γ] {y y' : StructuralData w Γ} {R R' o o' : ℝ} (h : HasUniformBoundedApproximation y R o)
    (hy : ∀ X, y.Y X = y'.Y X) (hR : R ≤ R') (ho : o ≤ o') : HasUniformBoundedApproximation y' R' o' := by
  intro X hX
  obtain ⟨u, hu, hd⟩ := h X hX
  exact ⟨u, hu.mono hR, by rw [← hy X]; exact hd.trans ho⟩

private theorem stacked_witt_inputs {sc : InfiniteDepthScaling} {σ : Type} [Fintype σ] [DecidableEq σ] {q : σ → ℕ}
    [∀ α, NeZero (q α)] {st : σ → ℕ → ℝ → ℝ≥0} (ζ : ∀ α, CellStableFamily w sc (q α) (st α)) (hζ : ∀ α, PrimePowerApproximation.CellApproximationBounds (ζ α)) {S K : ℝ}
    (hS : 100 ≤ S) (hΛ : S ^ 10 ≤ sc.ω.Λ) (hK0 : 0 ≤ K)
    (hRS : (Fintype.card σ : ℝ) * (sc.G + 1) ≤ S) (hBS : (Fintype.card σ : ℝ) * (sc.G + K) ≤ S)
    (hK : 10 ^ 4 * ((Fintype.card σ : ℝ) * (sc.G + 1) + 1) * Real.log S ≤ K) :
    HasUniformPathApproximation (StructuralData.stack fun α => (ζ α).toStructuralData) (Fintype.card σ * (sc.G + 1))
      (Fintype.card σ * (sc.G + K)) (Fintype.card σ * ((1 / sc.T) + 1 / S)) := by
  intro X hX
  have hColNondeg : ∀ α, Uniform2 fun o => X o α := ZeroEstimates.nondegenerate_component3 (X := fun α o => X o α) hX
  have hS0 : 0 < S := by linarith
  have hGPos12 : 0 ≤ sc.G := by linarith [sc.hundred_le_T, sc.threshold_le_half]
  have he0 : 0 ≤ (1 / sc.T) := by have := sc.hundred_le_T; positivity
  have hL : 0 ≤ Real.log S := Real.log_nonneg (by linarith)
  have hinv : ∀ n : ℝ, 0 ≤ n → n / S ≤ n := fun n hn => div_le_self hn (by linarith)
  let N := Fintype.card σ
  let rel : w.A.M.F → ℕ → Prop := fun x n => (n = 0 → x = 0) ∧ (1 ≤ n → n ≤ N →
    w.PathApproximation x (n * sc.G + ((n : ℝ) - 1) / S) (n * sc.G + ((n : ℝ) - 1) * K) (n * (1 / sc.T) + ((n : ℝ) - 1) / S))
  have hbase : rel 0 0 := ⟨fun _ => rfl, fun h => absurd h (by norm_num)⟩
  have hRelBox : ∀ (x : w.A.M.F) (a : ℕ) (y : w.A.M.F) (b : ℕ), rel x a → rel y b → rel (box x y) (a + b) := by
    intro x a y b hx hy
    obtain ⟨hx0, hx1⟩ := hx
    obtain ⟨hy0, hy1⟩ := hy
    refine ⟨fun hab => ?_, fun h1 hN => ?_⟩
    · rw [hx0 (by omega), hy0 (by omega), zero_box]
    rcases Nat.eq_zero_or_pos a with ha | ha
    · subst ha
      rw [hx0 rfl, zero_box]
      simpa using hy1 (by omega) (by omega)
    rcases Nat.eq_zero_or_pos b with hb | hb
    · subst hb
      rw [hy0 rfl, box_zero]
      simpa using hx1 ha (by omega)
    have hxa := hx1 ha (by omega)
    have hyb := hy1 hb (by omega)
    have hA1 : (1 : ℝ) ≤ a := by exact_mod_cast ha
    have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast hb
    have hABLeN : (a : ℝ) + b ≤ N := by exact_mod_cast hN
    have hNNonneg : (0 : ℝ) ≤ N := Nat.cast_nonneg _
    have hra := hinv ((a : ℝ) - 1) (by linarith)
    have hInvB := hinv ((b : ℝ) - 1) (by linarith)
    have hADivNonneg : 0 ≤ ((a : ℝ) - 1) / S := div_nonneg (by linarith) hS0.le
    have hBDivNonneg : 0 ≤ ((b : ℝ) - 1) / S := div_nonneg (by linarith) hS0.le
    have hABound : (a : ℝ) * sc.G + ((a : ℝ) - 1) / S ≤ S := by nlinarith
    have hRb : (b : ℝ) * sc.G + ((b : ℝ) - 1) / S ≤ S := by nlinarith
    have hAKBound : (a : ℝ) * sc.G + ((a : ℝ) - 1) * K ≤ S := by nlinarith
    have hBKBound : (b : ℝ) * sc.G + ((b : ℝ) - 1) * K ≤ S := by nlinarith
    have hA := ZetaTheory.WeightedStepFiberCompatibility.Approximation15.pathApprox_add (w := w) sc.ω hS hABound hRb hAKBound hBKBound hΛ hxa hyb
    refine ZeroEstimates.Setup2.PathApproximation.mono _ hA (le_of_eq ?_) ?_ (le_of_eq ?_)
    · push_cast; ring
    · have hsum : (a : ℝ) * sc.G + ((a : ℝ) - 1) / S + ((b : ℝ) * sc.G + ((b : ℝ) - 1) / S) + 1 ≤
          (N : ℝ) * (sc.G + 1) + 1 := by nlinarith
      have hProdBound2 : 10 ^ 4 * ((a : ℝ) * sc.G + ((a : ℝ) - 1) / S + ((b : ℝ) * sc.G + ((b : ℝ) - 1) / S) + 1) *
          Real.log S ≤ K := le_trans (by gcongr) hK
      push_cast
      nlinarith
    · push_cast; ring
  have hrel := relation_finset_box_sum (r := rel) hbase hRelBox (s := Finset.univ) (u := fun α => (ζ α).Y fun o => X o α)
    (c := fun _ => 1) (fun α _ => ⟨by simp, fun _ _ => by
      have := (hζ α).approx _ (hColNondeg α)
      simpa using this⟩)
  simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one] at hrel
  show w.PathApproximation (coneSum Finset.univ fun α => (ζ α).Y fun o => X o α) _ _ _
  rcases Nat.eq_zero_or_pos N with hN | hN
  · rw [hrel.1 hN]
    have hN' : (Fintype.card σ : ℝ) = 0 := by exact_mod_cast hN
    rw [hN']
    exact ⟨0, by simpa using IsRat.topPath w.additionLawsExistIff, by simp⟩
  · have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
    have hr := hinv ((N : ℝ) - 1) (by linarith)
    refine ZeroEstimates.Setup2.PathApproximation.mono _ (hrel.2 hN le_rfl) ?_ ?_ ?_
    · show (N : ℝ) * sc.G + ((N : ℝ) - 1) / S ≤ N * (sc.G + 1)
      nlinarith
    · show (N : ℝ) * sc.G + ((N : ℝ) - 1) * K ≤ N * (sc.G + K)
      nlinarith
    · show (N : ℝ) * (1 / sc.T) + ((N : ℝ) - 1) / S ≤ N * ((1 / sc.T) + 1 / S)
      have : ((N : ℝ) - 1) / S ≤ N * (1 / S) := by
        rw [mul_one_div]; exact div_le_div_of_nonneg_right (by linarith) hS0.le
      linarith


end Aux

private theorem error_le_low_digit_sum {sc : InfiniteDepthScaling} {M : ℝ} (hTLarge12 : (10 : ℝ) ^ 9 ≤ sc.T) (hGLarge5 : 10 ^ 6 * sc.T ^ 3 ≤ sc.G)
    (hTLeG : sc.T ≤ sc.G) (hMLeRoot : M ≤ sc.T ^ (1 / 1000 : ℝ)) (hMLeT4 : M ≤ sc.T) :
    M * (1 / sc.T + 1 / sc.G ^ 3) + 6 * (1 / sc.G ^ 2) ≤ 4 * PrimePowerApproximation.lowDigitSum sc 5 := by
  have hOneLeT5 : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) hTLarge12
  have hTPos4 : (0 : ℝ) < sc.T := lt_of_lt_of_le one_pos hOneLeT5
  obtain ⟨hMain12, -⟩ := scale_error_term_bounds (M := M) (e := 0) hTLarge12 hGLarge5 hTLeG hMLeT4 le_rfl (by positivity)
  have hInvTLe5 : 1 / sc.T ≤ PrimePowerApproximation.lowDigitSum sc 5 := by
    unfold PrimePowerApproximation.lowDigitSum
    rw [one_div, ← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hOneLeT5 (by norm_num)
  have hMTLe : M * (1 / sc.T) ≤ PrimePowerApproximation.lowDigitSum sc 5 := by
    have h1 : M * (1 / sc.T) ≤ sc.T ^ (1 / 1000 : ℝ) * sc.T ^ (-1 : ℝ) := by
      rw [Real.rpow_neg_one, ← one_div]
      exact mul_le_mul_of_nonneg_right hMLeRoot (by positivity)
    have h2 : sc.T ^ (1 / 1000 : ℝ) * sc.T ^ (-1 : ℝ) = sc.T ^ ((1 / 1000 : ℝ) + -1) :=
      (Real.rpow_add hTPos4 _ _).symm
    have h3 : sc.T ^ ((1 / 1000 : ℝ) + -1) ≤ PrimePowerApproximation.lowDigitSum sc 5 := by
      unfold PrimePowerApproximation.lowDigitSum
      exact Real.rpow_le_rpow_of_exponent_le hOneLeT5 (by norm_num)
    linarith only [h1, h2, h3]
  have e : M * (1 / sc.T + 1 / sc.G ^ 3) + 6 * (1 / sc.G ^ 2) =
      M * (1 / sc.T) + (M * (0 + 1 / sc.G ^ 3) + 6 * (1 / sc.G ^ 2)) := by ring
  rw [e]
  linarith only [hMTLe, hMain12, hInvTLe5]

set_option maxHeartbeats 800000 in
theorem stacked_family_existence : ∃ c : ℕ, ∀ {w : ZeroEstimates.Setup2} {sc : InfiniteDepthScaling} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ]
    [DecidableEq Φ] {k₀ : ℤ} {Θ z lo U radius3 US zc : ℝ} {modulus7 Q q₁ smallModulus : ℕ} [NeZero modulus7] [NeZero Q] [NeZero q₁]
    [NeZero smallModulus] {R₀ : ℕ},
    ParameterSet h η β r k₀ → ScaleConditions2 c Θ w sc h η β r Φ k₀ z lo U radius3 US zc 0 0 0 0 0 →
    Real.log modulus7 ≤ US → Real.log q₁ ≤ US → scaledHeight2 h * shiftedLevelCount β r * sc.G ^ 2 + 2 ≤ R₀ →
    ∀ J : ∀ x : GridParameters Φ β r, w.VanishingWeights sc modulus7 ((averagedExcessFamily (β := β) h η k₀ x).toBoundedStep h η),
    ∀ ζ : ∀ x : GridParameters Φ β r, CellStableFamily w sc q₁ ((averagedExcessFamily (β := β) h η k₀ x).toBoundedStep h η), (∀ x, PrimePowerApproximation.CellApproximationBounds (ζ x)) →
    ∀ i : Fin 3,
      HasUniformBoundedApproximation (coordinateSetoid (β := β) (some (threePoints i)) Q (StructuralData.stack fun x => (J x).toRationalApproximantFamily.toStructuralData))
              (R₀ / (Real.toNNReal (scaledHeight2 h * shiftedLevelCount β r) : ℝ)) (4 * PrimePowerApproximation.lowDigitSum sc 5) ∧
        HasUniformBoundedApproximation (coordinateSetoid (β := β) (some (threePoints i)) smallModulus (StructuralData.stack fun x => (ζ x).toStructuralData))
          (R₀ / (Real.toNNReal (scaledHeight2 h * shiftedLevelCount β r) : ℝ)) (4 * PrimePowerApproximation.lowDigitSum sc 5) := by
  refine ⟨4000, ?_⟩
  intro w sc h η β r Φ _ _ k₀ Θ z lo U radius3 US zc modulus7 Q q₁ smallModulus _ _ _ _ R₀ hN hR hlAux hl₁ hR₁ J ζ hζ
  have hE := hR.env
  have hCountPos : 0 < shiftedLevelCount β r := by
    have := hN.one_le_r
    unfold shiftedLevelCount
    omega
  set t : ℝ≥0 := Real.toNNReal (scaledHeight2 h * shiftedLevelCount β r) with htDef
  obtain ⟨hTLarge12, hTSqLe, hTLeH, hGLarge5⟩ := lower_bounds_of_growth_hypotheses hE.prime_power_scale_of_bounds.1 hE.threshold_le_half hE.scaleCondition
  obtain ⟨hu0, hProdEq, huLeT, hUSqBound⟩ := scale_rpow_thousandth_bounds hE.prime_power_scale_of_bounds.1
  set u : ℝ := sc.T ^ (1 / 1000 : ℝ) with hu
  have hOneLeT5 : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) hTLarge12
  have hTPos4 : (0 : ℝ) < sc.T := lt_of_lt_of_le one_pos hOneLeT5
  have hTLeG := sc.threshold_le_half
  have hOneLeG : (1 : ℝ) ≤ sc.G := hOneLeT5.trans hTLeG
  have hGPos12 : (0 : ℝ) < sc.G := lt_of_lt_of_le one_pos hOneLeG
  have hTLeGSq : sc.T ≤ sc.G ^ 2 := hTLeG.trans (le_self_pow₀ hOneLeG (by norm_num))
  set M : ℝ := (Fintype.card (GridParameters Φ β r) : ℝ) with hMDef
  have hMLeRoot : M ≤ u := hE.hMLePow
  have hMLeT4 : M ≤ sc.T := hMLeRoot.trans huLeT
  have hMNonneg : (0 : ℝ) ≤ M := Nat.cast_nonneg _
  have hLogLeU : Real.log modulus7 ≤ u := hlAux.trans hR.hUSLe
  have hMulLeUSq : ∀ {L : ℝ}, L ≤ u → M * L ≤ u * u := fun hL =>
    (mul_le_mul_of_nonneg_left hL hMNonneg).trans (mul_le_mul_of_nonneg_right hMLeRoot hu0)
  have hUSqLeTSq : u * u ≤ sc.T ^ 2 := by rw [sq]; exact mul_le_mul huLeT huLeT hu0 hTPos4.le
  have hLogConstProd : ∀ n : ℕ, Real.log (∏ _α : GridParameters Φ β r, (n : ℝ)) = M * Real.log n := by
    intro n
    rw [Finset.prod_const, Finset.card_univ, Real.log_pow]
  have hβ := hN.betaPos
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hN.one_le_r
  have hrLeWeight : (r : ℝ) ≤ segmentDegree β r := by
    have h1 : 60 * (r : ℝ) / β ≤ segmentDegree β r := Nat.le_ceil _
    have h2 : (r : ℝ) ≤ 60 * r / β := by
      rw [le_div_iff₀ hβ]
      have := mul_le_mul_of_nonneg_left hN.beta_le_one_twentieth hr0
      linarith only [this, hr0]
    linarith only [h1, h2]
  have hTwentyLeTheta : (20 : ℝ) ≤ Θ := by
    have h1 := hR.hInvBetaLeTheta
    have h2 : (20 : ℝ) ≤ 1 / β := by rw [le_div_iff₀ hβ]; linarith only [hN.beta_le_one_twentieth]
    linarith only [h1, h2]
  have hThetaSqLeT : Θ ^ 2 ≤ sc.T := le_trans (pow_le_pow_right₀ (by linarith only [hTwentyLeTheta]) (by norm_num)) hE.powerBound2
  have hRhoEq : (shiftedLevelCount β r : ℝ) = segmentDegree β r + 2 * r := by simp [shiftedLevelCount]
  have hWeightAddTwoRLeT : (segmentDegree β r : ℝ) + 2 * r ≤ sc.T := by
    have hWeightLeTheta : (segmentDegree β r : ℝ) ≤ Θ := hR.hSizeLeTheta
    have h3 := mul_le_mul_of_nonneg_right hTwentyLeTheta (by linarith only [hTwentyLeTheta] : (0 : ℝ) ≤ Θ)
    have e : Θ * Θ = Θ ^ 2 := by ring
    linarith only [hWeightLeTheta, h3, e, hThetaSqLeT, hrLeWeight, hTwentyLeTheta]
  have hOneLe : (1 : ℝ) ≤ shiftedLevelCount β r := by rw [hRhoEq]; linarith only [hrLeWeight, hr1]
  have hRhoLeT2 : (shiftedLevelCount β r : ℝ) ≤ sc.T := by rw [hRhoEq]; exact hWeightAddTwoRLeT
  have hScaledRhoPos : 0 < scaledHeight2 h * shiftedLevelCount β r := by
    unfold scaledHeight2; have := hN.h_pos; positivity
  have ht : 0 < t := by rw [htDef]; exact Real.toNNReal_pos.mpr hScaledRhoPos
  have htReal : (t : ℝ) = scaledHeight2 h * shiftedLevelCount β r := Real.coe_toNNReal _ hScaledRhoPos.le
  have hTLeScaledT : sc.T ≤ (t : ℝ) := by
    rw [htReal]
    refine hTLeH.trans ?_
    unfold scaledHeight2
    have := hN.h_pos
    nlinarith only [hOneLe, this]
  have hInvTLe5 : 1 / sc.T ≤ PrimePowerApproximation.lowDigitSum sc 5 := by
    unfold PrimePowerApproximation.lowDigitSum
    rw [one_div, ← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hOneLeT5 (by norm_num)
  have hGSqLeRDivT : sc.G ^ 2 ≤ R₀ / (t : ℝ) := by
    rw [le_div_iff₀ (by rw [htReal]; exact hScaledRhoPos), htReal]
    have e : sc.G ^ 2 * (scaledHeight2 h * shiftedLevelCount β r) = scaledHeight2 h * shiftedLevelCount β r * sc.G ^ 2 := by ring
    linarith only [e, hR₁]
  have htT : (1 / t : ℝ) ≤ PrimePowerApproximation.lowDigitSum sc 5 := (one_div_le_one_div_of_le hTPos4 hTLeScaledT).trans hInvTLe5
  have hLogGLeG : Real.log sc.G ≤ sc.G := (Real.log_le_sub_one_of_pos hGPos12).trans (by linarith only)
  have hDivInvGSq : sc.T / (1 / sc.G ^ 2) = sc.T * sc.G ^ 2 := by field_simp
  have hLogRatioLeThreeG : Real.log (sc.T / (1 / sc.G ^ 2)) ≤ 3 * sc.G := by
    rw [hDivInvGSq]
    have h2 : sc.T * sc.G ^ 2 ≤ sc.G ^ 3 := by
      have := mul_le_mul_of_nonneg_right hTLeG (sq_nonneg sc.G)
      have e : sc.G * sc.G ^ 2 = sc.G ^ 3 := by ring
      linarith only [this, e]
    calc Real.log (sc.T * sc.G ^ 2) ≤ Real.log (sc.G ^ 3) := Real.log_le_log (by positivity) h2
      _ = 3 * Real.log sc.G := by rw [Real.log_pow]; norm_num
      _ ≤ 3 * sc.G := by linarith only [hLogGLeG]
  have hLogRatioNonneg : 0 ≤ Real.log (sc.T / (1 / sc.G ^ 2)) := by
    apply Real.log_nonneg
    rw [hDivInvGSq]
    exact one_le_mul_of_one_le_of_one_le hOneLeT5 (one_le_pow₀ hOneLeG)
  obtain ⟨hParamPos, hParamLe, hParamGe, hParamUpper, hParamSpec⟩ := scale_linear_combination_bounds (T := sc.T) (G := sc.G) (M := M) (ρ := (shiftedLevelCount β r : ℝ))
    (L := Real.log (sc.T / (1 / sc.G ^ 2))) hTLarge12 hGLarge5 hTLeG hMNonneg hMLeT4 hOneLe hRhoLeT2 hLogRatioNonneg hLogRatioLeThreeG
  set K : ℝ := 10 ^ 4 * (M * (sc.G + 1) + 1) * Real.log (sc.G ^ 3) with hK
  obtain ⟨hK0, hKBound, hKSpec⟩ := log_shift_parameter_bounds (T := sc.T) (G := sc.G) (M := M) (ρ := (shiftedLevelCount β r : ℝ))
    hTLarge12 hGLarge5 hTLeG hMNonneg hMLeT4 hOneLe hRhoLeT2 hK
  have hEntropyLeInvTSq : sc.e ≤ (sc.T ^ 2)⁻¹ :=
    hE.power_bound.trans (inv_anti₀ (by positivity) (pow_le_pow_right₀ hOneLeT5 (by norm_num)))
  obtain ⟨hMain12, hScaleBound⟩ := scale_error_term_bounds (M := M) hTLarge12 hGLarge5 hTLeG hMLeT4 sc.tPowInvPos.le hEntropyLeInvTSq
  have hr : TransferCertificate.ApproxRegime (sc.G ^ 20) (sc.G ^ 2) (1 / sc.G ^ 2) := by
    refine ⟨?_, ?_, ?_, ?_, le_rfl, ?_, ⟨sc.ω, ?_⟩⟩
    · linarith only [le_self_pow₀ hOneLeG (show 20 ≠ 0 by norm_num), hTLarge12, hTLeG]
    · linarith only [le_self_pow₀ hOneLeG (show 2 ≠ 0 by norm_num), hTLarge12, hTLeG]
    · exact pow_le_pow_right₀ hOneLeG (by norm_num)
    · rw [← pow_mul]; exact pow_le_pow_right₀ hOneLeG (by norm_num)
    · rw [div_le_one (by positivity)]; exact one_le_pow₀ hOneLeG
    · rw [← pow_mul]; exact le_trans (pow_le_pow_right₀ hOneLeG (by norm_num)) hE.lambdaLower2
  have hpi := stacked_vanishing_approx_bound (w := w) (sc := sc) J (S := sc.G ^ 3) (K := K)
    (by linarith only [le_self_pow₀ hOneLeG (show 3 ≠ 0 by norm_num), hTLarge12, hTLeG])
    (by rw [← pow_mul]; exact le_trans (pow_le_pow_right₀ hOneLeG (by norm_num)) hE.lambdaLower2) hK0 hParamLe hKBound le_rfl
  have hTransfer18 := stacked_witt_inputs (w := w) (sc := sc) ζ hζ (S := sc.G ^ 3) (K := K)
    (by linarith only [le_self_pow₀ hOneLeG (show 3 ≠ 0 by norm_num), hTLarge12, hTLeG])
    (by rw [← pow_mul]; exact le_trans (pow_le_pow_right₀ hOneLeG (by norm_num)) hE.lambdaLower2) hK0 hParamLe hKBound le_rfl
  have hLowFiveNonneg : 0 ≤ PrimePowerApproximation.lowDigitSum sc 5 := Real.rpow_nonneg hTPos4.le _
  have hStep29 := error_le_low_digit_sum hTLarge12 hGLarge5 hTLeG hMLeRoot hMLeT4
  intro i
  refine ⟨?_, ?_⟩
  · have hH : Real.log (∏ _α : GridParameters Φ β r, (modulus7 : ℝ)) ≤ sc.T ^ 2 := by
      rw [hLogConstProd]; exact (hMulLeUSq hLogLeU).trans hUSqLeTSq
    have hl := ZetaTheory.SieveParams.WideScaleCoordinateInputs.witt_poly_inputs_coordinate_map hr (some (threePoints i)) Q (Y := StructuralData.stack fun x => (J x).toRationalApproximantFamily.toStructuralData)
      (σ := sc.T) hN.one_le_r hOneLeT5 hTLeGSq hH (hRhoLeT2.trans hTLeGSq) hParamPos hParamGe hKSpec hpi
    exact witt_shifted_mono (ZetaTheory.WeightedStepFiberCompatibility.filtered_shifted_of_witt_inputs hl) (fun _ => rfl) (hParamUpper.trans hGSqLeRDivT)
      (by linarith only [hMain12, hInvTLe5, hLowFiveNonneg])
  · have hH : Real.log (∏ _α : GridParameters Φ β r, (q₁ : ℝ)) ≤ sc.T ^ 2 := by
      rw [hLogConstProd]; exact (hMulLeUSq (hl₁.trans hR.hUSLe)).trans hUSqLeTSq
    have hl := ZetaTheory.SieveParams.WideScaleCoordinateInputs.witt_poly_inputs_coordinate_map hr (some (threePoints i)) smallModulus (Y := StructuralData.stack fun x => (ζ x).toStructuralData)
      (σ := sc.T) hN.one_le_r hOneLeT5 hTLeGSq hH (hRhoLeT2.trans hTLeGSq) hParamPos hParamGe hKSpec hTransfer18
    exact witt_shifted_mono (ZetaTheory.WeightedStepFiberCompatibility.filtered_shifted_of_witt_inputs hl) (fun _ => rfl) (hParamUpper.trans hGSqLeRDivT) hStep29

end ZetaTheory.StackedCellFamilies
