/- Reading edition
Identifies the indicator step with a bounded step profile, proves it is decreasing,
establishes power inequalities for huge T, and bounds the Gram pairing of matrix blocks by
a digit-sum error.
-/

module

public import P.Zeta.I.InterpolatedLayerProfiles
public import P.Zeta.H.HarmonicBalanceParameterBundle
public import P.Zeta.M.MatrixBlockCertificate
public import P.Zeta.P.PrimeFibreFrameComparison
public import P.Zeta.F.FixedPolarApproximantExists
public import P.Zeta.G.GramBoundFromFixedApprox
public import P.Zeta.G.GramPairingAggregateBound
public import P.Zeta.I.IndicatorStepFamily
public import P.Zeta.L.LogGridStepProfiles
public import P.Zeta.P.PascalShiftMatrixAlgebra
public import P.Zeta.W.WeightedPushedFamilyValuation
public import P.ZeroEstimates.I.IndexEquivalenceInvariance
public import P.ZeroEstimates.C.CATZeroMidpointAndLayeredSumDistance

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.SieveParams.averagedWeightProfile.MatrixBlockGram

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate ZetaTheory.ProjectiveLineShells ZetaTheory.SieveParams ZetaTheory.SieveParams.averagedWeightProfile

theorem indicatorStep_eq_bounded (h η : ℝ) (r : ℕ) (k₀ : ℤ) :
    indicatorStep h η r k₀ = (ShearedNodeEstimates.indicatorStepFamily η r k₀).toBoundedStep h η := by
  unfold indicatorStep
  congr 1
  funext j k
  simp only [ShearedNodeEstimates.indicatorStepFamily, InLowerRange]
  by_cases h1 : j < r <;> by_cases h2 : k₀ ≤ k <;> by_cases h3 : k < logTwoIndex η <;> simp [h1, h2, h3]

theorem indicatorStep_decreasing (h η : ℝ) {r n : ℕ} (k₀ : ℤ) (hrn : r ≤ n) : IsDecreasingProfile n (indicatorStep h η r k₀) := by
  rw [indicatorStep_eq_bounded]
  exact ZeroEstimates.Cone.StageBounds.is_decreasing_profile_mono9 (WeightSystem.toBoundedStep_isBounded (ShearedNodeEstimates.indicatorStep_withinBounds η r k₀) h η) hrn

theorem nodeFrameSum_bound {w : ZeroEstimates.Setup2} (P : Nat.Primes) (h7 : 7 ≤ (P : ℕ)) {n m : ℕ} {s : ℕ → ℝ → ℝ≥0}
    (hs : IsDecreasingProfile n s) {E : SampleDomain → Unit × Fin (m + 1) → ZMod ((P : ℕ) ^ n)} (hE : Uniform2 E) :
    GradedFlag.nodeFrameSum (w := w) P n (fun _ : Unit => fun _ : Fin (m + 1) => s) E (some 0) =
      Cone.coneSum2 (w.sys P h7) n (fun _ => s) E := by
  unfold GradedFlag.nodeFrameSum
  rw [dif_pos h7]
  have hUnitBoxSum : ∀ u : Unit → (w.core P).W'.M.F, coneSum Finset.univ u = u () := by
    intro u
    unfold coneSum
    rw [Finset.univ_unique, Finset.toList_singleton]
    simp [MetricCone.box_zero]
  rw [hUnitBoxSum]
  show finiteShellPoint (w.sys P h7) n (fun _ : Fin (m + 1) => s) (fun o l => E o ((), l)) 0 = _
  unfold finiteShellPoint
  have hEvalZeroEq : (fun ω => binomialMatrix (((0 : ℤ) : ZMod ((P : ℕ) ^ n))) (fun l : Fin (m + 1) => E ω ((), l))) =
      fun ω l => E ω ((), l) := by
    funext ω
    rw [Int.cast_zero]
    unfold binomialMatrix
    rw [pascalShiftMatrix_zero, Matrix.one_mulVec]
  rw [hEvalZeroEq]
  let e : Fin (m + 1) ≃ Unit × Fin (m + 1) :=
    { toFun := fun l => ((), l), invFun := fun x => x.2, left_inv := fun _ => rfl,
      right_inv := fun x => by cases x; rfl }
  exact ZeroEstimates.Cone.layered_digit_sum_family_reindex (w.sys P h7) e (a := fun _ => s) (fun _ => hs) hE

theorem exists_root_with_rpow_identity {T : ℝ} (hT : (10 : ℝ) ^ 5000 ≤ T) :
    ∃ c : ℝ, 5 / 2 ≤ c ∧ c ^ 10935 = T ∧ ∀ k : ℕ, T ^ ((k : ℝ) / 10935) = c ^ k := by
  have hOneLeT5 : (1 : ℝ) ≤ T := le_trans (one_le_pow₀ (by norm_num)) hT
  have hTPos4 : (0 : ℝ) < T := lt_of_lt_of_le one_pos hOneLeT5
  refine ⟨T ^ (1 / 10935 : ℝ), ?_⟩
  have hPowEstimate2 : ∀ k : ℕ, T ^ ((k : ℝ) / 10935) = (T ^ (1 / 10935 : ℝ)) ^ k := fun k => by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hTPos4.le]; congr 1; ring
  have hCLogTNonneg : (T ^ (1 / 10935 : ℝ)) ^ 10935 = T := by
    rw [← hPowEstimate2 10935]; norm_num
  refine ⟨?_, hCLogTNonneg, hPowEstimate2⟩
  have h1 : (10 : ℝ) ^ (5000 / 10935 : ℝ) ≤ T ^ (1 / 10935 : ℝ) := by
    calc (10 : ℝ) ^ (5000 / 10935 : ℝ) = ((10 : ℝ) ^ (5000 : ℕ)) ^ (1 / 10935 : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
      _ ≤ T ^ (1 / 10935 : ℝ) := Real.rpow_le_rpow (by positivity) hT (by norm_num)
  have h3 : (10 : ℝ) ^ (2 / 5 : ℝ) ≤ (10 : ℝ) ^ (5000 / 10935 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
  have h4 : (5 / 2 : ℝ) ≤ (10 : ℝ) ^ (2 / 5 : ℝ) := by
    have h5 : ((10 : ℝ) ^ (2 / 5 : ℝ)) ^ 5 = 100 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
    by_contra hlt
    push_neg at hlt
    have hFifthPowLt := pow_lt_pow_left₀ hlt (Real.rpow_nonneg (by norm_num) _) (by norm_num : (5 : ℕ) ≠ 0)
    rw [h5] at hFifthPowLt
    norm_num at hFifthPowLt
  linarith

theorem eleven_mul_rpow_le_quarter {T : ℝ} (hT : (10 : ℝ) ^ 5000 ≤ T) : 11 * T ^ (-((1 / 3 : ℝ) ^ 6)) ≤ 1 / 4 := by
  have hTPos4 : (0 : ℝ) < T := lt_of_lt_of_le (by positivity) hT
  obtain ⟨c, hc, -, hPowEstimate2⟩ := exists_root_with_rpow_identity hT
  have hRpowEq : T ^ (-((1 / 3 : ℝ) ^ 6)) = (c ^ 15)⁻¹ := by
    rw [Real.rpow_neg hTPos4.le, ← hPowEstimate2 15]; norm_num
  rw [hRpowEq]
  have hFortyFourLeCPow : (44 : ℝ) ≤ c ^ 15 := by
    have := pow_le_pow_left₀ (by norm_num) hc 15
    norm_num at this
    linarith
  have hCFifteenPos : 0 < c ^ 15 := by linarith
  rw [← div_eq_mul_inv, div_le_iff₀ hCFifteenPos]
  linarith

theorem combined_error_le_neg_rpow_seven {T K lq e : ℝ} (hT : (10 : ℝ) ^ 5000 ≤ T) (hK1 : 1 ≤ K) (hK : K ≤ T ^ (1 / 100000 : ℝ))
    (hLqNonneg3 : 0 ≤ lq) (hlq : lq ≤ T ^ (1 / 1000 : ℝ)) (he : e ≤ T ^ (-20 : ℝ)) :
    (11 * T ^ (-((1 / 3 : ℝ) ^ 6)) + 4 * T ^ (-((1 / 3 : ℝ) ^ 1)) + 1 * Real.sqrt K / T) *
        Real.sqrt (K * lq) + 1000 * 1 * e * T * K ≤ T ^ (-((1 / 3 : ℝ) ^ 7)) := by
  have hOneLeT5 : (1 : ℝ) ≤ T := le_trans (one_le_pow₀ (by norm_num)) hT
  have hTPos4 : (0 : ℝ) < T := lt_of_lt_of_le one_pos hOneLeT5
  obtain ⟨c, hc, hCLogTNonneg, hPowEstimate2⟩ := exists_root_with_rpow_identity hT
  have hc0 : 0 < c := by linarith
  have hRpowEq : T ^ (-((1 / 3 : ℝ) ^ 6)) = (c ^ 15)⁻¹ := by
    rw [Real.rpow_neg hTPos4.le, ← hPowEstimate2 15]; norm_num
  have hTPowEqInvCFifth : T ^ (-((1 / 3 : ℝ) ^ 7)) = (c ^ 5)⁻¹ := by
    rw [Real.rpow_neg hTPos4.le, ← hPowEstimate2 5]; norm_num
  have e1 : T ^ (-((1 / 3 : ℝ) ^ 1)) ≤ (c ^ 15)⁻¹ := by
    rw [← hRpowEq]; exact Real.rpow_le_rpow_of_exponent_le hOneLeT5 (by norm_num)
  have hKc : K ≤ c := by
    refine hK.trans ?_
    have h1 := hPowEstimate2 1
    rw [pow_one] at h1
    rw [← h1]
    exact Real.rpow_le_rpow_of_exponent_le hOneLeT5 (by norm_num)
  have hKLogBound : K * lq ≤ (c ^ 6) ^ 2 := by
    rw [← pow_mul, ← hPowEstimate2 12]
    calc K * lq ≤ T ^ (1 / 100000 : ℝ) * T ^ (1 / 1000 : ℝ) :=
          mul_le_mul hK hlq hLqNonneg3 (Real.rpow_nonneg hTPos4.le _)
      _ = T ^ ((1 / 100000 : ℝ) + 1 / 1000) := (Real.rpow_add hTPos4 _ _).symm
      _ ≤ T ^ (((6 * 2 : ℕ) : ℝ) / 10935) := Real.rpow_le_rpow_of_exponent_le hOneLeT5 (by norm_num)
  have hs : Real.sqrt (K * lq) ≤ c ^ 6 :=
    (Real.sqrt_le_sqrt hKLogBound).trans_eq (Real.sqrt_sq (by positivity))
  have hsK : Real.sqrt K ≤ c := Real.sqrt_le_iff.mpr ⟨hc0.le, by nlinarith⟩
  have hCTwentiethLeT : c ^ 20 ≤ T := by
    rw [← hCLogTNonneg]; exact pow_le_pow_right₀ (by linarith) (by norm_num)
  have hCTwentiethPos : 0 < c ^ 20 := by positivity
  have hETLeInvT : e * T ≤ T⁻¹ := by
    have h1 : T ^ (-20 : ℝ) ≤ T ^ (-2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hOneLeT5 (by norm_num)
    have h2 : T ^ (-2 : ℝ) = (T ^ 2)⁻¹ := by rw [Real.rpow_neg hTPos4.le]; norm_num
    calc e * T ≤ (T ^ 2)⁻¹ * T := mul_le_mul_of_nonneg_right (he.trans (h1.trans h2.le)) hTPos4.le
      _ = T⁻¹ := by rw [sq, mul_inv, mul_assoc, inv_mul_cancel₀ hTPos4.ne', mul_one]
  have hSqrtKDivTLe : 1 * Real.sqrt K / T ≤ (c ^ 15)⁻¹ := by
    rw [one_mul, div_le_iff₀ hTPos4]
    calc Real.sqrt K ≤ c := hsK
      _ ≤ c ^ 5 := le_self_pow₀ (by linarith) (by norm_num)
      _ = (c ^ 15)⁻¹ * c ^ 20 := by field_simp; try ring
      _ ≤ (c ^ 15)⁻¹ * T := mul_le_mul_of_nonneg_left hCTwentiethLeT (by positivity)
  have hb1 : 11 * T ^ (-((1 / 3 : ℝ) ^ 6)) + 4 * T ^ (-((1 / 3 : ℝ) ^ 1)) + 1 * Real.sqrt K / T ≤
      16 * (c ^ 15)⁻¹ := by
    rw [hRpowEq]; linarith [e1, hSqrtKDivTLe]
  have hCombinedErrorBound : (11 * T ^ (-((1 / 3 : ℝ) ^ 6)) + 4 * T ^ (-((1 / 3 : ℝ) ^ 1)) + 1 * Real.sqrt K / T) *
      Real.sqrt (K * lq) ≤ 16 * (c ^ 15)⁻¹ * c ^ 6 :=
    mul_le_mul hb1 hs (Real.sqrt_nonneg _) (by positivity)
  have hETKBound : 1000 * 1 * e * T * K ≤ 1000 * (c ^ 19)⁻¹ := by
    have hTi : T⁻¹ ≤ (c ^ 20)⁻¹ := inv_anti₀ hCTwentiethPos hCTwentiethLeT
    calc 1000 * 1 * e * T * K = 1000 * (e * T) * K := by ring
      _ ≤ 1000 * (c ^ 20)⁻¹ * c :=
          mul_le_mul (mul_le_mul_of_nonneg_left (hETLeInvT.trans hTi) (by norm_num)) hKc (by linarith)
            (by positivity)
      _ = 1000 * (c ^ 19)⁻¹ := by field_simp; try ring
  have key : 16 * c ^ 10 + 1000 ≤ c ^ 14 := by
    have h4 : (39 : ℝ) ≤ c ^ 4 := by
      have := pow_le_pow_left₀ (by norm_num) hc 4
      norm_num at this
      linarith
    have hNineThousandLeCTenth : (9000 : ℝ) ≤ c ^ 10 := by
      have := pow_le_pow_left₀ (by norm_num) hc 10
      norm_num at this
      linarith
    have hCFourteenthEq : c ^ 14 = c ^ 10 * c ^ 4 := by ring
    nlinarith
  have hfin : 16 * (c ^ 15)⁻¹ * c ^ 6 + 1000 * (c ^ 19)⁻¹ ≤ (c ^ 5)⁻¹ := by
    have hCNineteenPos : 0 < c ^ 19 := by positivity
    calc 16 * (c ^ 15)⁻¹ * c ^ 6 + 1000 * (c ^ 19)⁻¹ = (16 * c ^ 10 + 1000) / c ^ 19 := by
          field_simp; try ring
      _ ≤ c ^ 14 / c ^ 19 := div_le_div_of_nonneg_right key hCNineteenPos.le
      _ = (c ^ 5)⁻¹ := by field_simp; try ring
  rw [hTPowEqInvCFifth]
  linarith [hCombinedErrorBound, hETKBound, hfin]

end ZetaTheory.SieveParams.averagedWeightProfile.MatrixBlockGram

namespace ZetaTheory.SieveParams.averagedWeightProfile

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate ZetaTheory.ProjectiveLineShells ZetaTheory.SieveParams MatrixBlockGram

theorem matrixBlock_gram_le : ∃ c : ℕ, ∃ C : ℝ, ∀ {w : ZeroEstimates.Setup2} {sc : InfiniteDepthScaling} {h η β : ℝ} {r : ℕ} {Φ : Type}
    [Fintype Φ] [DecidableEq Φ] {k₀ : ℤ} {Θ z lo U radius3 US zc : ℝ} {modulus7 Q smallModulus : ℕ} [NeZero modulus7] [NeZero Q]
    [NeZero smallModulus],
    ParameterSet h η β r k₀ → ScaleConditions2 c Θ w sc h η β r Φ k₀ z lo U radius3 US zc 0 0 0 0 0 → ModulusBounds2 β r sc radius3 US modulus7 Q →
    radius3 ≤ Real.log Q → sc.T ^ C * smallModulus ≤ Q → zc ≤ Real.log smallModulus →
    ∀ (weightFamily : ∀ x : GridParameters Φ β r, w.VanishingWeights sc modulus7 (segmentStepProfile h η β r k₀ (x.1.2 : ℕ) (x.2 : ℕ))) (α : Φ × Fin (r + 1))
      (B' : SampleDomain → Unit × Fin (segmentDegree β r + 1) → ZMod Q) (Z : SampleDomain → Unit × Fin (segmentDegree β r + 1) → ZMod smallModulus),
      Uniform2 (fun o => (B' o, Z o)) →
      pairing2 ((matrixBlock h η β r k₀ Q weightFamily α).Y fun o => liftAdd (B' o) (Z o)) (partitionValue w.A.toEquivariantModel B') ≤ PrimePowerApproximation.lowDigitSum sc 7 := by
  obtain ⟨c₁, h₁⟩ := matrixBlock_full_and_witt
  obtain ⟨c₂, h₂⟩ := primeFibre_approx_frameSum
  obtain ⟨c₃, h₃⟩ := exists_fixed_polar_approx
  refine ⟨max c₁ (max c₂ c₃), 10, ?_⟩
  intro w sc h η β r Φ _ _ k₀ Θ z lo U radius3 US zc modulus7 Q smallModulus _ _ _ hSumMul hBalance hBalanceAux hRadiusLe hModulusRatio hZcLe weightFamily α B' Z hPairNondeg
  have hR₁ := ScaleConditions2.mono (le_max_left _ _) hBalance
  have hR₂ := ScaleConditions2.mono ((le_max_left _ _).trans (le_max_right _ _)) hBalance
  have hBalanceMono := ScaleConditions2.mono ((le_max_right _ _).trans (le_max_right _ _)) hBalance
  have hScaleParams : PrimePowerApproximation.isAdmissible2 sc := hBalance.env.prime_power_scale_of_bounds
  have hT : (10 : ℝ) ^ 5000 ≤ sc.T := hScaleParams.1
  have hOneLeT5 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hT
  have hTPos4 : (0 : ℝ) < sc.T := lt_of_lt_of_le one_pos hOneLeT5
  have hCardUnitFin : Fintype.card (Unit × Fin (segmentDegree β r + 1)) = segmentDegree β r + 1 := by simp
  have hOneLeCardUnitFin : (1 : ℝ) ≤ Fintype.card (Unit × Fin (segmentDegree β r + 1)) := by
    rw [hCardUnitFin]; push_cast; linarith [(Nat.cast_nonneg (segmentDegree β r) : (0 : ℝ) ≤ segmentDegree β r)]
  have hCardUnitFinLe : (Fintype.card (Unit × Fin (segmentDegree β r + 1)) : ℝ) ≤ sc.T ^ (1 / 100000 : ℝ) := by
    refine le_trans ?_ hBalance.card_le
    exact_mod_cast Fintype.card_le_of_injective
      (fun b : Unit × Fin (segmentDegree β r + 1) => ((α, b.2) : GridParameters Φ β r)) fun x y hxy => by
        obtain ⟨⟨⟩, i⟩ := x
        obtain ⟨⟨⟩, j⟩ := y
        simp only [Prod.mk.injEq] at hxy
        rw [hxy.2]
  have hσ : (Fintype.card (Unit × Fin (segmentDegree β r + 1)) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) :=
    hCardUnitFinLe.trans (Real.rpow_le_rpow_of_exponent_le hOneLeT5 (by norm_num))
  have hS' := hBalanceAux
  obtain ⟨hQLeAux, -, hLogUpper4, hQAux14, hSizeAux⟩ := hS'
  have hQPos : (0 : ℝ) < Q := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne Q))
  have hAuxModulusPos : (0 : ℝ) < smallModulus := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne smallModulus))
  have hK1 : (1 : ℝ) ≤ (4 : ℝ) ^ segmentDegree β r * (segmentDegree β r + 1) * sc.T ^ 10 :=
    one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num))
        (by linarith [(Nat.cast_nonneg (segmentDegree β r) : (0 : ℝ) ≤ segmentDegree β r)]))
      (one_le_pow₀ hOneLeT5)
  have hQLeBound : (Q : ℝ) ≤ modulus7 := le_trans (le_mul_of_one_le_left hQPos.le hK1) hQLeAux
  have hLogQNonneg2 : 0 ≤ Real.log Q := Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne Q))
  have hLogQLe : Real.log Q ≤ Real.log modulus7 := Real.log_le_log hQPos hQLeBound
  have hLogUpperQLeTRoot : Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ) := by linarith
  have hLogQLeUS : Real.log Q ≤ US := hLogQLe.trans hLogUpper4
  have hAuxMulTPowLeQ : (smallModulus : ℝ) * sc.T ^ 10 ≤ Q := by
    rw [show (10 : ℝ) = ((10 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at hModulusRatio
    linarith
  have hAuxLeQ : (smallModulus : ℝ) ≤ Q := le_trans (le_mul_of_one_le_right hAuxModulusPos.le (one_le_pow₀ hOneLeT5)) hAuxMulTPowLeQ
  have hLogAuxLeUS : Real.log smallModulus ≤ US := (Real.log_le_log hAuxModulusPos hAuxLeQ).trans hLogQLeUS
  have hsup := hBalance.exists_good_modulus (ShearedNodeEstimates.indicatorStepFamily η r k₀) (ShearedNodeEstimates.indicatorStep_withinBounds η r k₀)
  rw [← indicatorStep_eq_bounded] at hsup
  obtain ⟨supWitness⟩ := hsup.1 Q hRadiusLe hLogQLeUS
  obtain ⟨ζ, -⟩ := hsup.2 smallModulus hZcLe hLogAuxLeUS
  have hs : IsDecreasingProfile sc.n (indicatorStep h η r k₀) := indicatorStep_decreasing h η k₀ hBalance.r_le
  have hWeightEstimate := (h₁ hSumMul hR₁ hBalanceAux weightFamily α).1
  have hP : ∀ P ∈ sc.ω.S, ∀ h7 : 7 ≤ (P : ℕ),
      ∀ E : SampleDomain → Unit × Fin (segmentDegree β r + 1) → ZMod ((P : ℕ) ^ sc.n), Uniform2 E →
        pairing2 (primeFibreInterp h η β r k₀ w sc.n (α.2 : ℕ) P E) (partitionValue (w.core P).W' B') ≤
          1 * pairing2 (Cone.coneSum2 (w.sys P h7) sc.n (fun _ => indicatorStep h η r k₀) E) (partitionValue (w.core P).W' B') +
            4 * PrimePowerApproximation.lowDigitSum sc 1 * norm2 (partitionValue (w.core P).W' B') := by
    intro P hPIn h7 E hE
    haveI : (w.core P).W'.IsDense := (w.core P).dense
    obtain ⟨-, hLocalSpec, hEqv, hFixed⟩ := h₂ hSumMul hR₂ P hPIn (α.2 : ℕ)
    obtain ⟨u₀, hBaseWitness, hWitnessEstimate⟩ := h₃ hSumMul hBalanceMono P hPIn (α.2 : ℕ)
    have hle : ApproxLe (PrimePowerApproximation.lowDigitSum sc 1) (primeFibreInterp h η β r k₀ w sc.n (α.2 : ℕ) P)
        (fun E => Cone.coneSum2 (w.sys P h7) sc.n (fun _ => indicatorStep h η r k₀) E) := by
      intro E₁ E₂ h12
      have h2 := hLocalSpec E₁ E₂ h12
      beta_reduce at h2 ⊢
      rwa [nodeFrameSum_bound P h7 hs (Locality.nondegenerate_snd_of_pair h12)] at h2
    have hV : Loc B' := (Locality.nondegenerate_fst_of_pair (E := B') (E' := Z) hPairNondeg).1
    have key := gram_le_of_approx_fixed (w.sys P h7) hs hEqv hFixed hle hBaseWitness
      (fun E hE => (fixed_polar_iff_fixed_proj_eq_zero _).1 (hWitnessEstimate E hE).1) (fun E hE => (hWitnessEstimate E hE).1) (fun E hE => (hWitnessEstimate E hE).2.1)
      (fun E hE => (hWitnessEstimate E hE).2.2) hE hV
    linarith [key]
  have hε0 : 0 ≤ 11 * PrimePowerApproximation.lowDigitSum sc 6 := mul_nonneg (by norm_num) (Real.rpow_nonneg hTPos4.le _)
  have hε : 11 * PrimePowerApproximation.lowDigitSum sc 6 ≤ 1 / 4 := eleven_mul_rpow_le_quarter hT
  have hFourMulNonneg : 0 ≤ 4 * PrimePowerApproximation.lowDigitSum sc 1 := mul_nonneg (by norm_num) (Real.rpow_nonneg hTPos4.le _)
  have hSupEstimate := GramAggregate.gram_bound_combination hScaleParams hσ (fun _ : Unit × Fin (segmentDegree β r + 1) => supWitness) ζ hAuxMulTPowLeQ hLogUpperQLeTRoot
    hSizeAux hWeightEstimate hε0 hε zero_le_one hFourMulNonneg hPairNondeg hP
  refine hSupEstimate.trans ?_
  unfold PrimePowerApproximation.lowDigitSum
  exact combined_error_le_neg_rpow_seven hT hOneLeCardUnitFin hCardUnitFinLe hLogQNonneg2 hLogUpperQLeTRoot hScaleParams.2.2

end ZetaTheory.SieveParams.averagedWeightProfile

end
