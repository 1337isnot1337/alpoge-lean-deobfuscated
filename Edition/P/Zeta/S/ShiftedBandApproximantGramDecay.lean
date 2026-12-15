/- Reading edition
Derives arbitrary inverse power bounds for the Gram pairing of a shifted band approximant
with the original partition under balance and modulus assumptions.
-/

module

public import P.ZeroEstimates.D.DyadicBandProfilesAndScaleParameters
public import P.ZeroEstimates.C.ComponentStatementsForMainAssembly
public import P.ZeroEstimates.G.GridStepFunctionLemmas
public import P.ZeroEstimates.W.WeightPairingNormEstimates
public import P.ZeroEstimates.H.HarmonicBalanceCongruenceLemmas
public import P.ZeroEstimates.D.DigitTruncationGramBound
public import P.Zeta.H.HighLowDigitSplitting
public import P.Zeta.Q.QuotientRemainderCarryEntropy
public import P.Zeta.H.HarmonicScalingForVanishingWeights
public import P.Zeta.B.BandTowerQuotientGramBound
public import P.Zeta.M.ModularCarryProbabilityBound
public import P.Zeta.A.AffineRelatedCellsPartitionDistance
public import P.Zeta.M.MeanZeroPartitionBracketLemmas
public import P.PrimeCoordinates.R.RationalFiniteDegreeElements
public import P.PrimeCoordinates.N.NondegenerateVariablesAndDigitRecombination

public import P.Zeta.I.InversePowerEntropyErrorBounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.SelectedCoordinatePairs.ShiftedBandDecay

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.SelectedCoordinatePairs.EntropyErrorBounds

set_option maxHeartbeats 800000 in
theorem shifted_band_gram_le_inv_pow (hS : BandApproximantExists) (c₁ : ℕ) :
    ∃ c : ℕ, ∀ (w : ZeroEstimates.Setup2) (sc : InfiniteDepthScaling) (g : ExtendedGridPoint), ScaleConditions2 c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ (q₀ : ℕ) [NeZero q₀], q₀.Prime → (q₀ : ℝ) ≤ sc.T →
    ∀ l L : ℕ, l + L ≤ g.K → Real.exp (L * g.η) ≤ q₀ * (1 - 1 / sc.T) →
    ∀ (a : ℕ → ℝ → ℝ≥0) (m : ℕ), m ≤ sc.n → IsDecreasingProfile m a → (∀ j μ, a j μ ≤ 1) → g.IsBandConstant a →
      (∀ j μ, a j μ ≠ 0 → ∃ i ∈ Finset.Ico l (l + L), μ ∈ g.schemeTensor i) →
    ∀ (s Q : ℕ) [NeZero s] [NeZero Q], (q₀ : ℝ) ^ m * sc.T ^ c ≤ Q → q₀ ^ m * s ≤ Q →
      Real.log Q ≤ sc.T / 2 →
    ∀ (J : w.VanishingWeights sc Q a) (B : SampleDomain → ZMod Q) (X : SampleDomain → ZMod (q₀ ^ m * s)), Uniform2 (pair2 B X) →
      pairing2 (J.Y (shift2 B (lift2 X))) (partitionValue w.A.toEquivariantModel B) ≤ (sc.T ^ c₁)⁻¹ := by
  obtain ⟨kExp, hKSpec⟩ := BandTowerMajorant.exists_majorant_quotient_gram_le hS
  obtain ⟨cI, hI⟩ := HarmonicRescaling.exists_rescaling_vanishing_weights hS (kExp + 3) (2 * c₁ + 10) (by omega) (by omega)
  refine ⟨cI + 4 * (4 * c₁ + 16) + 4, ?_⟩
  intro w sc g hR hG q₀ _ hq₀ hBoundLeT l L hlLeL hJoin a m hm hst hLeOne hon hsupp s Q _ _ hDenPos hsAux hLogQ J B X hBX
  have hHundredLeT : (100 : ℝ) ≤ sc.T := sc.hundred_le_T
  have hOneLeT : (1 : ℝ) ≤ sc.T := by linarith
  obtain ⟨⟨he, hInvBetaLeTau⟩, hK, hKEta, hTPowLeBeta, hBetaLeLo, hRegBound, hRegExtra, hThin, hYAux⟩ := hR
  have hOneLeBeta : (1 : ℝ) ≤ g.β := le_trans (one_le_pow₀ hOneLeT) hTPowLeBeta
  have hOneLeBetaT : (1 : ℝ) ≤ g.β * sc.T := by nlinarith
  have hRI : ScaleConditions2 cI sc g := ScaleConditions2.mono (by omega) ⟨⟨he, hInvBetaLeTau⟩, hK, hKEta, hTPowLeBeta, hBetaLeLo, hRegBound, hRegExtra, hThin, hYAux⟩
  have hBetaTPowLeG : (g.β * sc.T) ^ cI ≤ sc.G := le_trans (pow_le_pow_right₀ hOneLeBetaT (by omega)) hG
  obtain ⟨sc', hω, hn, hlo, hY, hT', heBound, hee, hG', hτ', hR', hQLower, hIterAux, hAgreeUpper⟩ := hI w sc g hRI hBetaTPowLeG
  have hTwoLeQ : 2 ≤ q₀ := hq₀.two_le
  have hQ0GeOne : (1 : ℝ) ≤ q₀ := by exact_mod_cast hq₀.one_lt.le
  obtain ⟨k, hExpLeQPow, hKMin⟩ := exists_pow_between_self_and_mul hTwoLeQ (A := Real.exp (3 * sc.T / 2))
    (Real.one_le_exp (by linarith))
  have hTLeExpHalf : sc.T ≤ Real.exp (sc.T / 2) := by
    have := Real.quadratic_le_exp_of_nonneg (x := sc.T / 2) (by linarith)
    nlinarith
  have hQPowExp : ((q₀ ^ k : ℕ) : ℝ) ≤ Real.exp (2 * sc.T) := by
    rw [Nat.cast_pow]
    calc (q₀ : ℝ) ^ k ≤ q₀ * Real.exp (3 * sc.T / 2) := hKMin
      _ ≤ Real.exp (sc.T / 2) * Real.exp (3 * sc.T / 2) :=
          mul_le_mul_of_nonneg_right (hBoundLeT.trans hTLeExpHalf) (Real.exp_pos _).le
      _ = Real.exp (2 * sc.T) := by rw [← Real.exp_add]; ring_nf
  have hExpLeCastPow : Real.exp (3 * sc.T / 2) ≤ ((q₀ ^ k : ℕ) : ℝ) := by rw [Nat.cast_pow]; exact hExpLeQPow
  have hQPos : (0 : ℝ) < Q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne Q)
  have hQLeExpHalf : (Q : ℝ) ≤ Real.exp (sc.T / 2) := by
    rw [← Real.log_le_iff_le_exp hQPos]; exact hLogQ
  have hOneLeTPow : (1 : ℝ) ≤ sc.T ^ (cI + 4 * (4 * c₁ + 16) + 4) := one_le_pow₀ hOneLeT
  have hqZeroPowLeQ : (q₀ : ℝ) ^ m ≤ Q := le_trans (le_mul_of_one_le_right (by positivity) hOneLeTPow) hDenPos
  have hMLeK : m ≤ k := by
    by_contra hcon
    have h1 : (q₀ : ℝ) ^ k ≤ (q₀ : ℝ) ^ m := pow_le_pow_right₀ hQ0GeOne (by omega)
    have h2 : Real.exp (sc.T / 2) < Real.exp (3 * sc.T / 2) := Real.exp_lt_exp.2 (by linarith)
    linarith
  have hTT' : sc.T ≤ sc'.T := by rw [hT']; exact le_self_pow₀ hOneLeT (by omega)
  have hTwoTLe : 2 * sc.T ≤ sc'.T := by
    rw [hT']
    have h1 : sc.T ^ 2 ≤ sc.T ^ (2 * c₁ + 10) := pow_le_pow_right₀ hOneLeT (by omega)
    nlinarith
  obtain ⟨J', hJ'⟩ := Setup2.VanishingWeights.of_le_params w J hω hn hlo hY hTT' hee hG'.ge hτ'.le
    (by rw [hY, hn, hτ']; exact J.hat)
  obtain ⟨hBAux, hNondeg3, hBX⟩ := nondegenerate_pair_iff.1 hBX
  haveI : NeZero (q₀ ^ k) := inferInstance
  obtain ⟨B₂, hB₂, hBTwoIndep⟩ := exists_nondegenerate_indep (ZMod (q₀ ^ k)) (Z := pair2 B X) (Loc.pair2 hBAux.1 hNondeg3.1)
  have hShiftNondegIndep : Uniform2 (shift2 B (lift2 X)) ∧ Indep (shift2 B (lift2 X)) X := by
    have h := Indep.shearMatrix hBAux hBX fun x : ZMod (q₀ ^ m * s) => Equiv.addRight (((x.val : ℤ)) : ZMod Q)
    exact h
  have hL : Uniform2 (fun o => B₂ o + (((shift2 B (lift2 X) o).val : ℕ) : ZMod (q₀ ^ k))) ∧
      Indep (fun o => B₂ o + (((shift2 B (lift2 X) o).val : ℕ) : ZMod (q₀ ^ k))) (pair2 B X) := by
    have h := Indep.shearMatrix hB₂ hBTwoIndep fun z : ZMod Q × ZMod (q₀ ^ m * s) =>
      Equiv.addRight ((((z.1 + ((z.2.val : ℤ) : ZMod Q)).val : ℕ) : ZMod (q₀ ^ k)))
    exact h
  have hQPowPos : 0 < q₀ ^ m := pow_pos hq₀.pos m
  have hU : ∀ o, ((((X o).val / q₀ ^ m : ℕ) : ZMod s)).val = (X o).val / q₀ ^ m := fun o =>
    ZMod.val_natCast_of_lt (Nat.div_lt_of_lt_mul (ZMod.val_lt (X o)))
  have hModVal : ∀ o, ((((X o).val % q₀ ^ m : ℕ) : ZMod (q₀ ^ m))).val = (X o).val % q₀ ^ m := fun o =>
    ZMod.val_natCast_of_lt (Nat.mod_lt _ hQPowPos)
  have hUX : determinedBy (fun o => (((X o).val / q₀ ^ m : ℕ) : ZMod s)) X := fun ω ω' h => by simp only [h]
  have hPairNondeg : Uniform2 (pair2 B X) := nondegenerate_pair_iff.2 ⟨hBAux, hNondeg3, hBX⟩
  have hu : Uniform2 (pair2 (pair2 B X) B₂) := nondegenerate_pair_iff.2 ⟨hPairNondeg, hB₂, hBTwoIndep.symm⟩
  have hTwoQPowLeQ : 2 * q₀ ^ m ≤ Q := by
    have h1 : (2 : ℝ) ≤ sc.T ^ (cI + 4 * (4 * c₁ + 16) + 4) :=
      le_trans (by linarith) (le_self_pow₀ hOneLeT (by omega))
    have h3 : (2 : ℝ) * q₀ ^ m ≤ Q :=
      calc (2 : ℝ) * q₀ ^ m ≤ sc.T ^ (cI + 4 * (4 * c₁ + 16) + 4) * q₀ ^ m :=
            mul_le_mul_of_nonneg_right h1 (by positivity)
        _ = (q₀ : ℝ) ^ m * sc.T ^ (cI + 4 * (4 * c₁ + 16) + 4) := mul_comm _ _
        _ ≤ Q := hDenPos
    exact_mod_cast h3
  obtain ⟨M, hMSpec, hLocAux, hW⟩ := CarryEntropy.exists_remainder_partner_gram_bound w hsAux hTwoQPowLeQ hu _ hU _ hModVal
  obtain ⟨J₂⟩ := hAgreeUpper a (q₀ ^ k) J.toBoundedStep hon hLeOne hExpLeCastPow hQPowExp
  have hExpLeQ : Real.exp (L * g.η) ≤ q₀ * (1 - 1 / sc'.T) := by
    refine hJoin.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    have : 1 / sc'.T ≤ 1 / sc.T := one_div_le_one_div_of_le (by linarith) hTT'
    linarith
  have hBetaTGe : (1 : ℝ) ≤ g.β * sc'.T := one_le_mul_of_one_le_of_one_le hOneLeBeta (by linarith)
  have hYPowLe : sc'.Y ^ sc'.n * (g.β * sc'.T) ^ (kExp * (sc'.n + 1)) ≤ (q₀ : ℝ) ^ k := by
    rw [hY, hn]
    have h1 : (g.β * sc'.T) ^ (kExp * (sc.n + 1)) ≤ (g.β * sc'.T) ^ ((kExp + 3) * (sc.n + 1)) :=
      pow_le_pow_right₀ hBetaTGe (Nat.mul_le_mul_right _ (by omega))
    rcases lt_or_ge (sc.Y ^ sc.n) 0 with hYPowSign | hYPowSign
    · have : sc.Y ^ sc.n * (g.β * sc'.T) ^ (kExp * (sc.n + 1)) < 0 :=
        mul_neg_of_neg_of_pos hYPowSign (by positivity)
      linarith [pow_pos (show (0 : ℝ) < q₀ by positivity) k]
    calc sc.Y ^ sc.n * (g.β * sc'.T) ^ (kExp * (sc.n + 1))
        ≤ sc.Y ^ sc.n * (g.β * sc'.T) ^ ((kExp + 3) * (sc.n + 1)) := mul_le_mul_of_nonneg_left h1 hYPowSign
      _ ≤ Real.exp (3 * sc.T / 2) := hQLower
      _ ≤ (q₀ : ℝ) ^ k := hExpLeQPow
  have hQPowLeExp : (q₀ : ℝ) ^ k ≤ Real.exp sc'.T := by
    have := hQPowExp; rw [Nat.cast_pow] at this
    exact this.trans (Real.exp_le_exp.2 hTwoTLe)
  obtain ⟨η, hEtaSpec, hEtaBound, hEta5⟩ := hKSpec w sc' g (ScaleConditions2.mono (by omega) hR') q₀ hq₀ (hBoundLeT.trans hTT') l L hlLeL hExpLeQ
    a m (by rw [hn]; exact hm) hst hLeOne hon hsupp k hMLeK hYPowLe hQPowLeExp
    (fun η h1 h2 h3 => hAgreeUpper η (q₀ ^ k) (hn ▸ h1) h2 h3 hExpLeCastPow hQPowExp)
  have hQPos2 : (0 : ℝ) < q₀ := by positivity
  have hFourBetaQ : 4 * g.β * (Q : ℝ) ≤ (q₀ : ℝ) ^ k :=
    calc 4 * g.β * (Q : ℝ) ≤ 4 * g.β * Real.exp (sc.T / 2) :=
          mul_le_mul_of_nonneg_left hQLeExpHalf (by linarith)
      _ ≤ Real.exp (3 * sc.T / 2) := hIterAux
      _ ≤ (q₀ : ℝ) ^ k := hExpLeQPow
  have hBetaPos : 0 < g.β := by linarith
  have hFourQLe : 4 * (Q : ℝ) ≤ sc.τ * (q₀ : ℝ) ^ k := by
    calc 4 * (Q : ℝ) = g.β⁻¹ * (4 * g.β * Q) := by field_simp
      _ ≤ g.β⁻¹ * (q₀ : ℝ) ^ k := mul_le_mul_of_nonneg_left hFourBetaQ (inv_nonneg.2 hBetaPos.le)
      _ ≤ sc.τ * (q₀ : ℝ) ^ k := mul_le_mul_of_nonneg_right hInvBetaLeTau (by positivity)
  have hFourQPow : 4 * (q₀ : ℝ) ^ m ≤ sc'.τ * (q₀ : ℝ) ^ k := by
    rw [hτ']; linarith [mul_le_mul_of_nonneg_left hqZeroPowLeQ (show (0 : ℝ) ≤ 4 by norm_num)]
  have hN := DigitSplit.gram_low_digit_shift_le w hMLeK J₂ hEtaSpec hEtaBound hFourQPow hEta5 hMSpec
  have hLocEq := funext hLocAux
  rw [← hLocEq] at hN
  have hWFix := hW (J₂.Y _) (J₂.fix _ hL.1)
  have hNormBound := Setup2.VanishingWeights.norm_le_of_boundedBy w J₂ hL.1
  set p : ℝ := ((q₀ ^ m : ℕ) : ℝ) / (Q : ℝ) with hp
  have hSqrtEntropyNonneg : 0 ≤ Real.sqrt (Real.binEntropy p) := Real.sqrt_nonneg _
  have he'0 : 0 ≤ sc'.e := sc'.tPowInvPos.le
  have hTNonneg : 0 ≤ sc'.T := by linarith
  have hErrNonneg : 0 ≤ 1 / sc'.T + 1000 * sc'.e * sc'.T + 50 * sc'.e * Real.sqrt sc'.T +
      2 * (2 * Real.sqrt sc'.T) * Real.sqrt (Real.binEntropy p) := by positivity
  have hGramShift : pairing2 (J₂.Y fun o => B₂ o + (((shift2 B (lift2 X) o).val : ℕ) : ZMod (q₀ ^ k)))
      (partitionValue w.A.toEquivariantModel (pair2 (pair2 B fun o => (((X o).val / q₀ ^ m : ℕ) : ZMod s)) B₂)) ≤
      1 / sc'.T + 1000 * sc'.e * sc'.T + 50 * sc'.e * Real.sqrt sc'.T +
        2 * (2 * Real.sqrt sc'.T) * Real.sqrt (Real.binEntropy p) := by
    have h1 : 2 * norm2 (J₂.Y fun o => B₂ o + (((shift2 B (lift2 X) o).val : ℕ) : ZMod (q₀ ^ k))) *
        Real.sqrt (Real.binEntropy p) ≤ 2 * (2 * Real.sqrt sc'.T) * Real.sqrt (Real.binEntropy p) :=
      mul_le_mul_of_nonneg_right (by linarith) hSqrtEntropyNonneg
    linarith only [hWFix, hN, h1]
  have hShiftDet : determinedBy (shift2 B (lift2 X)) (pair2 B X) := fun ω ω' h => by
    have h1 : B ω = B ω' := congrArg Prod.fst h
    have h2 : X ω = X ω' := congrArg Prod.snd h
    simp only [shift2, lift2, h1, h2]
  have hQuotDet : determinedBy (pair2 B fun o => (((X o).val / q₀ ^ m : ℕ) : ZMod s)) (pair2 B X) := fun ω ω' h => by
    have h1 : B ω = B ω' := congrArg Prod.fst h
    have h2 : X ω = X ω' := congrArg Prod.snd h
    simp only [pair2, h1, h2]
  have hPairDet : determinedBy (pair2 (shift2 B (lift2 X)) (pair2 B fun o => (((X o).val / q₀ ^ m : ℕ) : ZMod s))) (pair2 B X) :=
    fun ω ω' h => by
      have h1 := hShiftDet ω ω' h
      have h2 := hQuotDet ω ω' h
      simp only [pair2] at h1 h2 ⊢
      rw [h1, h2]
  have hShiftIndep6 : Indep (shift2 B (lift2 X)) B₂ := Indep.mono hBTwoIndep.symm hShiftDet (Locality.factors_through_self _)
  have hcard : (Fintype.card (ZMod (q₀ ^ k)) : ℝ) ≤ Real.exp sc'.T := by
    rw [ZMod.card]; exact hQPowExp.trans (Real.exp_le_exp.2 hTwoTLe)
  have hRatioLe : (Q : ℝ) / ((q₀ ^ k : ℕ) : ℝ) ≤ sc'.τ / 4 := by
    rw [hτ', div_le_div_iff₀ (by rw [Nat.cast_pow]; positivity) (by norm_num), Nat.cast_pow]
    linarith only [hFourQLe]
  have hO := CarryProbability.prob_add_val_carry_le hB₂ (V := fun o => (shift2 B (lift2 X) o).val) (Q := Q) (fun o => ZMod.val_lt _)
  have hpr : prob (fun o => lift2 (fun o => B₂ o + (((shift2 B (lift2 X) o).val : ℕ) : ZMod (q₀ ^ k))) o ≠
      (fun b : ZMod (q₀ ^ k) => ((b.val : ℕ) : ℤ)) (B₂ o) + ((1 : ℕ) : ℤ) * lift2 (shift2 B (lift2 X)) o) ≤ sc'.τ / 4 := by
    refine le_trans (le_of_eq ?_) (hO.trans hRatioLe)
    congr 1
    funext o
    simp only [lift2, Nat.cast_one, one_mul]
  have hd := SelectedCoordinatePairs.dist_partition_sums_of_affine_relation w J₂ J' le_rfl (fun P _ => Nat.coprime_one_left P) hB₂.1 hcard hShiftNondegIndep.1 hShiftIndep6
    (fun b : ZMod (q₀ ^ k) => ((b.val : ℕ) : ℤ)) hL.1 hpr
  have hUV : Indep (pair2 B fun o => (((X o).val / q₀ ^ m : ℕ) : ZMod s)) B₂ :=
    Indep.mono hBTwoIndep.symm hQuotDet (Locality.factors_through_self _)
  have hQuotIndep := Indep.mono hBTwoIndep.symm hPairDet (Locality.factors_through_self B₂)
  have hSumIndep : Indep (fun o => B₂ o + (((shift2 B (lift2 X) o).val : ℕ) : ZMod (q₀ ^ k)))
      (pair2 B fun o => (((X o).val / q₀ ^ m : ℕ) : ZMod s)) := Indep.mono hL.2 (Locality.factors_through_self _) hQuotDet
  have hFixMean := (gram_pair_of_indep_fixed (W := w.A.toEquivariantModel) hSumIndep (J₂.fix _ hL.1)).2
  have hQuotLoc : Loc (pair2 B fun o => (((X o).val / q₀ ^ m : ℕ) : ZMod s)) := Loc.pair2 hBAux.1 (hNondeg3.1.of_determined hUX)
  have hEntropyLe : H (pair2 B fun o => (((X o).val / q₀ ^ m : ℕ) : ZMod s)) ≤ 2 * sc.T := by
    have h1 := joint_entropy_le_add hBAux.1 (hNondeg3.1.of_determined hUX)
    have h2 := entropy_le_of_measurable hNondeg3.1 hUX
    have h3 : H B = Real.log Q := by rw [hBAux.H, ZMod.card]
    have h4 : H X ≤ Real.log Q := by
      rw [hNondeg3.H, ZMod.card]
      exact Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)) (by exact_mod_cast hsAux)
    linarith only [h1, h2, h3, h4, hLogQ, hOneLeT]
  have hEntropyBLe : H B₂ ≤ 2 * sc.T := by
    rw [hB₂.H, ZMod.card, Real.log_le_iff_le_exp (by rw [Nat.cast_pow]; positivity)]
    exact hQPowExp
  have hΛ : (1 : ℝ) ≤ sc.T ^ (c₁ + 2) := one_le_pow₀ hOneLeT
  have hTransfer := SelectedCoordinatePairs.HasUniformPathApproximation.gram_le_of_close_partition_sums w.A hQuotLoc hB₂.1 hShiftNondegIndep.1.1 hUV hQuotIndep (J₂.mean _ hL.1) (J'.mean _ hShiftNondegIndep.1)
    (J'.fix _ hShiftNondegIndep.1) hΛ hErrNonneg hEntropyLe hEntropyBLe hd hGramShift (by rw [hFixMean]; linarith only [hErrNonneg])
  have hfin : pairing2 (J.Y (shift2 B (lift2 X))) (partitionValue w.A.toEquivariantModel B) ≤
      pairing2 (J'.Y (shift2 B (lift2 X))) (partitionValue w.A.toEquivariantModel (pair2 B fun o => (((X o).val / q₀ ^ m : ℕ) : ZMod s))) := by
    rw [hJ']
    have hIndepQuot : Indep B fun o => (((X o).val / q₀ ^ m : ℕ) : ZMod s) := Indep.mono hBX (Locality.factors_through_self _) hUX
    rw [(partitionElement_pair_of_indep (W := w.A.toEquivariantModel) hIndepQuot).1]
    have h1 := inner_box_left_of_compatible (J.Y (shift2 B (lift2 X))) (partitionValue w.A.toEquivariantModel B)
      (partitionValue w.A.toEquivariantModel fun o => (((X o).val / q₀ ^ m : ℕ) : ZMod s))
    have h2 := (gram_pair_of_indep_fixed (W := w.A.toEquivariantModel) (Indep.mono hShiftNondegIndep.2 (Locality.factors_through_self _) hUX) (J.fix _ hShiftNondegIndep.1)).2
    linarith only [h1, h2]
  have hp0 : 0 ≤ p := by positivity
  have hPLeInv : p ≤ (sc.T ^ (4 * (4 * c₁ + 16)))⁻¹ := by
    have hTPowMono : sc.T ^ (4 * (4 * c₁ + 16)) ≤ sc.T ^ (cI + 4 * (4 * c₁ + 16) + 4) :=
      pow_le_pow_right₀ hOneLeT (by omega)
    have hm : (q₀ : ℝ) ^ m * sc.T ^ (4 * (4 * c₁ + 16)) ≤ Q :=
      le_trans (mul_le_mul_of_nonneg_left hTPowMono (by positivity)) hDenPos
    rw [hp, Nat.cast_pow, div_le_iff₀ hQPos, inv_mul_eq_div, le_div_iff₀ (by positivity)]
    exact hm
  have hnum := rescaled_entropy_error_le_inv_pow (cF := kExp) hHundredLeT hT' heBound hp0 hPLeInv
  linarith only [hfin, hTransfer, hnum]

end ZetaTheory.SelectedCoordinatePairs.ShiftedBandDecay
