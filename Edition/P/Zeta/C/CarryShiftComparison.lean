/- Reading edition
Compares adding the lifted residue and a small shift separately with lifting the shifted
residue, bounding the resulting family distance by twice the first low digit sum, which
controls carry effects.
-/

module
public import P.Zeta.P.PrimePowerApproximationConditions
public import P.Zeta.S.ShiftStabilityOfApproximants
public import P.ZeroEstimates.I.IntegralBasisHouseBounds
public import P.PrimeCoordinates.F.FiniteProbabilityRenamingCouplings
public import P.PrimeCoordinates.L.LocalEntropyAndDisagreementBounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.PrimePowerApproximation.ShiftEstimates2

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone

variable {w : ZeroEstimates.Setup2} {sc : InfiniteDepthScaling}

theorem carry_shift_dist_le2 (hT : isAdmissible2 sc) {q Q : ℕ} [NeZero q] [NeZero Q]
    (hLogQBound4 : Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ)) (hq : (q : ℝ) * sc.T ^ 10 ≤ Q) {a : ℕ → ℝ → ℝ≥0}
    (J : w.VanishingWeights sc Q a) {Δ : Type} [Fintype Δ] {A : SampleDomain → ZMod Q} {X : SampleDomain → ZMod q} {β : SampleDomain → Δ}
    (hA : Uniform2 A) (hX : Uniform2 X) (hβ : Loc β) (hIndepAux4 : Indep A (pair2 X β)) (hIndepXBeta : Indep X β) (κ : Δ → ℤ)
    (hκ : ∀ d, |(κ d : ℝ)| * sc.T ^ 4 ≤ q) :
    dist (J.Y fun o => A o + (((X o).val : ℕ) : ZMod Q) + ((κ (β o) : ℤ) : ZMod Q))
      (J.Y fun o => A o + (((X o + ((κ (β o) : ℤ) : ZMod q)).val : ℕ) : ZMod Q)) ≤ 2 * lowDigitSum sc 1 := by
  classical
  have hHundredLeTenPow : (100 : ℝ) ≤ 10 ^ 5000 := by
    calc (100 : ℝ) = 10 ^ 2 := by norm_num
      _ ≤ 10 ^ 5000 := pow_le_pow_right₀ (by norm_num) (by norm_num)
  have hHundredLeT : (100 : ℝ) ≤ sc.T := le_trans hHundredLeTenPow hT.1
  have hTPos : (0 : ℝ) < sc.T := by linarith
  have hOneLeT : (1 : ℝ) ≤ sc.T := by linarith
  have hQPos : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hLiftThenShiftNondeg : Uniform2 (fun o => A o + (((X o).val : ℕ) : ZMod Q) + ((κ (β o) : ℤ) : ZMod Q)) := by
    have := (Indep.shearMatrix hA hIndepAux4 fun c : ZMod q × Δ =>
      Equiv.addRight ((((c.1).val : ℕ) : ZMod Q) + ((κ c.2 : ℤ) : ZMod Q))).1
    simpa only [pair2, Equiv.coe_addRight, add_assoc] using this
  have hShiftThenLiftNondeg : Uniform2 (fun o => A o + (((X o + ((κ (β o) : ℤ) : ZMod q)).val : ℕ) : ZMod Q)) := by
    have := (Indep.shearMatrix hA hIndepAux4 fun c : ZMod q × Δ =>
      Equiv.addRight ((((c.1 + ((κ c.2 : ℤ) : ZMod q)).val : ℕ) : ZMod Q))).1
    simpa only [pair2, Equiv.coe_addRight] using this
  generalize hSumEq17 : (fun o => A o + (((X o).val : ℕ) : ZMod Q) + ((κ (β o) : ℤ) : ZMod Q)) = B at hLiftThenShiftNondeg ⊢
  generalize hBPrimeDef : (fun o => A o + (((X o + ((κ (β o) : ℤ) : ZMod q)).val : ℕ) : ZMod Q)) = B' at hShiftThenLiftNondeg ⊢
  have hno : ∀ o, (((X o + ((κ (β o) : ℤ) : ZMod q)).val : ℕ) : ℤ) = ((X o).val : ℤ) + κ (β o) →
      B o = B' o := by
    intro o h
    have e1 : B o = A o + (((X o).val : ℕ) : ZMod Q) + ((κ (β o) : ℤ) : ZMod Q) := by rw [← hSumEq17]
    have e2 : B' o = A o + (((X o + ((κ (β o) : ℤ) : ZMod q)).val : ℕ) : ZMod Q) := by rw [← hBPrimeDef]
    rw [e1, e2, add_assoc]
    congr 1
    rw [← Int.cast_natCast (R := ZMod Q) ((X o + ((κ (β o) : ℤ) : ZMod q)).val), h]
    push_cast
    ring
  have hmem : ∀ o, lift2 B o - lift2 B' o ∈ Finset.Ioo (-(Q : ℤ)) (Q : ℤ) := by
    intro o
    have h1 : (B o).val < Q := ZMod.val_lt _
    have h2 : (B' o).val < Q := ZMod.val_lt _
    simp only [Finset.mem_Ioo, lift2]
    constructor <;> omega
  let β' : SampleDomain → ↥(Finset.Ioo (-(Q : ℤ)) (Q : ℤ)) := fun o => ⟨lift2 B o - lift2 B' o, hmem o⟩
  have hZeroMemIoo : (0 : ℤ) ∈ Finset.Ioo (-(Q : ℤ)) (Q : ℤ) := by
    have : (0 : ℤ) < Q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne Q)
    simp only [Finset.mem_Ioo]; constructor <;> omega
  let c₀ : ↥(Finset.Ioo (-(Q : ℤ)) (Q : ℤ)) := ⟨0, hZeroMemIoo⟩
  have hBetaPrimeLoc : Loc β' := by
    obtain ⟨I, hI⟩ := FiniteProbability.loc_comp_binary hLiftThenShiftNondeg.1 hShiftThenLiftNondeg.1 fun b b' : ZMod Q => ((b.val : ℤ) - (b'.val : ℤ))
    refine ⟨I, ?_⟩
    intro x y hxy
    exact Subtype.ext (hI hxy)
  have hFixedShiftError : ∀ d, prob (fun o => ((X o + ((κ d : ℤ) : ZMod q)).val : ℤ) ≠ ((X o).val : ℤ) + κ d) ≤
      (sc.T ^ 4)⁻¹ := by
    intro d
    rw [Locality.prob_uniform_pred hX (fun x => ((x + ((κ d : ℤ) : ZMod q)).val : ℤ) ≠ (x.val : ℤ) + κ d)]
    unfold FiniteEntropy.prob
    rw [ZMod.card, div_le_iff₀ hQPos]
    have hc := ZeroEstimates.Field.card_wraparound_le_abs q (κ d)
    have hc' : ((Finset.univ.filter fun x : ZMod q =>
        ((x + ((κ d : ℤ) : ZMod q)).val : ℤ) ≠ (x.val : ℤ) + κ d).card : ℝ) ≤ ((κ d).natAbs : ℝ) := by
      exact_mod_cast (by convert hc)
    have habs : ((κ d).natAbs : ℝ) = |(κ d : ℝ)| := by
      rw [Nat.cast_natAbs, Int.cast_abs]
    have hk := hκ d
    have hTFourthPos : (0 : ℝ) < sc.T ^ 4 := by positivity
    have hfin : ((Finset.univ.filter fun x : ZMod q =>
        ((x + ((κ d : ℤ) : ZMod q)).val : ℤ) ≠ (x.val : ℤ) + κ d).card : ℝ) ≤ (sc.T ^ 4)⁻¹ * q :=
      (hc'.trans habs.le).trans (by rw [le_inv_mul_iff₀ hTFourthPos, mul_comm]; exact hk)
    convert hfin
  have hBetaMassSumLeOne : ∑ d, prob (fun o => β o = d) ≤ 1 := by
    have h := FiniteProbability.prob_eq_sum_over_fibers (A := fun _ => True) (W := β) (FiniteProbability.loc_const True) hβ (s := Finset.univ)
      (fun _ => Finset.mem_univ _)
    simp only [true_and] at h
    rw [← h]
    exact FiniteProbability.prob_le_one2 _
  have hBetaShiftError : prob (fun o => ((X o + ((κ (β o) : ℤ) : ZMod q)).val : ℤ) ≠ ((X o).val : ℤ) + κ (β o)) ≤
      (sc.T ^ 4)⁻¹ := by
    rw [FiniteProbability.prob_eq_sum_over_fibers (W := β) (FiniteProbability.loc_comp_binary hX.1 hβ
      (fun x d => ((x + ((κ d : ℤ) : ZMod q)).val : ℤ) ≠ (x.val : ℤ) + κ d)) hβ (s := Finset.univ)
      (fun _ => Finset.mem_univ _)]
    calc ∑ d, prob (fun o => (((X o + ((κ (β o) : ℤ) : ZMod q)).val : ℤ) ≠ ((X o).val : ℤ) + κ (β o)) ∧ β o = d)
        = ∑ d, prob (fun o => ((X o + ((κ d : ℤ) : ZMod q)).val : ℤ) ≠ ((X o).val : ℤ) + κ d) *
            prob (fun o => β o = d) := by
          refine Finset.sum_congr rfl fun d _ => ?_
          rw [← FiniteProbability.prob_and_eq_of_indep hIndepXBeta (fun x => ((x + ((κ d : ℤ) : ZMod q)).val : ℤ) ≠ (x.val : ℤ) + κ d) d]
          congr 1
          funext o
          apply propext
          constructor
          · rintro ⟨h, h'⟩; subst h'; exact ⟨h, rfl⟩
          · rintro ⟨h, h'⟩; subst h'; exact ⟨h, rfl⟩
      _ ≤ ∑ d, (sc.T ^ 4)⁻¹ * prob (fun o => β o = d) := by
          refine Finset.sum_le_sum fun d _ => ?_
          exact mul_le_mul_of_nonneg_right (hFixedShiftError d) (FiniteProbability.prob_nonneg _)
      _ = (sc.T ^ 4)⁻¹ * ∑ d, prob (fun o => β o = d) := by rw [Finset.mul_sum]
      _ ≤ (sc.T ^ 4)⁻¹ * 1 := mul_le_mul_of_nonneg_left hBetaMassSumLeOne (by positivity)
      _ = (sc.T ^ 4)⁻¹ := mul_one _
  have hp : prob (fun o => β' o ≠ c₀) ≤ (sc.T ^ 4)⁻¹ := by
    refine le_trans (FiniteProbability.prob_mono fun o h => ?_) hBetaShiftError
    intro heq
    apply h
    apply Subtype.ext
    show lift2 B o - lift2 B' o = 0
    simp only [lift2, hno o heq, sub_self]
  have hH := entropy_le_fano_const hBetaPrimeLoc c₀
  have hp0 : 0 ≤ prob (fun o => β' o ≠ c₀) := FiniteProbability.prob_nonneg _
  set x : ℝ := (sc.T ^ 4)⁻¹ with hx
  have hx0 : 0 < x := by positivity
  clear_value x
  have hTMulXEqInvCube : sc.T * x = (sc.T ^ 3)⁻¹ := by
    rw [hx, show sc.T ^ 4 = sc.T * sc.T ^ 3 by ring, mul_inv, ← mul_assoc, mul_inv_cancel₀ hTPos.ne', one_mul]
  have hx12 : x ≤ 2⁻¹ := by
    rw [hx]
    have : (2 : ℝ) ≤ sc.T ^ 4 := by
      have := le_self_pow₀ hOneLeT (by norm_num : (4 : ℕ) ≠ 0); linarith
    have h2 : (sc.T ^ 4)⁻¹ ≤ (2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) this
    exact h2
  have hBinEntropyLe2 : Real.binEntropy (prob fun o => β' o ≠ c₀) ≤ Real.binEntropy x :=
    Real.binEntropy_strictMonoOn.monotoneOn ⟨hp0, by linarith⟩ ⟨hx0.le, hx12⟩ hp
  have hBinEntropyLe : Real.binEntropy x ≤ 4 * sc.T * x + x := by
    rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog_def]
    show -x * Real.log x + -(1 - x) * Real.log (1 - x) ≤ 4 * sc.T * x + x
    have e1 : -x * Real.log x = x * Real.log x⁻¹ := by rw [Real.log_inv, mul_neg, neg_mul]
    have hNegLogComplementEq : -(1 - x) * Real.log (1 - x) = (1 - x) * Real.log (1 - x)⁻¹ := by
      rw [Real.log_inv, mul_neg, neg_mul]
    rw [e1, hNegLogComplementEq]
    have hLogInvXLeFourT : Real.log x⁻¹ ≤ 4 * sc.T := by
      rw [hx, inv_inv, Real.log_pow]
      have := Real.log_le_sub_one_of_pos hTPos
      push_cast; linarith
    have h1x : 0 < 1 - x := by linarith
    have hLogInvComplementLe : Real.log (1 - x)⁻¹ ≤ (1 - x)⁻¹ - 1 := Real.log_le_sub_one_of_pos (by positivity)
    have e2 : (1 - x) * ((1 - x)⁻¹ - 1) = x := by field_simp; ring
    have a1 : x * Real.log x⁻¹ ≤ 4 * sc.T * x :=
      calc x * Real.log x⁻¹ ≤ x * (4 * sc.T) := mul_le_mul_of_nonneg_left hLogInvXLeFourT hx0.le
        _ = 4 * sc.T * x := by ring
    have a2 : (1 - x) * Real.log (1 - x)⁻¹ ≤ (1 - x) * ((1 - x)⁻¹ - 1) :=
      mul_le_mul_of_nonneg_left hLogInvComplementLe h1x.le
    linarith
  have hcard : Real.log (Fintype.card ↥(Finset.Ioo (-(Q : ℤ)) (Q : ℤ))) ≤ 2 * sc.T := by
    have hCardIooLeTwoQ : (Fintype.card ↥(Finset.Ioo (-(Q : ℤ)) (Q : ℤ)) : ℝ) ≤ 2 * Q := by
      rw [Fintype.card_coe, Int.card_Ioo]
      exact_mod_cast (by omega : (((Q : ℤ) - -(Q : ℤ) - 1).toNat) ≤ 2 * Q)
    have hcpos : (0 : ℝ) < Fintype.card ↥(Finset.Ioo (-(Q : ℤ)) (Q : ℤ)) := by
      exact_mod_cast Fintype.card_pos_iff.mpr ⟨c₀⟩
    have hQPos2 : (0 : ℝ) < Q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne Q)
    have hl := Real.log_le_log hcpos hCardIooLeTwoQ
    rw [Real.log_mul (by norm_num) hQPos2.ne'] at hl
    have hLogTwoLeOne : Real.log 2 ≤ 1 := by
      have := Real.log_two_lt_d9; linarith
    have hTRootLeT : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T := by
      have := Real.rpow_le_rpow_of_exponent_le hOneLeT (show (1 / 1000 : ℝ) ≤ 1 by norm_num)
      rwa [Real.rpow_one] at this
    linarith
  have hcard0 : 0 ≤ Real.log (Fintype.card ↥(Finset.Ioo (-(Q : ℤ)) (Q : ℤ))) :=
    Real.log_nonneg (by exact_mod_cast Fintype.card_pos_iff.mpr ⟨c₀⟩)
  have hErrorLogCardBound : (prob fun o => β' o ≠ c₀) * Real.log (Fintype.card ↥(Finset.Ioo (-(Q : ℤ)) (Q : ℤ))) ≤
      x * (2 * sc.T) := mul_le_mul hp hcard hcard0 hx0.le
  have hEntropyLeSevenInvCube : H β' ≤ 7 * (sc.T ^ 3)⁻¹ := by
    have : H β' ≤ 6 * (sc.T * x) + x := by linarith
    have hXLeTMulX : x ≤ sc.T * x := by nlinarith
    rw [hTMulXEqInvCube] at this hXLeTMulX
    linarith
  set E : ℝ := lowDigitSum sc 1 with hE
  have hEPos : 0 < E := by rw [hE, lowDigitSum]; exact Real.rpow_pos_of_pos hTPos _
  have hInvTLeESq : sc.T⁻¹ ≤ E ^ 2 := by
    rw [hE, lowDigitSum, pow_one, ← Real.rpow_natCast, ← Real.rpow_mul hTPos.le, ← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hOneLeT (by norm_num)
  have hSevenInvCubeLeInvTDiv : 7 * (sc.T ^ 3)⁻¹ ≤ sc.T⁻¹ / 16 := by
    have h2 : (sc.T ^ 2)⁻¹ ≤ (112 : ℝ)⁻¹ := inv_anti₀ (by norm_num) (by nlinarith [hHundredLeT])
    have hTi : 0 < sc.T⁻¹ := inv_pos.mpr hTPos
    have e : (sc.T ^ 3)⁻¹ = sc.T⁻¹ * (sc.T ^ 2)⁻¹ := by rw [← mul_inv]; ring
    rw [e]
    have h3 := mul_le_mul_of_nonneg_left h2 hTi.le
    have h4 : (112 : ℝ)⁻¹ = 1 / 112 := by norm_num
    rw [h4] at h3
    linarith
  have hEntropyLeQuarterESq : H β' ≤ (E / 4) ^ 2 := by
    have : (E / 4) ^ 2 = E ^ 2 / 16 := by ring
    linarith
  have hsq : Real.sqrt (H β') ≤ E / 4 := by
    calc Real.sqrt (H β') ≤ Real.sqrt ((E / 4) ^ 2) := Real.sqrt_le_sqrt hEntropyLeQuarterESq
      _ = E / 4 := Real.sqrt_sq (by positivity)
  have hHT : H β' ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have h1 : (1 : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := Real.one_le_rpow hOneLeT (by norm_num)
    have h2 : 7 * (sc.T ^ 3)⁻¹ ≤ 1 := by
      rw [← div_eq_mul_inv, div_le_one (pow_pos hTPos 3)]; have := le_self_pow₀ hOneLeT (by norm_num : (3 : ℕ) ≠ 0); linarith
    linarith
  have key := dist_shift_le_height hT hLogQBound4 J (β := β') (fun z => (z : ℤ)) hLiftThenShiftNondeg hShiftThenLiftNondeg hBetaPrimeLoc hHT (fun o => rfl)
  linarith
end ZetaTheory.PrimePowerApproximation.ShiftEstimates2
