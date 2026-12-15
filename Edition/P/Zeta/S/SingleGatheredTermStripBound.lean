/- Reading edition
Establishes a bounded-strip estimate with parameters √T and T⁻³ for a single gathered term
constructed from admissible size parameters and a nondegenerate residue map.
-/

module

public import P.Zeta.L.LocalSequenceCoverStructure
public import P.Zeta.B.BoundedStripsForGatheredPoints

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZetaTheory.GatheredSumEstimates
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone CompleteCATZeroSpace ZeroEstimates ZeroEstimates.Field ZetaTheory.ZeroDensityData2

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem boundedStrip_gatherAt : ∃ c : ℕ, ∀ E : ZeroDensityData2 L, E.withinBounds c →
    ∀ (m q : ℕ) [NeZero q] (a : GaloisWeightFamily L) (X : SampleDomain → ResidueVector E.w.D q), E.SizeParams m a q → Uniform2 X →
      NearBoundedPoint E.w.toExt (Real.sqrt E.sc.T) (E.sc.T ^ 3)⁻¹ (E.ℛ.evalOrZero a q X) := by
  refine ⟨44, fun E hE m q _ a X hF hX => ?_⟩
  obtain ⟨hcR, hECondition, -⟩ := hE
  obtain ⟨hm1, hmn, hMoment, hOn, hAdm⟩ := hF
  have hOneLeT : (1 : ℝ) ≤ E.sc.T := le_trans (by norm_num) E.sc.hundred_le_T
  have hTPos : (0 : ℝ) < E.sc.T := lt_of_lt_of_le one_pos hOneLeT
  have hOneLeZ : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.hundred_le
  have hZNonneg : (0 : ℝ) ≤ E.Z := le_trans zero_le_one hOneLeZ
  have hZT : E.Z ^ 12 ≤ E.sc.T := (pow_le_pow_right₀ hOneLeZ (by norm_num)).trans hECondition
  have hWidthConditions : ShiftChainCondition E.w E.sc E.depth6 E.B m a := ⟨hm1, hmn, E.g, E.width_params_exist, E.hAdmit, hOn⟩
  have hD : (Fintype.card E.w.D : ℝ) ≤ E.Z := by
    have h2 : ((Fintype.card E.w.D : ℕ) : ℝ) ≤ (2 : ℝ) ^ Fintype.card E.w.D := by
      exact_mod_cast (Nat.lt_two_pow_self (n := Fintype.card E.w.D)).le
    have hP2 : (2 : ℝ) ≤ ((E.p.1.P : ℕ) : ℝ) := by
      have h5 := E.primeBound
      exact_mod_cast (by omega : 2 ≤ (E.p.1.P : ℕ))
    calc (Fintype.card E.w.D : ℝ) ≤ (2 : ℝ) ^ Fintype.card E.w.D := h2
      _ ≤ ((E.p.1.P : ℕ) : ℝ) ^ Fintype.card E.w.D := pow_le_pow_left₀ (by norm_num) hP2 _
      _ ≤ E.Z := E.pow_le
  have hsq : Real.sqrt E.Z ≤ E.Z :=
    (Real.sqrt_le_sqrt (by nlinarith : E.Z ≤ E.Z ^ 2)).trans_eq (Real.sqrt_sq hZNonneg)
  have hZCubeLeQuarterPow : E.Z ^ 3 ≤ E.sc.T ^ (1 / 4 : ℝ) := by
    have hs : 0 ≤ E.sc.T ^ (1 / 4 : ℝ) := Real.rpow_nonneg hTPos.le _
    have h4 : (E.sc.T ^ (1 / 4 : ℝ)) ^ (4 : ℕ) = E.sc.T := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hTPos.le]
      norm_num
    rw [← pow_le_pow_iff_left₀ (pow_nonneg hZNonneg 3) hs (by norm_num : (4 : ℕ) ≠ 0), h4, ← pow_mul]
    exact hZT
  have hm : (Fintype.card E.w.D : ℝ) * m * Real.log E.sc.Y ≤ E.sc.T ^ (1 / 4 : ℝ) := by
    have hCardMulMNonneg : 0 ≤ (Fintype.card E.w.D : ℝ) * m := by positivity
    calc (Fintype.card E.w.D : ℝ) * m * Real.log E.sc.Y ≤ (Fintype.card E.w.D : ℝ) * m * E.Z :=
          mul_le_mul_of_nonneg_left (E.degreeBound11.trans hsq) hCardMulMNonneg
      _ ≤ E.Z * E.Z * E.Z := mul_le_mul (mul_le_mul hD hMoment (by positivity) hZNonneg) le_rfl hZNonneg (mul_nonneg hZNonneg hZNonneg)
      _ = E.Z ^ 3 := by ring
      _ ≤ E.sc.T ^ (1 / 4 : ℝ) := hZCubeLeQuarterPow
  obtain ⟨z', hz', hd⟩ := RealizationSystem.bounded_strip_gather E.ℛ (le_trans (by norm_num) hcR) hWidthConditions hAdm hX hm (le_trans (by norm_num) hcR)
  refine ⟨z', hz', hd.trans ?_⟩
  have he : E.sc.e ≤ (E.sc.T ^ 6)⁻¹ :=
    E.width_params_exist.1.1.1.trans (inv_anti₀ (pow_pos hTPos _) (pow_le_pow_right₀ hOneLeT (by omega)))
  have hEMulTPowLeOne : E.sc.e * E.sc.T ^ 6 ≤ 1 := by
    have h := mul_le_mul_of_nonneg_right he (pow_pos hTPos 6).le
    rwa [inv_mul_cancel₀ (pow_ne_zero _ hTPos.ne')] at h
  have h1 : E.sc.e * E.sc.T ^ 5 * 2 ≤ 1 := by
    have h := mul_le_mul_of_nonneg_left (show (2 : ℝ) ≤ E.sc.T by linarith [E.sc.hundred_le_T])
      (mul_nonneg E.sc.tPowInvPos.le (pow_pos hTPos 5).le)
    calc E.sc.e * E.sc.T ^ 5 * 2 ≤ E.sc.e * E.sc.T ^ 5 * E.sc.T := h
      _ = E.sc.e * E.sc.T ^ 6 := by ring
      _ ≤ 1 := hEMulTPowLeOne
  set u : ℝ := E.sc.T ^ (1 / 4 : ℝ) with hu
  have hu0 : 0 ≤ u := Real.rpow_nonneg hTPos.le _
  have hUFourthEqT : u ^ 4 = E.sc.T := by
    rw [hu, ← Real.rpow_natCast, ← Real.rpow_mul hTPos.le]
    norm_num
  have hZPowLeU : E.Z ^ 11 ≤ u := by
    rw [← pow_le_pow_iff_left₀ (pow_nonneg hZNonneg 11) hu0 (by norm_num : (4 : ℕ) ≠ 0), hUFourthEqT, ← pow_mul]
    exact hECondition
  have hfac : (2 : ℝ) * (Nat.factorial 21 : ℝ) ≤ u :=
    le_trans (by norm_num [Nat.factorial]) ((pow_le_pow_left₀ (by norm_num) E.hundred_le 11).trans hZPowLeU)
  have h2 : 2 * u ^ 20 ≤ Real.exp u := by
    refine le_trans ?_ (Real.pow_div_factorial_le_exp u hu0 21)
    rw [le_div_iff₀ (by positivity)]
    calc 2 * u ^ 20 * (Nat.factorial 21 : ℝ) = (2 * (Nat.factorial 21 : ℝ)) * u ^ 20 := by ring
      _ ≤ u * u ^ 20 := mul_le_mul_of_nonneg_right hfac (by positivity)
      _ = u ^ 21 := by ring
  have hx : Real.exp (-u) * E.sc.T ^ 5 * 2 ≤ 1 := by
    have hTFifthEqUPow : E.sc.T ^ 5 = u ^ 20 := by rw [← hUFourthEqT]; ring
    rw [hTFifthEqUPow, Real.exp_neg, mul_assoc, inv_mul_le_iff₀ (Real.exp_pos u), mul_one]
    linarith
  rw [← one_div, le_div_iff₀ (pow_pos hTPos 3)]
  linarith

end ZetaTheory.GatheredSumEstimates

end
