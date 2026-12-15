/- Reading edition
Collects auxiliary estimates for interpolation, including balance of modular subtraction,
numerical bounds by low-digit sums, and scaling behaviour of projections, Gram forms and
norms.
-/

module
public import P.Zeta.F.FrameGramDefinitions
public import P.ZeroEstimates.C.ComponentStatementsForMainAssembly
public import P.Zeta.P.PrimePowerApproximationConditions
public import P.Zeta.G.GradedFamilyChartAveraging
import P.PrimeCoordinates.F.FixedPointProjectionsInConeGeometry
import P.PrimeCoordinates.F.FixedPointProjectionStabilizer
import P.Auxiliary.C.ConeMetricInnerProductLemmas

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.BlockIndex3.ModulusChangeEstimates

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate

theorem subVal_isBalanced2 (q q' : ℕ) [NeZero q] [NeZero q'] :
    isBalancedMap (fun a : ZMod q × ZMod q' => a.1 - ((a.2.val : ℕ) : ZMod q)) := by
  intro c
  let e : {a : ZMod q × ZMod q' // a.1 - ((a.2.val : ℕ) : ZMod q) = c} ≃ ZMod q' :=
    { toFun := fun a => a.1.2
      invFun := fun x => ⟨(c + ((x.val : ℕ) : ZMod q), x), by simp⟩
      left_inv := by
        rintro ⟨⟨z, x⟩, hp⟩
        subst hp
        exact Subtype.ext (Prod.ext (by simp) rfl)
      right_inv := fun x => rfl }
  rw [(Nat.card_congr e).trans Nat.card_eq_fintype_card, Fintype.card_prod, mul_comm]

theorem dist_sum_le_lowDigitSum_four {sc : InfiniteDepthScaling} (hT : PrimePowerApproximation.isAdmissible2 sc) {dA d D' : ℝ} (hDALe3 : dA ≤ 2 * PrimePowerApproximation.lowDigitSum sc 2) (hPowDvdPow : 0 ≤ d)
    (hDNonneg8 : 0 ≤ D') (hD' : D' ≤ sc.T ^ (1 / 100 : ℝ))
    (hd : d ^ 2 ≤ sc.T ^ (1 / 100 : ℝ) * PrimePowerApproximation.lowDigitSum sc 2 +
      4 * PrimePowerApproximation.lowDigitSum sc 3 * √(D' ^ 2 + sc.T ^ (1 / 100 : ℝ) * PrimePowerApproximation.lowDigitSum sc 2) + 4 * PrimePowerApproximation.lowDigitSum sc 3 ^ 2) :
    dA + d ≤ PrimePowerApproximation.lowDigitSum sc 4 := by
  have hTPos4 : (10 : ℝ) ^ 5000 ≤ sc.T := hT.1
  have hTPos : 0 < sc.T := lt_of_lt_of_le (by positivity) hTPos4
  have hOneLeT5 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hTPos4
  set u : ℝ := sc.T ^ (1 / 8100 : ℝ) with hu
  have hu1 : 1 ≤ u := Real.one_le_rpow hOneLeT5 (by norm_num)
  have hu0 : 0 < u := by linarith
  have hPowerBound15 : ∀ k : ℕ, sc.T ^ ((k : ℝ) / 8100) = u ^ k := fun k => by
    rw [hu, ← Real.rpow_natCast, ← Real.rpow_mul hTPos.le]
    congr 1
    ring
  have h2 : PrimePowerApproximation.lowDigitSum sc 2 = (u ^ 900)⁻¹ := by
    rw [← hPowerBound15, ← Real.rpow_neg hTPos.le]
    unfold PrimePowerApproximation.lowDigitSum
    norm_num
  have h3 : PrimePowerApproximation.lowDigitSum sc 3 = (u ^ 300)⁻¹ := by
    rw [← hPowerBound15, ← Real.rpow_neg hTPos.le]
    unfold PrimePowerApproximation.lowDigitSum
    norm_num
  have h4 : PrimePowerApproximation.lowDigitSum sc 4 = (u ^ 100)⁻¹ := by
    rw [← hPowerBound15, ← Real.rpow_neg hTPos.le]
    unfold PrimePowerApproximation.lowDigitSum
    norm_num
  have hTHundredthEqUPow : sc.T ^ (1 / 100 : ℝ) = u ^ 81 := by
    rw [← hPowerBound15]
    norm_num
  have hTEq10 : sc.T = u ^ 8100 := by
    rw [← hPowerBound15]
    norm_num
  have hSixLeUNinth : (6 : ℝ) ≤ u ^ 9 := by
    by_contra hlt
    push_neg at hlt
    have e1 : (u ^ 9) ^ 900 ≤ 6 ^ 900 := pow_le_pow_left₀ (by positivity) hlt.le 900
    have hPowLt2 : (6 : ℝ) ^ 900 < 10 ^ 5000 :=
      lt_of_lt_of_le (pow_lt_pow_left₀ (by norm_num) (by norm_num) (by norm_num))
        (pow_le_pow_right₀ (by norm_num) (by norm_num))
    have hTLtSelf : sc.T < sc.T :=
      calc sc.T = u ^ 8100 := hTEq10
        _ = (u ^ 9) ^ 900 := by rw [← pow_mul]
        _ ≤ 6 ^ 900 := e1
        _ < 10 ^ 5000 := hPowLt2
        _ ≤ sc.T := hTPos4
    exact lt_irrefl _ hTLtSelf
  set a : ℝ := (u ^ 109)⁻¹ with ha
  have ha0 : 0 < a := by positivity
  have hASqEqInvUPow : a ^ 2 = (u ^ 218)⁻¹ := by rw [ha, inv_pow, ← pow_mul]
  have hinv : ∀ m n : ℕ, n ≤ m → (u ^ m)⁻¹ ≤ (u ^ n)⁻¹ := fun m n hnm =>
    inv_anti₀ (pow_pos hu0 n) (pow_le_pow_right₀ hu1 hnm)
  have hsq : √(D' ^ 2 + sc.T ^ (1 / 100 : ℝ) * PrimePowerApproximation.lowDigitSum sc 2) ≤ 2 * u ^ 81 := by
    have hDPrimeSqLeUPowSq : D' ^ 2 ≤ (u ^ 81) ^ 2 := pow_le_pow_left₀ hDNonneg8 (by rwa [hTHundredthEqUPow] at hD') 2
    have hs1 : sc.T ^ (1 / 100 : ℝ) * PrimePowerApproximation.lowDigitSum sc 2 ≤ 1 := by
      rw [hTHundredthEqUPow, h2, show u ^ 900 = u ^ 81 * u ^ 819 by ring, mul_inv, ← mul_assoc, mul_inv_cancel₀ (by positivity),
        one_mul]
      exact inv_le_one_of_one_le₀ (one_le_pow₀ hu1)
    have hOneLeUPowEightyOne : 1 ≤ u ^ 81 := one_le_pow₀ hu1
    calc √(D' ^ 2 + sc.T ^ (1 / 100 : ℝ) * PrimePowerApproximation.lowDigitSum sc 2) ≤ √((2 * u ^ 81) ^ 2) := by
          apply Real.sqrt_le_sqrt
          nlinarith
      _ = 2 * u ^ 81 := Real.sqrt_sq (by positivity)
  have t1 : sc.T ^ (1 / 100 : ℝ) * PrimePowerApproximation.lowDigitSum sc 2 ≤ a ^ 2 := by
    rw [hTHundredthEqUPow, h2, hASqEqInvUPow, show u ^ 900 = u ^ 81 * u ^ 819 by ring, mul_inv, ← mul_assoc,
      mul_inv_cancel₀ (by positivity), one_mul]
    exact hinv 819 218 (by norm_num)
  have t2 : 4 * PrimePowerApproximation.lowDigitSum sc 3 * √(D' ^ 2 + sc.T ^ (1 / 100 : ℝ) * PrimePowerApproximation.lowDigitSum sc 2) ≤ 8 * a ^ 2 := by
    have e1 : PrimePowerApproximation.lowDigitSum sc 3 * (2 * u ^ 81) = 2 * (u ^ 219)⁻¹ := by
      rw [h3, show u ^ 300 = u ^ 219 * u ^ 81 by ring, mul_inv]
      field_simp
    have e2 : (u ^ 219)⁻¹ ≤ a ^ 2 := by
      rw [hASqEqInvUPow]
      exact hinv 219 218 (by norm_num)
    have hPowLt2 : 0 ≤ PrimePowerApproximation.lowDigitSum sc 3 := by rw [h3]; positivity
    have := mul_le_mul_of_nonneg_left hsq hPowLt2
    nlinarith
  have hFourLowDigitSqLeFourASq : 4 * PrimePowerApproximation.lowDigitSum sc 3 ^ 2 ≤ 4 * a ^ 2 := by
    have e2 : PrimePowerApproximation.lowDigitSum sc 3 ≤ a := by rw [h3, ha]; exact hinv 300 109 (by norm_num)
    have hPowLt2 : 0 ≤ PrimePowerApproximation.lowDigitSum sc 3 := by rw [h3]; positivity
    nlinarith
  have hDLeFourA : d ≤ 4 * a := by
    have : d ^ 2 ≤ (4 * a) ^ 2 := by nlinarith
    exact (pow_le_pow_iff_left₀ hPowDvdPow (by positivity) two_ne_zero).mp this
  have hDALeTwoA : dA ≤ 2 * a := by
    have : PrimePowerApproximation.lowDigitSum sc 2 ≤ a := by rw [h2, ha]; exact hinv 900 109 (by norm_num)
    linarith
  have hSixALeLowDigitSum : 6 * a ≤ PrimePowerApproximation.lowDigitSum sc 4 := by
    rw [h4, ha, show u ^ 109 = u ^ 100 * u ^ 9 by ring, mul_inv]
    have hInvUNinthPos : 0 < (u ^ 9)⁻¹ := by positivity
    have hb : 6 * (u ^ 9)⁻¹ ≤ 1 := by
      rw [← div_eq_mul_inv, div_le_one (by positivity)]
      exact hSixLeUNinth
    have hc0 : 0 < (u ^ 100)⁻¹ := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hb hc0.le]
  linarith

theorem quadratic_bound_le_lowDigitSum_five {sc : InfiniteDepthScaling} (hT : PrimePowerApproximation.isAdmissible2 sc) {D N : ℝ} (hD0 : 0 ≤ D)
    (hN : N ≤ 10 * sc.T ^ (1 / 2000 : ℝ) + D)
    (hD : D ^ 2 ≤ (2 * PrimePowerApproximation.lowDigitSum sc 4 + PrimePowerApproximation.lowDigitSum sc 2) * N + PrimePowerApproximation.lowDigitSum sc 3) :
    D ≤ PrimePowerApproximation.lowDigitSum sc 5 := by
  have hTPos4 : (10 : ℝ) ^ 5000 ≤ sc.T := hT.1
  have hTPos : 0 < sc.T := lt_of_lt_of_le (by positivity) hTPos4
  have hOneLeT5 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hTPos4
  set u : ℝ := sc.T ^ (1 / 486000 : ℝ) with hu
  have hu1 : 1 ≤ u := Real.one_le_rpow hOneLeT5 (by norm_num)
  have hu0 : 0 < u := by linarith
  have hPowerBound15 : ∀ k : ℕ, sc.T ^ ((k : ℝ) / 486000) = u ^ k := fun k => by
    rw [hu, ← Real.rpow_natCast, ← Real.rpow_mul hTPos.le]
    congr 1
    ring
  have h2 : PrimePowerApproximation.lowDigitSum sc 2 = (u ^ 54000)⁻¹ := by
    rw [← hPowerBound15, ← Real.rpow_neg hTPos.le]
    unfold PrimePowerApproximation.lowDigitSum
    norm_num
  have h3 : PrimePowerApproximation.lowDigitSum sc 3 = (u ^ 18000)⁻¹ := by
    rw [← hPowerBound15, ← Real.rpow_neg hTPos.le]
    unfold PrimePowerApproximation.lowDigitSum
    norm_num
  have h4 : PrimePowerApproximation.lowDigitSum sc 4 = (u ^ 6000)⁻¹ := by
    rw [← hPowerBound15, ← Real.rpow_neg hTPos.le]
    unfold PrimePowerApproximation.lowDigitSum
    norm_num
  have h5 : PrimePowerApproximation.lowDigitSum sc 5 = (u ^ 2000)⁻¹ := by
    rw [← hPowerBound15, ← Real.rpow_neg hTPos.le]
    unfold PrimePowerApproximation.lowDigitSum
    norm_num
  have hTSmallPowEqUPow : sc.T ^ (1 / 2000 : ℝ) = u ^ 243 := by
    rw [← hPowerBound15]
    norm_num
  have hTEq10 : sc.T = u ^ 486000 := by
    rw [← hPowerBound15]
    norm_num
  have hSixtyTwoLeUPow : (62 : ℝ) ≤ u ^ 1757 := by
    by_contra hlt
    push_neg at hlt
    have e1 : (u ^ 1757) ^ 277 ≤ 62 ^ 277 := pow_le_pow_left₀ (by positivity) hlt.le 277
    have e2 : u ^ 486000 ≤ (u ^ 1757) ^ 277 := by
      rw [← pow_mul]
      exact pow_le_pow_right₀ hu1 (by norm_num)
    have hPowLt2 : (62 : ℝ) ^ 277 < 10 ^ 5000 :=
      calc (62 : ℝ) ^ 277 < 100 ^ 277 := pow_lt_pow_left₀ (by norm_num) (by norm_num) (by norm_num)
        _ = 10 ^ 554 := by rw [show (100 : ℝ) = 10 ^ 2 by norm_num, ← pow_mul]
        _ ≤ 10 ^ 5000 := pow_le_pow_right₀ (by norm_num) (by norm_num)
    have hTLtSelf : sc.T < sc.T :=
      calc sc.T = u ^ 486000 := hTEq10
        _ ≤ (u ^ 1757) ^ 277 := e2
        _ ≤ 62 ^ 277 := e1
        _ < 10 ^ 5000 := hPowLt2
        _ ≤ sc.T := hTPos4
    exact lt_irrefl _ hTLtSelf
  have hinv : ∀ m n : ℕ, n ≤ m → (u ^ m)⁻¹ ≤ (u ^ n)⁻¹ := fun m n hnm =>
    inv_anti₀ (pow_pos hu0 n) (pow_le_pow_right₀ hu1 hnm)
  set e : ℝ := (u ^ 2000)⁻¹ with he
  set f : ℝ := (u ^ 5757)⁻¹ with hf
  have he0 : 0 < e := by positivity
  have hFPos : 0 < f := by positivity
  have hef : e ^ 2 = u ^ 1757 * f := by
    rw [he, hf, inv_pow, ← pow_mul]
    field_simp
  have hSixtyTwoFLeESq : 62 * f ≤ e ^ 2 := by rw [hef]; nlinarith
  have hLowDigitSumLeInvPow : 2 * PrimePowerApproximation.lowDigitSum sc 4 + PrimePowerApproximation.lowDigitSum sc 2 ≤ 3 * (u ^ 6000)⁻¹ := by
    rw [h4, h2]
    linarith [hinv 54000 6000 (by norm_num)]
  have hSixInvPowLeE : 6 * (u ^ 6000)⁻¹ ≤ e := by
    rw [he, show u ^ 6000 = u ^ 2000 * u ^ 4000 by ring, mul_inv]
    have hSixLeUPow : (6 : ℝ) ≤ u ^ 4000 := le_trans (by norm_num) (le_trans hSixtyTwoLeUPow (pow_le_pow_right₀ hu1 (by norm_num)))
    have hb : 6 * (u ^ 4000)⁻¹ ≤ 1 := by
      rw [← div_eq_mul_inv, div_le_one (by positivity)]
      exact hSixLeUPow
    have hc0 : 0 < (u ^ 2000)⁻¹ := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hb hc0.le]
  have hInvPowMulEqF : (u ^ 6000)⁻¹ * u ^ 243 = f := by
    rw [hf, show u ^ 6000 = u ^ 5757 * u ^ 243 by ring, mul_inv]
    field_simp
  have h3f : PrimePowerApproximation.lowDigitSum sc 3 ≤ f := by rw [h3, hf]; exact hinv 18000 5757 (by norm_num)
  have ha0 : 0 ≤ 2 * PrimePowerApproximation.lowDigitSum sc 4 + PrimePowerApproximation.lowDigitSum sc 2 := by
    rw [h4, h2]; positivity
  have huPowNonneg : 0 ≤ u ^ 243 := by positivity
  by_contra hlt
  push_neg at hlt
  have hN' : (2 * PrimePowerApproximation.lowDigitSum sc 4 + PrimePowerApproximation.lowDigitSum sc 2) * N ≤ e / 2 * D + 30 * f := by
    have hLowDigitMulNBound : (2 * PrimePowerApproximation.lowDigitSum sc 4 + PrimePowerApproximation.lowDigitSum sc 2) * N ≤
        (2 * PrimePowerApproximation.lowDigitSum sc 4 + PrimePowerApproximation.lowDigitSum sc 2) * (10 * u ^ 243) + (2 * PrimePowerApproximation.lowDigitSum sc 4 + PrimePowerApproximation.lowDigitSum sc 2) * D := by
      rw [← hTSmallPowEqUPow, ← mul_add]
      exact mul_le_mul_of_nonneg_left hN ha0
    have hLowDigitMulPowLeThirtyF : (2 * PrimePowerApproximation.lowDigitSum sc 4 + PrimePowerApproximation.lowDigitSum sc 2) * (10 * u ^ 243) ≤ 30 * f := by
      rw [← hInvPowMulEqF]
      nlinarith [mul_le_mul_of_nonneg_right hLowDigitSumLeInvPow huPowNonneg]
    have hLowDigitMulDLeHalfED : (2 * PrimePowerApproximation.lowDigitSum sc 4 + PrimePowerApproximation.lowDigitSum sc 2) * D ≤ e / 2 * D := by
      apply mul_le_mul_of_nonneg_right _ hD0
      linarith
    linarith
  have key : D * (D - e / 2) ≤ 31 * f := by nlinarith
  have low : e * (e / 2) < D * (D - e / 2) := by
    have : e / 2 < D - e / 2 := by linarith
    calc e * (e / 2) < D * (e / 2) := by nlinarith
      _ ≤ D * (D - e / 2) := by nlinarith
  nlinarith

theorem stabilizerProj_smul3 {w : ZeroEstimates.Setup2} {Γ : Type} (X : SampleDomain → Γ) (K : ℝ≥0) (z : w.A.M.F) :
    stabilizerProj X (K • z) = K • stabilizerProj X z := by
  have hc := stabilizer_fixed_closed_subcone (X := w.A.M.F) X
  have hp := subcone_projection_estimates hc.1 hc.2 z
  refine EquivariantIndependence.proj_eq_of_gram_bounds hc.1 hc.2 (hc.1.smul K _ hp.1) (fun y hy => ?_) ?_
  · rw [inner_smul_left2, inner_smul_left2]
    exact mul_le_mul_of_nonneg_left (hp.2.2.1 y hy) K.2
  · rw [normOf_smul, inner_smul_smul, show stabilizerProj X z = CompleteCATZeroSpace.proj {y | Invariant2 X y} z from rfl, hp.2.1]
    apply le_of_eq
    ring

theorem gram_smul_le {w : ZeroEstimates.Setup2} (c : ℝ≥0) (A B L v : w.A.M.F) (e : ℝ)
    (h : pairing2 (A ⊞₂ B) v ≤ pairing2 L v + e * norm2 v) : pairing2 (c • A ⊞₂ c • B) v ≤ pairing2 (c • L) v + (c : ℝ) * e * norm2 v := by
  rw [← MetricCone.smul_box, MetricCone.inner_smul_left2, MetricCone.inner_smul_left2]
  have := mul_le_mul_of_nonneg_left h c.2
  calc (c : ℝ) * pairing2 (A ⊞₂ B) v ≤ (c : ℝ) * (pairing2 L v + e * norm2 v) := this
    _ = (c : ℝ) * pairing2 L v + (c : ℝ) * e * norm2 v := by ring

theorem sq_norm_smul_sub_le_gram {w : ZeroEstimates.Setup2} (c : ℝ≥0) (Q L : w.A.M.F) (d : ℝ)
    (h : norm2 L ^ 2 - d ≤ pairing2 Q L) : norm2 (c • L) ^ 2 - (c : ℝ) ^ 2 * d ≤ pairing2 (c • Q) (c • L) := by
  rw [MetricCone.normOf_smul, MetricCone.inner_smul_smul]
  have := mul_le_mul_of_nonneg_left h (sq_nonneg (c : ℝ))
  calc ((c : ℝ) * norm2 L) ^ 2 - (c : ℝ) ^ 2 * d = (c : ℝ) ^ 2 * (norm2 L ^ 2 - d) := by ring
    _ ≤ (c : ℝ) ^ 2 * pairing2 Q L := this
    _ = (c : ℝ) * (c : ℝ) * pairing2 Q L := by ring

end ZetaTheory.BlockIndex3.ModulusChangeEstimates
