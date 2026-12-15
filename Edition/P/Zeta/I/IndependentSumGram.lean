/- Reading edition
Proves the Gram pairing of box sums over mutually independent fixed-set components splits
as the sum of componentwise pairings, and that √N ≤ N for natural numbers.
-/

module

public import P.Zeta.P.PrimePowerApproximationConditions
public import P.ZeroEstimates.S.SupportedDegreeZeroSplitting
import P.PrimeCoordinates.F.FiniteProbabilityRenamingCouplings

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.PrimePowerApproximation

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone

variable {w : ZeroEstimates.Setup2}

namespace IndependentSums

theorem fixed_by_stabilizer_of_determined_by {Γ Δ : Type} {Y : SampleDomain → Γ} {Z : SampleDomain → Δ} (h : determinedBy Y Z) {y : w.A.M.F} (hy : Invariant2 Y y) :
    Invariant2 Z y := by
  intro r hr
  apply hy r
  funext ω
  exact h _ _ (congrFun hr ω)

theorem fixedByStabilizer_zero {Γ : Type} (Z : SampleDomain → Γ) : Invariant2 Z (0 : w.A.M.F) := fun r _ => action_zero r

theorem norm_box_le_add (u v : w.A.M.F) : norm2 (u ⊞₂ v) ≤ norm2 u + norm2 v := by
  have h := dist_box_eq_of_compatible u v 0 0
  rw [box_zero] at h
  exact h

theorem small (T e : ℝ) (hT : (10 : ℝ) ^ 5000 ≤ T) (he : e ≤ T ^ (-20 : ℝ)) :
    100 * e * T ≤ 1 ∧ 100 * e * T + 3 * √T / T ≤ T ^ (-((1 / 3 : ℝ) ^ 1)) := by
  have hOneLeT5 : (1 : ℝ) ≤ T := le_trans (one_le_pow₀ (by norm_num)) hT
  have hTPos4 : (0 : ℝ) < T := lt_of_lt_of_le one_pos hOneLeT5
  set u := T ^ (1 / 6 : ℝ) with hu
  have hu0 : 0 < u := Real.rpow_pos_of_pos hTPos4 _
  have hUSixthEqT : u ^ 6 = T := by
    rw [hu, ← Real.rpow_natCast, ← Real.rpow_mul hTPos4.le]
    norm_num
  have hThousandLeU : 1000 ≤ u := by
    by_contra hlt
    push_neg at hlt
    have h1 : u ^ 6 < 1000 ^ 6 := pow_lt_pow_left₀ hlt hu0.le (by norm_num)
    have hThousandSixthLe : (1000 : ℝ) ^ 6 ≤ 10 ^ 5000 :=
      calc (1000 : ℝ) ^ 6 = 10 ^ 18 := by norm_num
        _ ≤ 10 ^ 5000 := pow_le_pow_right₀ (by norm_num) (by norm_num)
    have hTenPowLeUSixth : (10 : ℝ) ^ 5000 ≤ u ^ 6 := hUSixthEqT ▸ hT
    exact absurd (h1.trans_le (hThousandSixthLe.trans hTenPowLeUSixth)) (lt_irrefl _)
  have hsq : √T = u ^ 3 := by
    rw [← hUSixthEqT, show u ^ 6 = (u ^ 3) ^ 2 by ring]
    exact Real.sqrt_sq (by positivity)
  have hNegThirdEqInvUSq : T ^ (-((1 / 3 : ℝ) ^ 1)) = (u ^ 2)⁻¹ := by
    rw [show ((1 / 3 : ℝ)) ^ 1 = 1 / 3 by norm_num, Real.rpow_neg hTPos4.le]
    congr 1
    rw [hu, ← Real.rpow_natCast, ← Real.rpow_mul hTPos4.le]
    norm_num
  have hNegTwentyEqInvUPow : T ^ (-20 : ℝ) = (u ^ 120)⁻¹ := by
    rw [Real.rpow_neg hTPos4.le]
    congr 1
    rw [hu, ← Real.rpow_natCast, ← Real.rpow_mul hTPos4.le]
    norm_num
  rw [hNegTwentyEqInvUPow] at he
  rw [hNegThirdEqInvUSq, hsq, ← hUSixthEqT]
  have hu1 : (1 : ℝ) ≤ u := le_trans (by norm_num) hThousandLeU
  have hUTenthLeUPow : u ^ 10 ≤ u ^ 120 := pow_le_pow_right₀ hu1 (by norm_num)
  have hUProductLeUPow : u ^ 6 * (1000 * u ^ 3) ≤ u ^ 120 := by
    have : u ^ 6 * (1000 * u ^ 3) ≤ u ^ 6 * (u * u ^ 3) := by gcongr
    nlinarith [show u ^ 6 * (u * u ^ 3) = u ^ 10 by ring]
  have hA : e * u ^ 6 ≤ (1000 * u ^ 3)⁻¹ := by
    calc e * u ^ 6 ≤ (u ^ 120)⁻¹ * u ^ 6 := by gcongr
      _ ≤ (1000 * u ^ 3)⁻¹ := by
        rw [inv_mul_eq_div, div_le_iff₀ (by positivity), ← div_eq_inv_mul, le_div_iff₀ (by positivity)]
        linarith
  have hB : 3 * u ^ 3 / u ^ 6 = 3 * (u ^ 3)⁻¹ := by
    field_simp
  have hC : (u ^ 3)⁻¹ ≤ (u ^ 2)⁻¹ / 1000 := by
    rw [div_eq_mul_inv, ← mul_inv, inv_le_inv₀ (by positivity) (by positivity)]
    nlinarith [pow_pos hu0 2]
  have hD : (1000 * u ^ 3)⁻¹ = (u ^ 3)⁻¹ / 1000 := by
    field_simp
  rw [hD] at hA
  have h2 : 0 ≤ (u ^ 2)⁻¹ := by positivity
  constructor
  · have : (u ^ 3)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hu1)
    nlinarith
  · rw [hB]
    nlinarith

theorem rpow_one_div_thousand_le_half {T : ℝ} (hHundredLeT : (100 : ℝ) ≤ T) : T ^ (1 / 1000 : ℝ) ≤ T / 2 := by
  have hOneLeT5 : (1 : ℝ) ≤ T := le_trans (by norm_num) hHundredLeT
  have hTPos4 : (0 : ℝ) < T := lt_of_lt_of_le one_pos hOneLeT5
  have h1 : T ^ (1 / 1000 : ℝ) ≤ T ^ (1 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hOneLeT5 (by norm_num)
  rw [← Real.sqrt_eq_rpow] at h1
  have hs := Real.sq_sqrt hTPos4.le
  have hs0 := Real.sqrt_nonneg T
  have h2 : 2 ≤ √T := by
    by_contra hCarryCardEq
    push_neg at hCarryCardEq
    have h4 := mul_lt_mul'' hCarryCardEq hCarryCardEq hs0 hs0
    have h5 : √T ^ 2 < 4 := by rw [sq]; linarith
    rw [hs] at h5
    linarith
  nlinarith [mul_nonneg hs0 (sub_nonneg.2 h2)]

theorem gram_boxSum_of_indep {κ : Type} [Fintype κ] {Γ : κ → Type} {inputFamily : ∀ k, SampleDomain → Γ k} (hX : mutuallyIndep inputFamily)
    {x x' : κ → w.A.M.F} (hx : ∀ k, x k ∈ stabilizerSlice w.A (inputFamily k)) (hx' : ∀ k, x' k ∈ stabilizerSlice w.A (inputFamily k)) :
    pairing2 (coneSum Finset.univ x) (coneSum Finset.univ x') = ∑ k, pairing2 (x k) (x' k) := by
  obtain ⟨-, -, hip, -⟩ := indep_sum_with_extra_factor (W := w.A.toEquivariantModel) (Z' := fun _ : SampleDomain => ()) hX
    (FiniteProbability.indep_const_unit (Loc.stack hX.1)) (fun k => tangent_realization_stabilizer_slice w.A (inputFamily k))
    (fun k y hy => ⟨polar_of_firstMoment_eq_zero hy.2, hy.1⟩) hx hx' (y := 0) (y' := 0) (fixedByStabilizer_zero (w := w) _) (fixedByStabilizer_zero (w := w) _)
  simpa using hip

theorem sqrt_nat_le_self (N : ℕ) : √(N : ℝ) ≤ N := by
  rcases Nat.eq_zero_or_pos N with h | h
  · simp [h]
  · have h1 : (1 : ℝ) ≤ N := by exact_mod_cast h
    have hs := Real.sq_sqrt (le_trans zero_le_one h1)
    have hs0 := Real.sqrt_nonneg (N : ℝ)
    nlinarith

end IndependentSums

end ZetaTheory.PrimePowerApproximation
