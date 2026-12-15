/- Reading edition
Proves that a local Boolean random variable whose true probability is at most p ≤ 1/2 has
entropy at most p·log(1/p) + 2p.
-/

module
public import P.Zeta.S.ShearCarryIndicators
public import P.PrimeCoordinates.L.LocalConfigurationsAndEventProbabilities
public import P.PrimeCoordinates.L.LocalEntropyAndDisagreementBounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.IsAdmissibleZeta.ShearedCellApprox.ShearCarry

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.WeightedStepFiberCompatibility ZetaTheory.IsAdmissibleZeta

theorem entropy_bool_le_of_prob_le {X : SampleDomain → Bool} (hX : Loc X) {p : ℝ} (hp : prob (fun o => X o = true) ≤ p) (hp2 : p ≤ 1 / 2) :
    H X ≤ p * Real.log (1 / p) + 2 * p := by
  have hTrueEventNonneg : 0 ≤ prob (fun o => X o = true) := Locality.prob_nonneg _
  have hp0 : 0 ≤ p := hTrueEventNonneg.trans hp
  have hf := entropy_le_fano_const hX false
  have hcg : (prob fun ω => X ω ≠ false) = prob (fun o => X o = true) := Locality.prob_congr fun ω => by simp
  rw [hcg] at hf
  simp only [Fintype.card_bool, Nat.cast_ofNat] at hf
  have hmono : Real.binEntropy (prob fun o => X o = true) ≤ Real.binEntropy p :=
    Real.binEntropy_strictMonoOn.monotoneOn ⟨hTrueEventNonneg, by linarith⟩ ⟨hp0, by linarith⟩ hp
  have hLogTwoUpper := Real.log_two_lt_d9
  have hLogTwoPos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hOneSubPPos : 0 < 1 - p := by linarith
  have hBinEntropyUpper : Real.binEntropy p ≤ p * Real.log (1 / p) + p := by
    rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
    have h1 := Real.negMulLog_le_one_sub_self hOneSubPPos.le
    have h2 : Real.negMulLog p = p * Real.log (1 / p) := by
      simp only [Real.negMulLog_def, one_div, Real.log_inv]; ring
    linarith
  have hTrueEventMulLogTwoLeP : (prob fun o => X o = true) * Real.log 2 ≤ p := by
    nlinarith [mul_le_mul_of_nonneg_right hp hLogTwoPos.le, mul_le_mul_of_nonneg_left hLogTwoUpper.le hp0]
  linarith

end ZetaTheory.IsAdmissibleZeta.ShearedCellApprox.ShearCarry
