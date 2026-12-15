/- Reading edition
Bounds the entropy of a local coloring with at most three colors by the number of planes
times 10 log J / J, assuming each plane is nonzero with probability at most 2/J.
-/

module

public import P.Zeta.P.PairedResidueBoxTransformations
public import P.ZeroEstimates.S.ShearedConeAndInterpolationStability

@[expose] public section

noncomputable section

namespace ZetaTheory.WeightedStepFiberCompatibility.SparseColoringEntropy

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates

theorem entropy_le_of_coordinate_bounds {Pl : Type} [Fintype Pl] {c : ℕ} (hc : c ≤ 2) (Y : SampleDomain → Pl → Fin (c + 1)) (hY : Loc Y)
    {J : ℝ} (hIndexJ : 4 ≤ J) (hs : ∀ π, prob (fun o => Y o π ≠ 0) ≤ 2 / J) :
    H Y ≤ Fintype.card Pl * (10 * Real.log J / J) := by
  classical
  have hloc : ∀ π, Loc fun ω => Y ω π := fun π => Loc.comp hY (fun f => f π)
  have hJPos : 0 < J := by linarith
  have hExpOneLeJ : Real.exp 1 ≤ J := by linarith [Real.exp_one_lt_d9]
  have hOneLeLogJ : 1 ≤ Real.log J := (Real.le_log_iff_exp_le hJPos).2 hExpOneLeJ
  have hCoordEntropyLe : ∀ π, H (fun ω => Y ω π) ≤ 10 * Real.log J / J := by
    intro π
    have hF := entropy_le_fano_const (hloc π) (0 : Fin (c + 1))
    have hp0 : 0 ≤ prob (fun ω => Y ω π ≠ 0) := AuxiliaryTheory.PrimeCoordinates.Locality.prob_nonneg _
    have hp : prob (fun ω => Y ω π ≠ 0) ≤ 2 / J := hs π
    have ht : 2 / J ≤ 2⁻¹ := by rw [← one_div, div_le_div_iff₀ hJPos (by norm_num)]; linarith
    have hTwoDivJPos : 0 < 2 / J := by positivity
    have hmono : Real.binEntropy (prob fun ω => Y ω π ≠ 0) ≤ Real.binEntropy (2 / J) :=
      Real.binEntropy_strictMonoOn.monotoneOn ⟨hp0, by linarith⟩ ⟨hTwoDivJPos.le, ht⟩ hp
    have hcard0 : 0 ≤ Real.log (Fintype.card (Fin (c + 1)) : ℝ) := by
      rw [Fintype.card_fin]; exact Real.log_nonneg (by exact_mod_cast Nat.succ_pos c)
    have hcard : Real.log (Fintype.card (Fin (c + 1)) : ℝ) ≤ Real.log J := by
      rw [Fintype.card_fin]
      have hc' : (c : ℝ) ≤ 2 := by exact_mod_cast hc
      exact Real.log_le_log (by positivity) (by push_cast; linarith)
    have hProbLogCardLe : prob (fun ω => Y ω π ≠ 0) * Real.log (Fintype.card (Fin (c + 1)) : ℝ) ≤
        2 / J * Real.log J :=
      mul_le_mul hp hcard hcard0 hTwoDivJPos.le
    have h1t : 0 < 1 - 2 / J := by linarith
    have hLogComplementLower : 1 - (1 - 2 / J)⁻¹ ≤ Real.log (1 - 2 / J) := Real.one_sub_inv_le_log_of_pos h1t
    have hComplementLogLower : -(2 / J) ≤ (1 - 2 / J) * Real.log (1 - 2 / J) := by
      have := mul_le_mul_of_nonneg_left hLogComplementLower h1t.le
      rw [mul_sub, mul_one, mul_inv_cancel₀ h1t.ne'] at this
      linarith
    have hlt : Real.log (2 / J) = Real.log 2 - Real.log J := Real.log_div (by norm_num) hJPos.ne'
    have hLogTwoNonneg : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    have hBinEntropyLe : Real.binEntropy (2 / J) ≤ 2 / J * Real.log J + 2 / J := by
      rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog_def]
      simp only [hlt]
      nlinarith [mul_nonneg hTwoDivJPos.le hLogTwoNonneg]
    have hfin : 2 / J * Real.log J + 2 / J + 2 / J * Real.log J ≤ 10 * Real.log J / J := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hJPos]
      field_simp
      nlinarith
    linarith
  calc H Y ≤ ∑ π, H (fun ω => Y ω π) := ZeroEstimates.entropy_le_of_coordinate_bounds Y hloc
    _ ≤ ∑ place6 : Pl, 10 * Real.log J / J := Finset.sum_le_sum fun π _ => hCoordEntropyLe π
    _ = Fintype.card Pl * (10 * Real.log J / J) := by simp [Finset.sum_const, nsmul_eq_mul]

end ZetaTheory.WeightedStepFiberCompatibility.SparseColoringEntropy
