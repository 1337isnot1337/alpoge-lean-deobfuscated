/- Reading edition
Identifies the ladder built from a constant truncated weight profile with a single
nonnegative scalar multiple of the projection of the reduced family.
-/

module

public import P.Zeta.M.ModulusAdmissibilityAndProfiles
public import P.ZeroEstimates.A.ApproximationExistenceAndDepthStep
public import P.ZeroEstimates.F.FlatSubconeBoxSumCalculus

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZetaTheory.ZeroDensityData2.SingleSpike
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone CompleteCATZeroSpace ZeroEstimates ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem ladder_const_eq_smul_proj (E : ZeroDensityData2 L) {r q : ℕ} (hr : 1 ≤ r) (t : ℝ) (X : SampleDomain → ResidueVector E.w.D q) :
    E.piSuffixProd (fun j => if j < r then max t 0 else 0) r X = t.toNNReal • partitionValue E.w.W (E.upper_companion r X) := by
  obtain ⟨k, rfl⟩ : ∃ k, r = k + 1 := ⟨r - 1, by omega⟩
  have hk : k ∈ Finset.range (k + 1) := Finset.mem_range.2 (Nat.lt_succ_self k)
  have h0 : ∀ i ∈ Finset.range (k + 1), i ≠ k →
      ((fun j : ℕ => if j < k + 1 then max t 0 else 0) i -
          (fun j : ℕ => if j < k + 1 then max t 0 else 0) (i + 1)).toNNReal •
        partitionValue E.w.W (E.upper_companion (i + 1) X) = 0 := by
    intro i hi hik
    have h1 : i < k + 1 := Finset.mem_range.1 hi
    have h2 : i + 1 < k + 1 := by omega
    simp only [if_pos h1, if_pos h2, sub_self, Real.toNNReal_zero]
    exact MetricCone.zero_smul' _
  unfold ZetaTheory.ZeroDensityData2.piSuffixProd
  rw [ZeroEstimates.finset_box_sum_eq_single2 _ _ hk h0]
  simp only [if_pos (Nat.lt_succ_self k), if_neg (lt_irrefl (k + 1)), sub_zero]
  congr 1
  apply NNReal.eq
  rw [Real.coe_toNNReal', Real.coe_toNNReal', max_eq_left (le_max_right t 0)]

end ZetaTheory.ZeroDensityData2.SingleSpike

end
