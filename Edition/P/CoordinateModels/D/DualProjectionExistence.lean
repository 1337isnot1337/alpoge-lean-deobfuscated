/- Reading edition
Shows that from a Witt character sequence one obtains duality data whose exponential
polynomials are the integer character polynomials over infinite fields of characteristic
p.
-/

module
public import P.CoordinateModels.W.WittExponentialCharacterFactorization
public import P.CoordinateModels.W.WeightedCountsAndTruncatedDualRanks
import P.CoordinateModels.D.DualProjectionFromCharacterSequence

@[expose] public section

noncomputable section
namespace AuxiliaryTheory.CoordinateModels.WittPolynomials
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}

open TruncatedDuality in
theorem exists_dual_projection {c : ℕ → ℕ} (hc : IsWittCharacterSequence p c) (K : Type) [Field K] [CharP K p] [Infinite K] :
    ∃ π, WittDualityData p dep K π (integerCharacterPolynomial p dep c K) := by
  choose π hS hLim3 using fun (N : ℝ) (hN : N ≤ p) => exists_truncation_map_annihilator (dep := dep) (K := K) hc hN
  have hb : ∀ N hN τ (P : ℝ → Prop),
      (restrictSupport K {a : WittMultiIndex dep | P (dualIndexWeight p τ a)}).map (π N hN) =
        truncatedAnnihilator p dep K N (restrictSupport K {a : WittMultiIndex dep | ¬ P (indexWeight p τ a)}) := fun N hN τ P => by
    simpa only [reversedWeight_eq_slotVectorWeight, indexWeight_eq_slotVectorWeight] using hS N hN fun w => P (slotVectorWeight p dep τ w)
  have hMapEq : ∀ N hN τ γ, (dualWeightGE p dep K τ γ).map (π N hN) = truncatedAnnihilator p dep K N (weightBelow p dep K τ γ) :=
    fun N hN τ γ => by simpa only [dualWeightGE, weightBelow, not_le] using hb N hN τ (γ ≤ ·)
  have htop : ∀ N hN, (dualWeightLT p dep K 1 N).map (π N hN) = ⊤ := fun N hN => by
    rw [← annihilator_weightAtLeast_eq_top]; simpa only [dualWeightLT, weightAtLeast, not_lt] using hb N hN 1 (· < N)
  refine ⟨fun N => if hN : N ≤ p then π N hN else 0, fun N hN => ?_, fun N hN => ?_,
    constantCoeff_productPoly hc.zero, fun N hN z T θ => ?_, fun N hN τ _ γ => ?_⟩ <;>
    simp only [dif_pos hN]
  · exact LinearMap.range_eq_top.1 (top_unique ((htop N hN).symm.trans_le LinearMap.map_le_range))
  · exact ker_eq_of_map_top_map_bot _ (htop N hN) ((hMapEq N hN 1 N).trans annihilator_weightBelow_eq_bot)
  · exact hLim3 N hN z _ _ (by simpa only [dualWeightLE, weightAbove, not_le] using hb N hN _ (· ≤ θ))
  · exact hMapEq N hN τ γ

end AuxiliaryTheory.CoordinateModels.WittPolynomials
