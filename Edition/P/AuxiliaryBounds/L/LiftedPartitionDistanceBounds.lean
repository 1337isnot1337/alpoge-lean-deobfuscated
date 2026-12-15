/- Reading edition
Bounds distances between original partition elements and partitions formed from lifted
modular coordinates and auxiliary remainders under quantitative size and nondegeneracy
hypotheses.
-/

module
public import P.AuxiliaryBounds.S.ShiftedDigitResidueDecomposition
public import P.AuxiliaryBounds.E.EntropyBoundsForConePerturbations
public import P.AuxiliaryBounds.S.ShiftedDigitPartitionEncoding

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace ZeroEstimates
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates

theorem ShiftedResidueDecomposition.dist_partition_element_le {p n H N' H' : ℕ} [Fact p.Prime] (hH : 2 ≤ H) (hN : 2 ≤ N') (hHp : H ≤ p) {v : ℤ}
    (hWitness : |v| ≤ H') (hv' : |v + p - H| ≤ 2 * H') (hHPos3 : H' ≤ H) (hQ : p ^ (n + 1) ≤ H * N')
    {firstCoord secondCoord : SampleDomain → ZMod (p ^ n)} (hCoordPairNondeg : Uniform2 (pair2 firstCoord secondCoord)) {τ : ℝ} (hTauBound7 : 0 ≤ τ) (hτ₁ : τ ≤ 1)
    (L : ShiftedResidueDecomposition p n H N' v firstCoord secondCoord τ) {K : Type} [Field K] (W : EquivariantModel K) :
    dist (partitionValue W (shiftedDigitCombination H N' v)) (partitionValue W (pair2 L.E₁ L.R)) ≤ 2 * hKBound6 τ (2 * Real.log (H * N') + 2) ∧
      dist (partitionValue W (shiftedDigitCombination H N' (v + p)))
        (partitionValue W (pair2 (fun o => L.E₁ o + (p : ZMod (p ^ (n + 1))) * L.E₂ o) L.R')) ≤
          2 * hKBound6 τ (2 * Real.log (H * N') + 2) ∧
      dist (partitionValue W (restrictTo (sourceDigitIndices H N'))) (partitionValue W fun o => (L.E₁ o, secondCoord o, L.R o, L.R' o)) ≤
        2 * hKBound6 τ (2 * Real.log (H * N') + 2) := by
  have hHPrimeLeH : (H' : ℤ) ≤ H := by exact_mod_cast hHPos3
  have hHNonneg : (0 : ℤ) ≤ H := by positivity
  have hHPrimeNonneg : (0 : ℤ) ≤ H' := by positivity
  have hc : p ^ (n + 1) * remainderCount p n H N' ≤ H * N' := Nat.mul_div_le (H * N') (p ^ (n + 1))
  have hv1 : |v| ≤ 3 * (H : ℤ) := by linarith
  have hAbsVAddPLeThreeH : |v + (p : ℤ)| ≤ 3 * (H : ℤ) := by
    obtain ⟨a, b⟩ := abs_le.mp hv'
    rw [abs_le]
    constructor <;> linarith
  refine ⟨?_, ?_, ?_⟩
  · exact dist_partition_le_of_encoding_error W hH hN (loc_shiftedDigitCombination H N' v) (shiftedDigitCombination_mem_Icc hH hN hv1) (E := L.E₁) (R := L.R)
      (FiniteProbability.loc_comp_binary L.exists_uniform_multiplier_of_lifts.1 (FiniteProbability.loc_const ()) fun t _ => (t.1, t.2.2.1)) hc hTauBound7 L.dec
  · exact dist_partition_le_of_encoding_error W hH hN (loc_shiftedDigitCombination H N' (v + p)) (shiftedDigitCombination_mem_Icc hH hN hAbsVAddPLeThreeH)
      (E := fun o => L.E₁ o + (p : ZMod (p ^ (n + 1))) * L.E₂ o) (R := L.R')
      (FiniteProbability.loc_comp_binary L.exists_uniform_multiplier_of_lifts.1 (FiniteProbability.loc_const ()) fun t _ => (t.1 + (p : ZMod (p ^ (n + 1))) * t.2.1, t.2.2.2)) hc hTauBound7
      L.liftMap3
  · obtain ⟨f, g, hf, hg⟩ := L.top
    have hT : Loc (restrictTo (sourceDigitIndices H N')) := ⟨sourceDigitIndices H N', by
      intro x y h
      exact funext fun m => h m m.2⟩
    have hX : Loc fun o => (L.E₁ o, secondCoord o, L.R o, L.R' o) :=
      FiniteProbability.loc_comp_binary L.exists_uniform_multiplier_of_lifts.1 hCoordPairNondeg.1 fun t e => (t.1, e.2, t.2.2.1, t.2.2.2)
    have hM : 1 ≤ H * N' := by nlinarith
    have hLogKLe : ∀ k : ℕ, k ≤ 3 * (H * N') * (H * N') → Real.log k ≤ 2 * Real.log (H * N') + 2 := by
      intro k hk
      have := log_le_two_log_add_two hM hk
      push_cast at this
      exact this
    refine dist_partition_le_of_mutual_approx W hT hX f g Finset.univ Finset.univ (fun _ => Finset.mem_univ _)
      (fun _ => Finset.mem_univ _) hTauBound7 hf hg (hLogKLe _ ?_) (hLogKLe _ ?_)
    · rw [Finset.card_univ, card_source_digit_assignments hH hN]
      calc H * (N' * N') = (H * N') * N' := by ring
        _ ≤ (H * N') * (H * N') := Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left N' (by omega))
        _ ≤ 3 * (H * N') * (H * N') := (by rw [mul_assoc 3]; exact Nat.le_mul_of_pos_left _ (by norm_num))
    · rw [Finset.card_univ, Fintype.card_prod, Fintype.card_prod, Fintype.card_prod, ZMod.card, ZMod.card,
        Fintype.card_fin]
      have hpn : p ^ n ≤ p ^ (n + 1) := Nat.pow_le_pow_right (Nat.pos_of_ne_zero (NeZero.ne p)) (Nat.le_succ n)
      have h1 : p ^ n * remainderCount p n H N' ≤ H * N' := (Nat.mul_le_mul_right _ hpn).trans hc
      have h2 := Nat.mul_le_mul hc h1
      calc p ^ (n + 1) * (p ^ n * (remainderCount p n H N' * remainderCount p n H N'))
          = (p ^ (n + 1) * remainderCount p n H N') * (p ^ n * remainderCount p n H N') := by ring
        _ ≤ (H * N') * (H * N') := h2
        _ ≤ 3 * (H * N') * (H * N') := (by rw [mul_assoc 3]; exact Nat.le_mul_of_pos_left _ (by norm_num))

end ZeroEstimates
