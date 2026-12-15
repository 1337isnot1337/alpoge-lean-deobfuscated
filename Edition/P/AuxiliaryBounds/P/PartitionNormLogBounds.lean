/- Reading edition
Bounds the norms of kernel partitions and of moved partition elements by √(2|D| log(YN′) +
2). Uses logarithmic estimates for the coset fiber sizes.
-/

module
public import P.AuxiliaryBounds.B.BalancedLatticeSampling
public import P.AuxiliaryBounds.B.BranchCertificateShearCompatibility
public import P.AuxiliaryBounds.G.GeneralPositionOrbitData
public import P.AuxiliaryBounds.P.PrimeReductionAndWeightedBounds
public import P.AuxiliaryBounds.I.InjectiveBranchSampleConstruction

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace ZeroEstimates.Field.Quantitative2.PartitionNormBounds
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZeroEstimates.Field ZeroEstimates.Field.Quantitative2

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : Setup2 L} {ω : PrimeWeights2} {Y : ℕ} {ζ : ℝ}
  (T : w.BranchCertificate ω Y ζ)

theorem log_mul_aux_size_le (w : Setup2 L) {Y N' : ℕ} (hY : 2 ≤ Y) (hN : 2 ≤ N') :
    2 * Real.log ((Y : ℝ) * w.cosetFiberSize Y N') ≤
      2 * (Fintype.card w.D : ℝ) * Real.log ((Y * N' : ℕ) : ℝ) + 2 := by
  have hle : Y * w.cosetFiberSize Y N' ≤ (Y * N') ^ Fintype.card w.D := by
    unfold Setup2.cosetFiberSize
    exact Nat.mul_div_le _ _
  have hq : (1 : ℝ) ≤ ((Y * N' : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos (by omega) (by omega)
  have key : Real.log ((Y : ℝ) * w.cosetFiberSize Y N') ≤
      (Fintype.card w.D : ℝ) * Real.log ((Y * N' : ℕ) : ℝ) := by
    rw [← Real.log_pow]
    rcases Nat.eq_zero_or_pos (Y * w.cosetFiberSize Y N') with h0 | hpos
    · have hYMulZero : (Y : ℝ) * w.cosetFiberSize Y N' = 0 := by exact_mod_cast h0
      rw [hYMulZero, Real.log_zero]
      exact Real.log_nonneg (one_le_pow₀ hq)
    · apply Real.log_le_log (by exact_mod_cast hpos)
      exact_mod_cast hle
  linarith

theorem two_le_level_modulus (w : Setup2 L) {Y N' : ℕ} (hY : 2 ≤ Y) (hN : 2 ≤ N') : 2 ≤ w.cosetFiberSize Y N' := by
  unfold Setup2.cosetFiberSize
  obtain ⟨e, he⟩ : ∃ e, Fintype.card w.D = e + 1 := ⟨_, (Nat.succ_pred_eq_of_pos w.card_slotIndex).symm⟩
  rw [he, pow_succ, show (Y * N') ^ e * (Y * N') = Y * (N' * (Y * N') ^ e) by ring,
    Nat.mul_div_cancel_left _ (by omega)]
  have h1 : 1 ≤ (Y * N') ^ e := Nat.one_le_pow _ _ (Nat.mul_pos (by omega) (by omega))
  nlinarith

theorem norm_kernel_partition_le (β : L ≃ₐ[ℚ] L) {N' : ℕ} [NeZero Y] [NeZero N'] (hY : 2 ≤ Y) (hN : 2 ≤ N')
    (l : Bool × 𝓞 L) :
    norm2 (w.W.F (PartitionPath.F (Setoid.ker (T.affineBranchValue β N' l)))) ≤
      Real.sqrt (2 * (Fintype.card w.D : ℝ) * Real.log ((Y * N' : ℕ) : ℝ) + 2) := by
  have hKerEq : Setoid.ker (T.affineBranchValue β N' l) = Setoid.ker (T.integerBranchValue β N' l) := by
    refine Setoid.ext fun a b => ?_
    rw [Setoid.ker_def, Setoid.ker_def]
    exact ((integerRingEncoding L).injective.eq_iff).symm
  rw [hKerEq]
  show norm2 (partitionValue w.W (T.integerBranchValue β N' l)) ≤ _
  exact (T.branch_partition_norm_le w.W β hY hN l).trans (Real.sqrt_le_sqrt (log_mul_aux_size_le w hY hN))

theorem norm_moved_partition_le (w : Setup2 L) {Y N' : ℕ} (hY : 2 ≤ Y) (hN : 2 ≤ N') {θ : ℝ≥0} (hθ : 0 < θ)
    (hθ₁ : θ ≤ 1) (g : RenamingGroup) :
    norm2 (w.W.F (((PartitionPath.negStep ⊤ (w.branchIndexSet Y N')).scale_transfer_props θ).move g.1)) ≤
      Real.sqrt (2 * (Fintype.card w.D : ℝ) * Real.log ((Y * N' : ℕ) : ℝ) + 2) := by
  have hR := partition_norms_le_sqrt_two_log w.W hY (two_le_level_modulus w hY hN)
  have hp : (((PartitionPath.negStep ⊤ (w.branchIndexSet Y N')).scale_transfer_props θ).move g.1).IsAdapted2 :=
    ZeroEstimates.BranchSampleConstruction.moved_scaled_neg_step_adapted Y (w.cosetFiberSize Y N') hθ g
  have hs : ((PartitionPath.negStep ⊤ (w.branchIndexSet Y N')).scale_transfer_props θ).IsAdapted2 :=
    chainClosure_reachable.scale (negStep_top_adapted _) (by exact_mod_cast hθ)
  rw [(EquivariantModel.degree_norm_embed _ hp).2, hs.norm_move g.2, (negStep_top_adapted _).norm_scale (by exact_mod_cast hθ),
    ← (EquivariantModel.degree_norm_embed w.W (negStep_top_adapted _)).2]
  have h0 : 0 ≤ norm2 (w.W.F (PartitionPath.negStep ⊤ (w.branchIndexSet Y N'))) := dist_nonneg
  calc (θ : ℝ) * norm2 (w.W.F (PartitionPath.negStep ⊤ (w.branchIndexSet Y N')))
      ≤ 1 * norm2 (w.W.F (PartitionPath.negStep ⊤ (w.branchIndexSet Y N'))) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hθ₁) h0
    _ = norm2 (indexElement w.W (w.branchIndexSet Y N')) := one_mul _
    _ ≤ Real.sqrt (2 * Real.log ((Y : ℝ) * w.cosetFiberSize Y N')) := hR.2.2
    _ ≤ _ := Real.sqrt_le_sqrt (log_mul_aux_size_le w hY hN)

end ZeroEstimates.Field.Quantitative2.PartitionNormBounds
