/- Reading edition
For Loc Z, proves partitionValue equivariance, Gaussian law of variance H Z, norm2^2 =
H Z, Gram under refinement, distance bounds, and orthogonal box additivity for Indep
pairs. Shows RenamingGroup preserves law, firstMoment, CancelsOnSteps and IsOpposite.
-/

module

public import P.Auxiliary.D.DisjointGenerationAndSubgaussianMoments
import P.Auxiliary.F.FiltrationApproximationAndMerging
import P.Auxiliary.P.PartitionPathRenamingInvariance

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates
open MetricCone CompleteCATZeroSpace
variable {K : Type} [Field K] {W : EquivariantModel K} {Γ Δ : Type}

theorem Loc.exists_on {Z : SampleDomain → Γ} (h : Loc Z) : ∃ I, ConfigPartition.DependsOnlyOn (Setoid.ker Z) I :=
  h.imp fun _ => dependsOn_iff_kerOn.1
theorem ker_le_of_refines {Z : SampleDomain → Γ} {Z' : SampleDomain → Δ} (h : determinedBy Z' Z) : Setoid.ker Z ≤ Setoid.ker Z' :=
  fun _ _ e => h _ _ e
theorem ker_pair (Z : SampleDomain → Γ) (Z' : SampleDomain → Δ) : Setoid.ker (pair2 Z Z') = Setoid.ker Z ⊓ Setoid.ker Z' :=
  Setoid.ext fun _ _ => Prod.ext_iff
theorem partitionEntropy_eq_entropy {Z : SampleDomain → Γ} {I : Finset CoordSlot} (h : ConfigPartition.DependsOnlyOn (Setoid.ker Z) I) : partitionEntropy I (Setoid.ker Z) = H Z :=
  (entropy_eq_partitionEntropy (dependsOn_iff_kerOn.2 h)).symm
theorem smul_F_of_adapted (g : RenamingGroup) {x : PartitionPath CoordSlot} (h : x.IsFinitelyAdapted) : g • W.F x = W.F (x.move g.1) := W.actOn_embed g h

theorem partitionPath_isAdapted {Z : SampleDomain → Γ} (h : Loc Z) : (PartitionPath.F (Setoid.ker Z)).IsFinitelyAdapted := h.exists_on.imp fun _ => PartitionPath.supported_F
theorem smul_partitionElement (g : RenamingGroup) {Z : SampleDomain → Γ} (h : Loc Z) : g • partitionValue W Z = partitionValue W (rename2 g Z) := by
  rw [partitionValue, partitionValue, smul_F_of_adapted g (partitionPath_isAdapted h), PartitionPath.move_F, ker_rename]
theorem partitionElement_eq_of_refines {Z : SampleDomain → Γ} {Z' : SampleDomain → Δ} (h : determinedBy Z Z') (h' : determinedBy Z' Z) : partitionValue W Z = partitionValue W Z' := by
  rw [partitionValue, partitionValue, le_antisymm (ker_le_of_refines h') (ker_le_of_refines h)]
theorem partitionElement_fixedByStabilizer {Z : SampleDomain → Γ} (h : Loc Z) : Invariant2 Z (partitionValue W Z) := fun g hg => by rw [smul_partitionElement g h, hg]
theorem partitionElement_equivariant [Fintype Γ] : Eqv (partitionValue W : (SampleDomain → Γ) → W.M.F) := fun g _ hE => smul_partitionElement g hE.1
theorem partitionElement_const (c : Γ) : partitionValue W (fun _ => c) = 0 := by
  rw [partitionValue, show Setoid.ker (fun _ : SampleDomain => c) = ⊤ from top_le_iff.1 fun _ _ _ => rfl]
  exact W.embed_base_eq_zero
private theorem partitionPath_norm_sq {Z : SampleDomain → Γ} (h : Loc Z) : (PartitionPath.F (Setoid.ker Z)).norm ^ 2 = H Z := by
  obtain ⟨I, hI⟩ := h.exists_on
  rw [(PartitionPath.supported_F hI).norm_sq_eq_pairing, (PartitionPath.compatible_F_and_pairing_of_le hI le_rfl).2, partitionEntropy_eq_entropy hI]
theorem partitionElement_law_gaussian {Z : SampleDomain → Γ} (h : Loc Z) : (partitionValue W Z).marginalMeasure = ProbabilityTheory.gaussianReal 0 (H Z).toNNReal := by
  refine Filtration2.filtrationLaw_eq_of_tail _ fun a => ?_
  have map := ProbabilityTheory.gaussianReal_map_const_mul (μ := 0) (v := 1) (PartitionPath.F (Setoid.ker Z)).norm
  rw [mul_zero, mul_one] at map
  rw [partitionValue, FiniteRankModel.val_eq_dim, W.val_step_embed (partitionPath_isAdapted h), scaledGaussianTail, ← partitionPath_norm_sq h, Real.toNNReal_of_nonneg (sq_nonneg _),
    ← map, map_measureReal_apply (by fun_prop) measurableSet_Ici]
  rfl
theorem normFromZero_partitionElement_sq {Z : SampleDomain → Γ} (h : Loc Z) : norm2 (partitionValue W Z) ^ 2 = H Z := by
  rw [partitionValue, (W.degree_norm_embed (partitionPath_isAdapted h)).2, partitionPath_norm_sq h]
theorem gram_partitionElement_of_coarser {Z : SampleDomain → Γ} {Z' : SampleDomain → Δ} (h : Loc Z) (h' : determinedBy Z' Z) :
    pairing2 (partitionValue W Z) (partitionValue W Z') = H Z' := by
  obtain ⟨I, hI⟩ := h.exists_on
  have chain := PartitionPath.compatible_F_and_pairing_of_le hI (ker_le_of_refines h')
  rw [partitionValue, partitionValue, W.inner_embed_of_compatible chain.1, chain.2, partitionEntropy_eq_entropy (hI.trans (ker_le_of_refines h'))]
theorem dist_sq_partitionElement_of_coarser {Z : SampleDomain → Γ} {Z' : SampleDomain → Δ} (h : Loc Z) (h' : determinedBy Z' Z) :
    dist (partitionValue W Z) (partitionValue W Z') ^ 2 = H Z - H Z' := by
  rw [dist_sq_eq_norm_sq_sub_inner, normFromZero_partitionElement_sq h, normFromZero_partitionElement_sq (h.of_determined h'), gram_partitionElement_of_coarser h h']
  ring
theorem dist_partitionElement_le {Z : SampleDomain → Γ} {Z' : SampleDomain → Δ} (h : Loc Z) (h' : Loc Z') :
    dist (partitionValue W Z) (partitionValue W Z') ≤ √(H (pair2 Z Z') - H Z') + √(H (pair2 Z Z') - H Z) := by
  obtain ⟨I, hI⟩ := (h.pair2 h').exists_on
  have h₁ : ConfigPartition.DependsOnlyOn (Setoid.ker Z) I := hI.trans ((ker_pair Z Z').le.trans inf_le_left)
  have h₂ : ConfigPartition.DependsOnlyOn (Setoid.ker Z') I := hI.trans ((ker_pair Z Z').le.trans inf_le_right)
  rw [← partitionEntropy_eq_entropy hI, ← partitionEntropy_eq_entropy h₁, ← partitionEntropy_eq_entropy h₂, ker_pair]
  exact W.dist_embed_le_sqrt_sum h₁ h₂
theorem partitionElement_pair_of_indep {Z : SampleDomain → Γ} {Z' : SampleDomain → Δ} (h : Indep Z Z') :
    partitionValue W (pair2 Z Z') = partitionValue W Z ⊞₂ partitionValue W Z' ∧ pairing2 (partitionValue W Z) (partitionValue W Z') = 0 := by
  have loc := h.1.pair2 h.2.1
  obtain ⟨I, hI⟩ := loc.exists_on
  have h₁ : ConfigPartition.DependsOnlyOn (Setoid.ker Z) I := hI.trans ((ker_pair Z Z').le.trans inf_le_left)
  have h₂ : ConfigPartition.DependsOnlyOn (Setoid.ker Z') I := hI.trans ((ker_pair Z Z').le.trans inf_le_right)
  have hPairingZero : pairing2 (partitionValue W Z) (partitionValue W Z') = 0 := by
    have sq : dist (partitionValue W Z) (partitionValue W Z') ^ 2 = _ := W.dist_sq_embed_of_comparable h₁ h₂
      (.inr (.inr (by rw [← ker_pair, partitionEntropy_eq_entropy hI, partitionEntropy_eq_entropy h₁, partitionEntropy_eq_entropy h₂, h.H])))
    rw [← ker_pair, partitionEntropy_eq_entropy hI, partitionEntropy_eq_entropy h₁, partitionEntropy_eq_entropy h₂, h.H, dist_sq_eq_norm_sq_sub_inner, normFromZero_partitionElement_sq h.1, normFromZero_partitionElement_sq h.2.1] at sq
    linarith
  have sum : norm2 (partitionValue W Z ⊞₂ partitionValue W Z') ^ 2 = H Z + H Z' := by
    rw [normOf_box_sq, normFromZero_partitionElement_sq h.1, normFromZero_partitionElement_sq h.2.1, hPairingZero, mul_zero, add_zero]
  refine ⟨eq_add_of_norm_le ((sq_le_sq₀ (normOf_nonneg _) (normOf_nonneg _)).1 ?_) ?_, hPairingZero⟩
  · rw [sum, normFromZero_partitionElement_sq loc, h.H]
  · rw [sum, gram_partitionElement_of_coarser loc fun _ _ e => congrArg Prod.fst e, gram_partitionElement_of_coarser loc fun _ _ e => congrArg Prod.snd e]

theorem smul_preserves_law_moment (g : RenamingGroup) (y : W.M.F) : (g • y).marginalMeasure = y.marginalMeasure ∧ (g • y).firstMoment = y.firstMoment :=
  ⟨Filtration2.distribution_map _ (W.hActDim g Unit) (W.act.hom g).app_top y, W.firstMoment_actOn g y⟩
theorem cancelsOnSteps_smul (g : RenamingGroup) {n n' y : W.M.F} (h : Filtration2.CancelsOnSteps n n' y) : Filtration2.CancelsOnSteps (g • n) (g • n') (g • y) := fun a => by
  have ind : Filtration2.indicator2 ((g • y).step a) = g • Filtration2.indicator2 (y.step a) :=
    (Filtration2.map_indicator _ (W.hActDim g Unit) (W.act.hom g).app_top _).symm
  rw [Filtration2.IsCellSplit, ind, inner_smul_smul2, inner_smul_smul2]
  exact h a
theorem isOpposite_smul (g : RenamingGroup) {n n' : W.M.F} (h : Filtration2.IsOpposite n n') : Filtration2.IsOpposite (g • n) (g • n') := by
  rw [Filtration2.IsOpposite, ← smul_box2, h, action_zero]

end AuxiliaryTheory.PrimeCoordinates
