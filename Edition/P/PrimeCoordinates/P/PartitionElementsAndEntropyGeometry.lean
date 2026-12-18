/- Reading edition
Relates partition elements to entropy through squared norms, Gram pairings and distances,
and proves equivariance under renaming and orthogonal decomposition for independent
variables.
-/

module

public import P.Auxiliary.D.DenseEquivariantModelPredicates
import P.Auxiliary.F.FiltrationSupportAndDensity
import P.Auxiliary.A.AgreementSetoidsAndRenamings

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace AuxiliaryTheory.PrimeCoordinates

open MetricCone CompleteCATZeroSpace

variable {K : Type} [Field K] {W : EquivariantModel K} {Γ Δ : Type}

theorem Loc.exists_on {Z : SampleDomain → Γ} (h : Loc Z) : ∃ I, ConfigPartition.DependsOnlyOn (Setoid.ker Z) I :=
  h.imp fun _ => dependsOn_iff_kerOn.mp

theorem ker_le_of_refines {Z : SampleDomain → Γ} {Z' : SampleDomain → Δ} (h : determinedBy Z' Z) :
    Setoid.ker Z ≤ Setoid.ker Z' := fun ω ω' => h ω ω'

theorem ker_pair (Z : SampleDomain → Γ) (Z' : SampleDomain → Δ) :
    Setoid.ker (pair2 Z Z') = Setoid.ker Z ⊓ Setoid.ker Z' :=
  Setoid.ext fun _ _ => by simp [Setoid.inf_iff_and, Prod.ext_iff]

theorem partitionEntropy_eq_entropy {Z : SampleDomain → Γ} {I : Finset CoordSlot} (h : ConfigPartition.DependsOnlyOn (Setoid.ker Z) I) :
    partitionEntropy I (Setoid.ker Z) = H Z := (entropy_eq_partitionEntropy (dependsOn_iff_kerOn.mpr h)).symm

theorem smul_F_of_adapted (g : RenamingGroup) {x : PartitionPath CoordSlot} (h : x.IsFinitelyAdapted) : g • W.F x = W.F (x.move g.1) :=
  EquivariantModel.actOn_embed _ g h

theorem partitionPath_isAdapted {Z : SampleDomain → Γ} (h : Loc Z) : (PartitionPath.F (Setoid.ker Z)).IsFinitelyAdapted :=
  (Loc.exists_on h).imp fun _ => PartitionPath.supported_F

theorem smul_partitionElement (g : RenamingGroup) {Z : SampleDomain → Γ} (h : Loc Z) : g • partitionValue W Z = partitionValue W (rename2 g Z) := by
  rw [partitionValue, partitionValue, smul_F_of_adapted g (partitionPath_isAdapted h), PartitionPath.move_F, ker_rename]

theorem partitionElement_eq_of_refines {Z : SampleDomain → Γ} {Z' : SampleDomain → Δ} (h : determinedBy Z Z') (h' : determinedBy Z' Z) :
    partitionValue W Z = partitionValue W Z' := by rw [partitionValue, partitionValue, le_antisymm (ker_le_of_refines h') (ker_le_of_refines h)]

theorem partitionElement_fixedByStabilizer {Z : SampleDomain → Γ} (h : Loc Z) : Invariant2 Z (partitionValue W Z) := fun g hg => by rw [smul_partitionElement g h, hg]

theorem partitionElement_equivariant [Fintype Γ] : Eqv (partitionValue W : (SampleDomain → Γ) → W.M.F) := fun g _ hE => smul_partitionElement g hE.1

theorem partitionElement_const (c : Γ) : partitionValue W (fun _ => c) = 0 := by
  rw [partitionValue, show Setoid.ker (fun _ : SampleDomain => c) = ⊤ from eq_top_iff.2 fun _ _ _ => rfl]; exact W.embed_base_eq_zero

theorem gram_partitionElement_of_coarser {Z : SampleDomain → Γ} {Z' : SampleDomain → Δ} (h : Loc Z) (h' : determinedBy Z' Z) :
    pairing2 (partitionValue W Z) (partitionValue W Z') = H Z' := by
  obtain ⟨I, hI⟩ := Loc.exists_on h
  obtain ⟨hc, hi⟩ := PartitionPath.compatible_F_and_pairing_of_le hI (ker_le_of_refines h')
  rw [partitionValue, partitionValue, W.inner_embed_of_compatible hc, hi, partitionEntropy_eq_entropy (le_trans hI (ker_le_of_refines h'))]

theorem normFromZero_partitionElement_sq {Z : SampleDomain → Γ} (h : Loc Z) : norm2 (partitionValue W Z) ^ 2 = H Z :=
  (MetricCone.inner_self _).symm.trans (gram_partitionElement_of_coarser h fun _ _ e => e)

private theorem exists_common_support_ker_pair {Z : SampleDomain → Γ} {Z' : SampleDomain → Δ} (h : Loc Z) (h' : Loc Z') :
    ∃ I, ConfigPartition.DependsOnlyOn (Setoid.ker Z) I ∧ ConfigPartition.DependsOnlyOn (Setoid.ker Z') I ∧
      ConfigPartition.DependsOnlyOn (Setoid.ker (pair2 Z Z')) I :=
  (Loc.exists_on (h.pair2 h')).imp fun _ hI =>
    ⟨le_trans hI (ker_le_of_refines (Locality.fst_factors_through_pair Z Z')),
      le_trans hI (ker_le_of_refines (Locality.snd_factors_through_pair Z Z')), hI⟩

theorem partitionElement_law_gaussian {Z : SampleDomain → Γ} (h : Loc Z) :
    (partitionValue W Z).extendedGroupLaw = ProbabilityTheory.gaussianReal 0 (H Z).toNNReal := by
  refine Filtration2.extendedGroupLaw_eq_of_tail _ fun a => ?_
  show _ = FiniteRankModel.size2 _
  rw [← normFromZero_partitionElement_sq (W := W) h, partitionValue, (W.degree_norm_embed (partitionPath_isAdapted h)).2, W.val_step_embed (partitionPath_isAdapted h), scaledGaussianTail,
    show {z : ℝ | a ≤ (PartitionPath.F (Setoid.ker Z)).norm * z} =
      ((PartitionPath.F (Setoid.ker Z)).norm * ·) ⁻¹' Set.Ici a from rfl,
    ← map_measureReal_apply (measurable_const_mul _) measurableSet_Ici,
    ProbabilityTheory.gaussianReal_map_const_mul, mul_zero]
  congr 2; ext; simp [sq_nonneg]

theorem dist_sq_partitionElement_of_coarser {Z : SampleDomain → Γ} {Z' : SampleDomain → Δ} (h : Loc Z) (h' : determinedBy Z' Z) :
    dist (partitionValue W Z) (partitionValue W Z') ^ 2 = H Z - H Z' := by
  have hip := gram_partitionElement_of_coarser (W := W) h h'
  unfold MetricCone.pairing2 at hip; rw [normFromZero_partitionElement_sq h, normFromZero_partitionElement_sq (h.of_determined h')] at hip; linarith

theorem dist_partition_element_le {Z : SampleDomain → Γ} {Z' : SampleDomain → Δ} (h : Loc Z) (h' : Loc Z') :
    dist (partitionValue W Z) (partitionValue W Z') ≤ √(H (pair2 Z Z') - H Z') + √(H (pair2 Z Z') - H Z) := by
  obtain ⟨I, h₁, h₂, h₃⟩ := exists_common_support_ker_pair h h'
  have e := W.dist_embed_le_sqrt_sum h₁ h₂
  rwa [← ker_pair, partitionEntropy_eq_entropy h₁, partitionEntropy_eq_entropy h₂, partitionEntropy_eq_entropy h₃] at e

theorem partitionElement_pair_of_indep {Z : SampleDomain → Γ} {Z' : SampleDomain → Δ} (h : Indep Z Z') :
    partitionValue W (pair2 Z Z') = partitionValue W Z ⊞₂ partitionValue W Z' ∧ pairing2 (partitionValue W Z) (partitionValue W Z') = 0 := by
  have hp := h.1.pair2 h.2.1
  obtain ⟨I, h₁, h₂, h₃⟩ := exists_common_support_ker_pair h.1 h.2.1
  have hs := W.dist_sq_embed_of_comparable h₁ h₂
  rw [← ker_pair, partitionEntropy_eq_entropy h₁, partitionEntropy_eq_entropy h₂, partitionEntropy_eq_entropy h₃, h.H] at hs
  have hPartitionPairZero : MetricCone.pairing2 (partitionValue W Z) (partitionValue W Z') = 0 := by
    unfold MetricCone.pairing2; rw [normFromZero_partitionElement_sq h.1, normFromZero_partitionElement_sq h.2.1, partitionValue, partitionValue, hs (Or.inr (Or.inr rfl))]; ring
  have hb := MetricCone.normOf_box_sq (partitionValue W Z) (partitionValue W Z')
  rw [hPartitionPairZero, normFromZero_partitionElement_sq h.1, normFromZero_partitionElement_sq h.2.1] at hb
  refine ⟨MetricCone.eq_add_of_norm_le ((sq_le_sq₀ (MetricCone.normOf_nonneg _) (MetricCone.normOf_nonneg _)).1
    (by rw [normFromZero_partitionElement_sq hp, h.H, hb]; linarith)) ?_, hPartitionPairZero⟩
  rw [hb, gram_partitionElement_of_coarser hp (Locality.fst_factors_through_pair Z Z'),
    gram_partitionElement_of_coarser hp (Locality.snd_factors_through_pair Z Z')]
  linarith

theorem smul_preserves_law_moment (g : RenamingGroup) (y : W.M.F) : (g • y).extendedGroupLaw = y.extendedGroupLaw ∧ (g • y).mean2 = y.mean2 :=
  ⟨FiniteRankModel.isoTransfer_preserves_total _ (W.hActDim g Unit) y, W.degree_actOn g y⟩

theorem cancelsOnSteps_smul (g : RenamingGroup) {n n' y : W.M.F} (h : Filtration2.CancelsOnSteps n n' y) :
    Filtration2.CancelsOnSteps (g • n) (g • n') (g • y) := fun a => by
  have e : g • Filtration2.indicator2 (y.step a) = Filtration2.indicator2 ((g • y).step a) :=
    (Filtration2.map_indicator _ _ _ _ : FiniteRankModel.mapFiltration (W.act.hom g) (W.hActDim g Unit) (Filtration2.indicator2 (y.step a)) = _)
  have pairing2 : ∀ x z : W.M.F, MetricCone.pairing2 (g • x) (g • z) = MetricCone.pairing2 x z := W.inner_actOn g
  simpa only [Filtration2.IsCellSplit, ← e, pairing2] using h a

theorem isOpposite_smul (g : RenamingGroup) {n n' : W.M.F} (h : Filtration2.IsOpposite n n') : Filtration2.IsOpposite (g • n) (g • n') :=
  FiniteRankModel.isoTransfer_equiv _ (W.hActDim g Unit) h

end AuxiliaryTheory.PrimeCoordinates
