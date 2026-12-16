/- Reading edition
Constructs a dense core model mapping isometrically into a given model, proves the
pushforward respects box sums, scaling, group actions and moments, and transports
combination systems along it.
-/

module

public import P.AuxiliaryBounds.C.CombinationSystemStructure
import P.PrimeCoordinates.I.ImportedModelTransport
import P.Auxiliary.D.DimensionPreservingHomTransfer

namespace AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates
export _root_.AuxiliaryTheory.PrimeCoordinates (exists_range_eq_approxClosure partitionPath_isAdapted)
end AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates
namespace AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.EquivariantModel.IsDense
export _root_.AuxiliaryTheory.EquivariantModel.IsDense (dense)
end AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.EquivariantModel.IsDense
namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates
open _root_.AuxiliaryTheory _root_.AuxiliaryTheory.PrimeCoordinates
open MetricCone CompleteCATZeroSpace

structure Core {K : Type} [Field K] (W : EquivariantModel K) where
  W' : EquivariantModel K
  dense : W'.IsDense
  φ : W'.M.toSubmoduleModel.Hom W.M.toSubmoduleModel
  size2 : ∀ (ι : Type) [Fintype ι] (S : W'.M.Sub ι), FiniteRankModel.size2 (M := W.M) (φ.app ι S) = FiniteRankModel.size2 S
  range : ∀ (ι : Type) [Fintype ι] (S : W.M.Sub ι), S ∈ Set.range (φ.app ι) ↔ S ∈ W.M.approxClosure W.basicSubs ι
  F : ∀ x : PartitionPath CoordSlot, x.IsFinitelyAdapted → FiniteRankModel.mapFiltration φ (size2 Unit) (W'.F x) = W.F x
  g : ∀ (g : RenamingGroup) (y : W'.M.F), FiniteRankModel.mapFiltration φ (size2 Unit) (g • y) = g • FiniteRankModel.mapFiltration φ (size2 Unit) y
attribute [instance] Core.dense

theorem nonempty_core_of_exists_ne_zero_one {K : Type} [Field K] (hK : ∃ α : K, α ≠ 0 ∧ α ≠ 1) (W : EquivariantModel K) :
    Nonempty (Core W) := by
  obtain ⟨b, hb⟩ := exists_range_eq_approxClosure W
  exact ⟨⟨b.transportModel, ⟨fun ι _ => b.approxClosure_eq_univ_of_image_mem fun S => (hb ι).subset ⟨S, rfl⟩, hK⟩, b.φ, b.eval_pairing_cancels,
    fun ι _ S => Set.ext_iff.1 (hb ι) S, b.map_F, b.mapFiltration_smul_group⟩⟩
namespace Core
section Field
variable {K : Type} [Field K] {W : EquivariantModel K} (c : Core W) {Γ : Type}
def shiftIncrement (y : c.W'.M.F) : W.M.F := FiniteRankModel.mapFiltration c.φ (c.size2 Unit) y
theorem isometry_shift_increment : Isometry c.shiftIncrement := FiniteRankModel.isometry_isoTransfer _ _
theorem shift_increment_box (x y : c.W'.M.F) : c.shiftIncrement (x ⊞₂ y) = c.shiftIncrement x ⊞₂ c.shiftIncrement y := FiniteRankModel.isoTransfer_add _ _ x y
theorem shift_increment_smul (t : ℝ≥0) (x : c.W'.M.F) : c.shiftIncrement (t • x) = t • c.shiftIncrement x := FiniteRankModel.isoTransfer_smul _ _ t x
theorem shift_increment_zero2 : c.shiftIncrement 0 = 0 := FiniteRankModel.isoTransfer_zero _ _
theorem pushforward_gram_and_norm_from_zero (x y : c.W'.M.F) : pairing2 (c.shiftIncrement x) (c.shiftIncrement y) = pairing2 x y ∧ norm2 (c.shiftIncrement x) = norm2 x :=
  ⟨FiniteRankModel.inner_isoTransfer _ _ x y, by simpa [norm2, c.shift_increment_zero2] using c.isometry_shift_increment.dist_eq x 0⟩
theorem pushforward_law_and_first_moment (x : c.W'.M.F) : (c.shiftIncrement x).extendedGroupLaw = x.extendedGroupLaw ∧ (c.shiftIncrement x).mean2 = x.mean2 :=
  ⟨FiniteRankModel.isoTransfer_preserves_total _ _ x, FiniteRankModel.firstMoment_mapFiltration _ _ x⟩
theorem shift_increment_renaming_smul2 (g : RenamingGroup) (x : c.W'.M.F) : c.shiftIncrement (g • x) = g • c.shiftIncrement x := c.g g x
theorem shift_increment_truncate2 (A : ℝ≥0) (x : c.W'.M.F) : c.shiftIncrement (x.truncate2 A) = (c.shiftIncrement x).truncate2 A :=
  FiniteRankModel.isoTransfer_truncate _ _ A x
theorem pushforward_partition_element {Z : SampleDomain → Γ} (h : Loc Z) : c.shiftIncrement (partitionValue c.W' Z) = partitionValue W Z := c.F _ (partitionPath_isAdapted h)
theorem mem_range_pushforward_iff_is_generated (y : W.M.F) : y ∈ Set.range c.shiftIncrement ↔ IsGenerated W y := by
  refine ⟨?_, fun h => FiniteRankModel.exists_mapFiltration_of_steps_in_range c.φ (c.size2 Unit) fun a => (c.range Unit _).2 (h a)⟩
  rintro ⟨x, rfl⟩ t
  exact (c.range Unit _).1 ⟨_, rfl⟩
theorem fixed_by_stabilizer_pushforward_iff (Z : SampleDomain → Γ) (x : c.W'.M.F) : Invariant2 Z (c.shiftIncrement x) ↔ Invariant2 Z x :=
  forall_congr' fun g => imp_congr_right fun _ => by rw [← c.shift_increment_renaming_smul2, c.isometry_shift_increment.injective.eq_iff]
private theorem dist_pushforward (x y : c.W'.M.F) : dist (c.shiftIncrement x) (c.shiftIncrement y) = dist x y :=
  c.isometry_shift_increment.dist_eq x y
end Field
variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} (c : Core W)
private theorem is_generated_fixed_iff_exists_preimage {Γ : Type} {Z : SampleDomain → Γ} {y : W.M.F} :
    FixedByStabilizerInCone W Z y ↔ ∃ x, FixedByStabilizerInCone c.W' Z x ∧ c.shiftIncrement x = y := by
  constructor
  · rintro ⟨hX, hF⟩
    obtain ⟨x, rfl⟩ := (c.mem_range_pushforward_iff_is_generated _).2 hX
    exact ⟨x, ⟨fun t => by simp [EquivariantModel.IsDense.dense], (c.fixed_by_stabilizer_pushforward_iff Z x).1 hF⟩, rfl⟩
  · rintro ⟨x, ⟨-, hx⟩, rfl⟩
    exact ⟨(c.mem_range_pushforward_iff_is_generated _).1 ⟨x, rfl⟩, (c.fixed_by_stabilizer_pushforward_iff Z x).2 hx⟩
private def pushforwardCombinationSystem [NeZero p] {n η Λ} (𝒥 : WeightedLevelCombination c.W' n η Λ) : WeightedLevelCombination W n η Λ where
  comb E a := c.shiftIncrement (𝒥.comb E a)
  weightedGeneratorSum_add E a b h := by rw [𝒥.weightedGeneratorSum_add E a b h, c.shift_increment_box]
  tScale E t a h := by rw [𝒥.tScale E t a h, c.shift_increment_smul]
  gram E a b h := by rw [(c.pushforward_gram_and_norm_from_zero _ _).1, 𝒥.gram E a b h]
  sub E i a h h0 := by rw [𝒥.sub E i a h h0]
  hEquivariant E a g h := by rw [← c.shift_increment_renaming_smul2, 𝒥.hEquivariant E a g h]
  familyChange E E' a h h' hd := by rw [𝒥.familyChange E E' a h h' hd]
  shearMatrix E a α γ β χ i hNonzero h hl := by rw [𝒥.shearMatrix E a α γ β χ i hNonzero h hl]
  indepComp E Z κ a ϱ h hDataZ hGammaLe10 := by
    rw [← c.pushforward_partition_element hDataZ.2.1, ← c.shift_increment_smul, ← c.shift_increment_box, ← c.shift_increment_box,
      𝒥.indepComp E Z κ a ϱ h hDataZ hGammaLe10]
  mass E a h := by rw [← c.pushforward_partition_element h.1, (c.pushforward_gram_and_norm_from_zero _ _).1, 𝒥.mass E a h]
  independent_combination E Z a h hDataZ := by rw [← c.pushforward_partition_element (h.1.pair2 hDataZ.2.1), (c.pushforward_gram_and_norm_from_zero _ _).1, 𝒥.independent_combination E Z a h hDataZ]
  multProd E a _ := (c.mem_range_pushforward_iff_is_generated _).1 ⟨_, rfl⟩
  prod E Z a b y y' h hDataZ hy hy' := by
    obtain ⟨x, hx, rfl⟩ := c.is_generated_fixed_iff_exists_preimage.1 hy
    obtain ⟨x', hx', rfl⟩ := c.is_generated_fixed_iff_exists_preimage.1 hy'
    rw [← c.shift_increment_box, ← c.shift_increment_box, c.dist_pushforward, c.dist_pushforward, c.dist_pushforward,
      𝒥.prod E Z a b x x' h hDataZ hx hx']
  pos E Z a y h hDataZ hy := by
    obtain ⟨x, hx, rfl⟩ := c.is_generated_fixed_iff_exists_preimage.1 hy
    rw [(c.pushforward_gram_and_norm_from_zero _ _).1]
    exact 𝒥.pos E Z a x h hDataZ hx
  moment E a k h := by
    rw [(c.pushforward_law_and_first_moment _).1, (c.pushforward_gram_and_norm_from_zero _ 0).2]
    exact 𝒥.moment E a k h
  pointChange E E' a ϱ h h' hGammaLe10 := by
    rw [c.dist_pushforward]
    exact 𝒥.pointChange E E' a ϱ h h' hGammaLe10
  mean E a h := by rw [(c.pushforward_law_and_first_moment _).2, 𝒥.mean E a h]
  unit E a β h := by rw [𝒥.unit E a β h]
private theorem pushforward_constrained_value [NeZero p] {n η Λ} (𝒥 : WeightedLevelCombination c.W' n η Λ) (l j E₁ E₂ s) :
    (c.pushforwardCombinationSystem 𝒥).shiftedCombination l j E₁ E₂ s = c.shiftIncrement (𝒥.shiftedCombination l j E₁ E₂ s) := rfl
theorem exists_compatible_family [NeZero p] {n η Λ} (𝒥 : WeightedLevelCombination c.W' n η Λ) (h : 𝒥.HasFibreInterpIdentities) :
    ∃ shiftedSystem : WeightedLevelCombination W n η Λ, shiftedSystem.HasFibreInterpIdentities ∧
    ∀ {σ : Type} [Fintype σ] (E : σ → SampleDomain → ZMod (p ^ n)) a, shiftedSystem.comb E a = c.shiftIncrement (𝒥.comb E a) := by
  refine ⟨c.pushforwardCombinationSystem 𝒥, fun l j E₁ E₂ N s hu hN => ?_, fun E a => rfl⟩
  obtain ⟨h₁, h₂⟩ := h l j E₁ E₂ N s hu hN
  have hh : ∀ z, supportFiberLimit p (N.map (embed2 p)) (fun v => c.shiftIncrement (z v)) (embed2 p s) =
      c.shiftIncrement (supportFiberLimit p (N.map (embed2 p)) z (embed2 p s)) := (supportFiberLimit_map p _ · _ c.φ (c.size2 Unit))
  simp only [pushforward_constrained_value, ← c.shift_increment_smul, hh, c.dist_pushforward]
  exact ⟨(c.pushforward_gram_and_norm_from_zero _ 0).2 ▸ h₁, h₂⟩
end Core

end AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates
