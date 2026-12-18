/- Reading edition
Constructs a dense core when the field has at least three elements, characterizes its
filtration image, and transports combination families through an equivariant isometry.
-/

module

public import P.PrimeCoordinates.C.CombinationSystemsAndFiberIdentity
import P.PrimeCoordinates.E.EquivariantModelApproximationClosure
import P.Auxiliary.D.DimensionPreservingMapsAndGenerators

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates
open MetricCone CompleteCATZeroSpace

structure Core {K : Type} [Field K] (W : EquivariantModel K) where
  W' : EquivariantModel K
  dense : W'.IsDense
  φ : W'.M.toSubmoduleModel.Hom W.M.toSubmoduleModel
  size2 : ∀ (ι : Type) [Fintype ι] (S : W'.M.Sub ι), FiniteRankModel.relativeDimension (M := W.M) (φ.app ι S) = FiniteRankModel.relativeDimension S
  range : ∀ (ι : Type) [Fintype ι] (S : W.M.Sub ι), S ∈ Set.range (φ.app ι) ↔ S ∈ W.M.approxClosure W.basicSubs ι
  F : ∀ x : PartitionPath CoordSlot, x.IsFinitelyAdapted → FiniteRankModel.mapFiltration φ (size2 Unit) (W'.F x) = W.F x
  g : ∀ (g : RenamingGroup) (y : W'.M.F), FiniteRankModel.mapFiltration φ (size2 Unit) (g • y) = g • FiniteRankModel.mapFiltration φ (size2 Unit) y
attribute [instance] Core.dense

theorem exists_dense_core {K : Type} [Field K] (hK : ∃ α : K, α ≠ 0 ∧ α ≠ 1) (W : EquivariantModel K) : Nonempty (Core W) := by
  obtain ⟨b, range⟩ := exists_range_eq_approxClosure W
  exact ⟨{ W' := b.transportModel
           dense := ⟨fun ι _ => b.approxClosure_eq_univ_of_image_mem fun S => (range ι).le ⟨S, rfl⟩, hK⟩
           φ := b.φ
           size2 := b.preservesDim
           range := fun ι _ S => by rw [← range]; rfl
           F := b.map_F
           g := b.mapFiltration_smul_group }⟩

namespace Core
section Field
variable {K : Type} [Field K] {W : EquivariantModel K} (c : Core W) {Γ : Type}
def pushforward (y : c.W'.M.F) : W.M.F := FiniteRankModel.mapFiltration c.φ (c.size2 Unit) y
theorem isometry_pushforward : Isometry c.pushforward := FiniteRankModel.mapFiltration_isometry _ _
theorem pushforward_add (x y : c.W'.M.F) : c.pushforward (x ⊞₂ y) = c.pushforward x ⊞₂ c.pushforward y := FiniteRankModel.mapFiltration_add _ _ x y
theorem pushforward_smul (t : ℝ≥0) (x : c.W'.M.F) : c.pushforward (t • x) = t • c.pushforward x := FiniteRankModel.mapFiltration_smul _ _ t x
theorem pushforward_zero : c.pushforward 0 = 0 := FiniteRankModel.mapFiltration_zero _ _
theorem gram_norm_pushforward (x y : c.W'.M.F) : pairing2 (c.pushforward x) (c.pushforward y) = pairing2 x y ∧ norm2 (c.pushforward x) = norm2 x :=
  ⟨FiniteRankModel.inner_mapFiltration _ _ x y, by rw [norm2, ← c.pushforward_zero, c.isometry_pushforward.dist_eq, norm2]⟩
theorem measure_first_moment_pushforward (x : c.W'.M.F) : (c.pushforward x).marginalMeasure = x.marginalMeasure ∧ (c.pushforward x).firstMoment = x.firstMoment :=
  ⟨FiniteRankModel.marginalMeasure_mapFiltration _ _ x, FiniteRankModel.firstMoment_mapFiltration _ _ x⟩
theorem pushforward_action (g : RenamingGroup) (x : c.W'.M.F) : c.pushforward (g • x) = g • c.pushforward x := c.g g x
theorem pushforward_truncate (A : ℝ≥0) (x : c.W'.M.F) : c.pushforward (x.truncate2 A) = (c.pushforward x).truncate2 A := FiniteRankModel.mapFiltration_truncate _ _ A x
theorem pushforward_partitionElement {Z : SampleDomain → Γ} (h : Loc Z) : c.pushforward (partitionValue c.W' Z) = partitionValue W Z := c.F _ (partitionPath_isAdapted h)
theorem mem_range_iff_generated (y : W.M.F) : y ∈ Set.range c.pushforward ↔ IsGenerated W y := by
  refine ⟨?_, fun h => FiniteRankModel.exists_mapFiltration_of_steps_in_range _ _ fun t => (c.range Unit _).2 (h t)⟩
  rintro ⟨x, rfl⟩ t
  exact (c.range Unit _).1 ⟨x.step t, rfl⟩
theorem fixed_pushforward_iff (Z : SampleDomain → Γ) (x : c.W'.M.F) : Invariant2 Z (c.pushforward x) ↔ Invariant2 Z x :=
  forall₂_congr fun g _ => by rw [← c.pushforward_action, c.isometry_pushforward.injective.eq_iff]
private theorem dist_pushforward (x y : c.W'.M.F) : dist (c.pushforward x) (c.pushforward y) = dist x y := c.isometry_pushforward.dist_eq x y
end Field
variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} (c : Core W)
private theorem generated_fixed_iff_exists_lift {Γ : Type} {Z : SampleDomain → Γ} {y : W.M.F} : IsGeneratedFixed W Z y ↔ ∃ x, IsGeneratedFixed c.W' Z x ∧ c.pushforward x = y := by
  constructor
  · rintro ⟨hX, hDataZ⟩
    obtain ⟨x, rfl⟩ := (c.mem_range_iff_generated y).2 hX
    exact ⟨x, ⟨fun t => (c.dense.dense Unit).ge trivial, (c.fixed_pushforward_iff Z x).1 hDataZ⟩, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨(c.mem_range_iff_generated _).1 ⟨x, rfl⟩, (c.fixed_pushforward_iff Z x).2 hx.2⟩
private def pushforwardCombinationFamily [NeZero p] {n η Λ} (𝒥 : CombinationSystem c.W' n η Λ) : CombinationSystem W n η Λ where
  comb E a := c.pushforward (𝒥.comb E a)
  weightedGeneratorSum_add E a b h := by rw [𝒥.weightedGeneratorSum_add E a b h, c.pushforward_add]
  weighted_sum_smul E t a h := by rw [𝒥.weighted_sum_smul E t a h, c.pushforward_smul]
  gram E a b h := by rw [(c.gram_norm_pushforward _ _).1, 𝒥.gram E a b h]
  sub E i a h h0 := by rw [𝒥.sub E i a h h0]
  hEquivariant E a g h := by rw [← c.pushforward_action, 𝒥.hEquivariant E a g h]
  family_congr E E' a h h' hd := by rw [𝒥.family_congr E E' a h h' hd]
  shear_invariance E a α γ β χ i hNonzero h hl := by rw [𝒥.shear_invariance E a α γ β χ i hNonzero h hl]
  independent_shift E Z κ a ϱ h hDataZ hShiftBound := by
    rw [← c.pushforward_partitionElement hDataZ.2.1, ← c.pushforward_smul, ← c.pushforward_add, ← c.pushforward_add, 𝒥.independent_shift E Z κ a ϱ h hDataZ hShiftBound]
  mass E a h := by rw [← c.pushforward_partitionElement h.1, (c.gram_norm_pushforward _ _).1, 𝒥.mass E a h]
  mass_pair_of_indep E Z a h hDataZ := by rw [← c.pushforward_partitionElement (h.1.pair2 hDataZ.2.1), (c.gram_norm_pushforward _ _).1, 𝒥.mass_pair_of_indep E Z a h hDataZ]
  combination_mem E a _ := (c.mem_range_iff_generated _).1 ⟨_, rfl⟩
  prod E Z a b y y' h hDataZ hy hy' := by
    obtain ⟨x, hx, rfl⟩ := c.generated_fixed_iff_exists_lift.1 hy
    obtain ⟨x', hx', rfl⟩ := c.generated_fixed_iff_exists_lift.1 hy'
    rw [← c.pushforward_add, ← c.pushforward_add, c.dist_pushforward, c.dist_pushforward, c.dist_pushforward, 𝒥.prod E Z a b x x' h hDataZ hx hx']
  pos E Z a y h hDataZ hy := by
    obtain ⟨x, hx, rfl⟩ := c.generated_fixed_iff_exists_lift.1 hy
    rw [(c.gram_norm_pushforward _ _).1]
    exact 𝒥.pos E Z a x h hDataZ hx
  moment E a k h := by
    rw [(c.measure_first_moment_pushforward _).1, (c.gram_norm_pushforward _ 0).2]
    exact 𝒥.moment E a k h
  combination_bound E E' a ϱ h h' hShiftBound := by
    rw [c.dist_pushforward]
    exact 𝒥.combination_bound E E' a ϱ h h' hShiftBound
  mean E a h := by rw [(c.measure_first_moment_pushforward _).2, 𝒥.mean E a h]
  unit E a β h := by rw [𝒥.unit E a β h]
private theorem constrained_value_pushforward [NeZero p] {n η Λ} (𝒥 : CombinationSystem c.W' n η Λ) (l j E₁ E₂ s) :
    (c.pushforwardCombinationFamily 𝒥).constrainedValue l j E₁ E₂ s = c.pushforward (𝒥.constrainedValue l j E₁ E₂ s) := rfl
theorem exists_pushforward_combination_family [NeZero p] {n η Λ} (𝒥 : CombinationSystem c.W' n η Λ) (h : 𝒥.SatisfiesFiberIdentity) : ∃ targetSystem : CombinationSystem W n η Λ, targetSystem.SatisfiesFiberIdentity ∧
    ∀ {σ : Type} [Fintype σ] (E : σ → SampleDomain → ZMod (p ^ n)) a, targetSystem.comb E a = c.pushforward (𝒥.comb E a) := by
  refine ⟨c.pushforwardCombinationFamily 𝒥, fun l j E₁ E₂ N s hE hN => ?_, fun _ _ => rfl⟩
  have hom := supportFiberLimit_map p (N.map (embed2 p))
    (fun v => (lo η l).toNNReal • 𝒥.constrainedValue l j E₁ E₂ (Function.invFun (embed2 p) v)) (embed2 p s) c.φ (c.size2 Unit)
  change supportFiberLimit p _ (fun v => c.pushforward _) _ = c.pushforward _ at hom
  simp only [c.constrained_value_pushforward, ← c.pushforward_smul, hom, c.dist_pushforward, (c.gram_norm_pushforward _ 0).2]
  exact h l j E₁ E₂ N s hE hN
end Core

end AuxiliaryTheory.PrimeCoordinates
