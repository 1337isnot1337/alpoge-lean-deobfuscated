/- Reading edition
Uses matrix invariance and opposites at the identity to realize tame Gaussian data by an
EquivariantGaussianEmbedding. Transfers frame laws, BlockData and IsAdmissibleZeta via a Core.
-/

module
public import P.CoordinateModels.M.ModularEmbeddingConsequences
public import P.PrimeCoordinates.M.MatrixDimensionInvariantProfiles
public import P.PrimeCoordinates.D.DenseCoresOfEquivariantModels
import P.CoordinateModels.P.PullbackOfBlockFiltrationLaws
import all P.PrimeCoordinates.D.DenseCoresOfEquivariantModels

@[expose] public section
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.CoordinateModels
open MetricCone PrimeCoordinates
variable {p m : ℕ} [Fact p.Prime]

theorem exists_equivariant_realization {M : FiniteRankModel.{0} (PrimeFieldClosure p)} {κ : ℝ} {ζ : Condition p m →
    M.F} (h : IsGaussianEmbedding m κ ζ)
    (inv : FiltrationProfiles.MatrixDimInvariant (fun N : {N : Condition p m // isTame N} => ζ N.1) fun (g :
        LinearGroup p m) N => ⟨modularAction g N.1, N.2.modularAction g⟩)
    (hExistsOpposite : ∀ l j, j ≤ m + 1 → ∃ o, Filtration2.IsOpposite (ζ (cyclicSubmodule (PrimeCoordinates.basisImage (1 :
        LinearGroup p m) l) j)) o ∧
      ∀ N, (∃ j' ≤ j, N = cyclicSubmodule (PrimeCoordinates.basisImage (1 : LinearGroup p m) l) j') ∨ compatibleAt 1 l N →
        Filtration2.CancelsOnSteps (ζ (cyclicSubmodule (PrimeCoordinates.basisImage (1 : LinearGroup p m) l) j)) o (ζ N)) :
    ∃ (Ω : FiniteRankModel.{0} (PrimeFieldClosure p)) (X : EquivariantGaussianEmbedding m Ω κ) (φ :
        Ω.toSubmoduleModel.Hom M.toSubmoduleModel) (hφ : FiniteRankModel.PreservesDim φ),
      ∀ N, isTame N → FiniteRankModel.mapFiltration φ (hφ Unit) (X.ζ N) = ζ N := by
  classical
  obtain ⟨Ω, φ, hφ, a, x₀, mass, hx, move⟩ := FiltrationProfiles.exists_action_of_matrixDimInvariant
    (σ := fun (g : LinearGroup p m) (N : {N : Condition p m // isTame N}) => ⟨modularAction g N.1, N.2.modularAction g⟩)
    (fun N => Subtype.ext (actOn_one N.1)) (fun g g' N => Subtype.ext (actOn_mul g g' N.1)) inv
    (o := ⟨⊥, .inl Submodule.fg_bot⟩) fun g => by simpa only [act_bot] using h.bot
  let extendedX : Condition p m → Ω.F := fun N => if hN : isTame N then x₀ ⟨N, hN⟩ else 0
  have hApplyOfMem : ∀ {N} (hN : isTame N), extendedX N = x₀ ⟨N, hN⟩ := fun hN => dite_eq_left hN
  have e : ∀ N, isTame N → FiniteRankModel.mapFiltration φ (hφ Unit) (extendedX N) = ζ N := fun N hN => by rw [hApplyOfMem hN, hx]
  have hEquivariant : ∀ g N, isTame N → a.toFiltration3 g (extendedX N) = extendedX (modularAction g N) := fun g N hN => by
    rw [hApplyOfMem hN, hApplyOfMem (hN.modularAction g), move]
  refine ⟨Ω, ⟨⟨a.toGroupAction2, a.size2⟩, extendedX, h.pull φ (hφ Unit) e mass, hEquivariant, fun g l j hj => ?_⟩, φ, hφ, e⟩
  have size2 : FiniteRankModel.PreservesDim (φ.comp (a.hom g⁻¹)) := FiniteRankModel.PreservesDim.comp (a.size2 g⁻¹) hφ
  have back : ∀ N, isTame N → FiniteRankModel.mapFiltration (φ.comp (a.hom g⁻¹)) (size2 Unit) (extendedX N) =
      ζ (modularAction g⁻¹ N) := fun N hN => by
    rw [← e _ (hN.modularAction g⁻¹), ← hEquivariant g⁻¹ N hN]
    rfl
  have line : ∀ i, modularAction g⁻¹ (cyclicSubmodule (PrimeCoordinates.basisImage g l) i) =
      cyclicSubmodule (PrimeCoordinates.basisImage (1 : LinearGroup p m) l) i := fun i => by
    rw [act_linePoint, ← inv_mul_cancel g]
    rfl
  obtain ⟨o, hOpp, hCancels⟩ := hExistsOpposite l j hj
  refine ⟨M, φ.comp (a.hom g⁻¹), size2, o, by rwa [back _ (.inl (linePoint_fg _ _)), line], fun N hN => ?_⟩
  rw [back _ (.inl (linePoint_fg _ _)), line]
  rcases hN with ⟨i, hi, rfl⟩ | hN
  · rw [back _ (.inl (linePoint_fg _ _)), line]
    exact hCancels _ (.inl ⟨i, hi, rfl⟩)
  · rw [back _ hN.is_tame]
    exact hCancels _ (.inr (by simpa only [inv_mul_cancel] using hN.modularAction g⁻¹))

variable [NeZero p] {W : ResidueClosureModel p} (c : Core W) {n : ℕ}

def pushforwardFrame (ζ : GrowthScaleModels.PrimePowerCombination c.W' n) :
    GrowthScaleModels.PrimePowerCombination W n := fun E a => c.pushforward (ζ E a)

omit [NeZero p] in
private theorem pushforward_frame_apply (ζ : GrowthScaleModels.PrimePowerCombination c.W' n) {σ :
    Type} [Fintype σ] (E : σ → SampleDomain → ZMod (p ^ n)) (a) :
    pushforwardFrame c ζ E a = c.pushforward (ζ E a) := rfl

omit [NeZero p] in
private theorem map_filtration_core_comp {Ω : FiniteRankModel.{0} (PrimeFieldClosure p)} {φ :
    Ω.toSubmoduleModel.Hom c.W'.M.toSubmoduleModel} (h : FiniteRankModel.PreservesDim φ) (x : Ω.F) :
    FiniteRankModel.mapFiltration (c.φ.comp φ) (h.comp c.size2 Unit) x =
        c.pushforward (FiniteRankModel.mapFiltration φ (h Unit) x) := Filtration2.ext rfl

omit [NeZero p] in
private theorem pushforward_shifted_step (l : ℝ≥0) {Γ : Type} {Z : SampleDomain → Γ} (h : Loc Z) :
    c.pushforward (GrowthScaleModels.scaledRvFiltration c.W' l Z) =
    GrowthScaleModels.scaledRvFiltration W l Z :=
  (c.pushforward_smul l (partitionValue c.W' Z)).trans (congrArg (l • ·) (c.pushforward_partitionElement h))

theorem frame_laws_pushforward {ζ : GrowthScaleModels.PrimePowerCombination c.W' n} {κ κ₁ : ℝ} {l :
    ℝ≥0} (h : GrowthScaleModels.PrimePowerCombinationLaws ζ κ κ₁ l) :
    GrowthScaleModels.PrimePowerCombinationLaws (pushforwardFrame c ζ) κ κ₁ l where
  add E a b hE := by rw [pushforward_frame_apply, pushforward_frame_apply, pushforward_frame_apply, h.add E a b hE, c.pushforward_add]
  smul E t a hE := by rw [pushforward_frame_apply, pushforward_frame_apply, h.smul E t a hE, c.pushforward_smul]
  gram E a b hE := by rw [pushforward_frame_apply, pushforward_frame_apply, (c.gram_norm_pushforward _ _).1, h.gram E a b hE]
  sub E i a hE h0 := by rw [pushforward_frame_apply, pushforward_frame_apply, h.sub E i a hE h0]
  hEquivariant E a g hE := by rw [pushforward_frame_apply, pushforward_frame_apply, ← c.pushforward_action, h.hEquivariant E a g hE]
  invariant_under_unit_shear E a α γ β χ ne hβ hE hl := by rw [pushforward_frame_apply, pushforward_frame_apply, h.invariant_under_unit_shear E a α γ β χ ne hβ hE hl]
  independent_shift E Z f a hE hDataZ ha := by
    rw [pushforward_frame_apply, pushforward_frame_apply, ← pushforward_shifted_step c l hDataZ.2.1,
        ← c.pushforward_add, ← c.pushforward_add, h.independent_shift E Z f a hE hDataZ ha]
  mod E E' a hE hRenamed := by
    rw [pushforward_frame_apply, pushforward_frame_apply, c.isometry_pushforward.dist_eq]
    exact h.mod E E' a hE hRenamed
  pairing_indep E Z a hE hDataZ := by
    rw [pushforward_frame_apply, ← pushforward_shifted_step c 1 (hE.1.pair2 hDataZ.2.1), (c.gram_norm_pushforward _ _).1,
        h.pairing_indep E Z a hE hDataZ]
  combination_mem E a _ := (c.mem_range_iff_generated _).1 ⟨_, rfl⟩
  prod E Z a b y y' hE hDataZ hy hy' := by
    obtain ⟨x, hx, rfl⟩ := c.generated_fixed_iff_exists_lift.1 hy
    obtain ⟨x', hx', rfl⟩ := c.generated_fixed_iff_exists_lift.1 hy'
    rw [pushforward_frame_apply, pushforward_frame_apply, ← c.pushforward_add, ← c.pushforward_add,
        c.isometry_pushforward.dist_eq, c.isometry_pushforward.dist_eq,
      c.isometry_pushforward.dist_eq, h.prod E Z a b x x' hE hDataZ hx hx']
  mean E a hE := by rw [pushforward_frame_apply, (c.measure_first_moment_pushforward _).2, h.mean E a hE]
  tail E a A hE := by
    rw [pushforward_frame_apply, ← c.pushforward_truncate, c.isometry_pushforward.dist_eq, (c.gram_norm_pushforward _ 0).2]
    exact h.tail E a A hE

private def pushforwardBlockData {ζ : GrowthScaleModels.PrimePowerCombination c.W' n} {κ :
    ℝ} {σ : Type} {j : σ → ℕ} {E : σ × Bool → SampleDomain → ZMod (p ^ n)}
    (b : BlockData ζ κ j E) : BlockData (pushforwardFrame c ζ) κ j E where
  Ω := b.Ω
  X := b.X
  φ β := c.φ.comp (b.φ β)
  preservesDim β := (b.preservesDim β).comp c.size2
  pairing_eq_zero_of_distinct_tame_blocks β β' N N' ne hN hN' := by
    rw [map_filtration_core_comp c (b.preservesDim β), map_filtration_core_comp c (b.preservesDim β'), (c.gram_norm_pushforward _ _).1,
        b.pairing_eq_zero_of_distinct_tame_blocks β β' N N' ne hN hN']
  shiftValue β y i hi := by rw [map_filtration_core_comp c (b.preservesDim β), b.shiftValue β y i hi, pushforward_frame_apply]
  unitValue β i hi := by rw [map_filtration_core_comp c (b.preservesDim β), b.unitValue β i hi, pushforward_frame_apply]

theorem IsAdmissibleZeta.pushforward {ζ : GrowthScaleModels.PrimePowerCombination c.W' n} {κ :
    ℝ} (h : IsAdmissibleZeta ζ κ) : IsAdmissibleZeta (pushforwardFrame c ζ) κ where
  pos := h.pos
  zeta := let ⟨κ₁, l, z⟩ := h.zeta; ⟨κ₁, l, frame_laws_pushforward c z⟩
  normal E a hE := (gaussian_map_filtration_iff c.φ (c.size2 Unit)).2 (h.normal E a hE)
  blocks j E hj hE := (h.blocks j E hj hE).map (pushforwardBlockData c)

end AuxiliaryTheory.CoordinateModels
