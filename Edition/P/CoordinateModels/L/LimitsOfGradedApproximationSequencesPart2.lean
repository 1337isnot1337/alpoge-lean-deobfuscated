/- Reading edition
Takes limits of graded families whose weights converge in logarithmic L², and shows the
limiting level functions inherit Gram identities, invariance, shift relations and
controlled approximation by truncated weight sums.
-/

module
public import P.CoordinateModels.G.GradedFamiliesOfLevelFunctionsPart2
import P.PrimeCoordinates.M.ModularReductionLevelLiftPart2
@[expose] public section
open Filter Topology
open scoped NNReal
noncomputable section
namespace AuxiliaryTheory.CoordinateModels.WindowConstruction
open MetricCone PrimeCoordinates
variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} {n j j' : ℕ}
structure GradedApproximationSequence (D : WeightedSupportSystem W) (γ : ℝ → ℝ≥0) where
  δ : ℕ → ℝ → ℝ≥0
  X : ℕ → ∀ j, LevelFunction W j
  hScaledBound8 : 7 ≤ p
  weight3 : isAdmissibleWeight p γ
  weightedColumnBlocks : ∀ k, StructuralData D (δ k) (X k)
  lim : Tendsto (fun k => logDistSq p γ (δ k)) atTop (𝓝 0)
variable {D : WeightedSupportSystem W} {γ γ' : ℝ → ℝ≥0}
def GradedApproximationSequence.Z (A : GradedApproximationSequence D γ) (j : ℕ) : LevelFunction W j := fun E => limUnder atTop fun k => A.X k j E
theorem controlled_approx_of_tendsto {Ξ a b : W.M.F} {x y : ℕ → W.M.F} (hx : Tendsto x atTop (𝓝 a))
    (hy : Tendsto y atTop (𝓝 b)) (h : ∀ k, ControlledApprox Ξ (x k) (y k)) : ControlledApprox Ξ a b := by
  have lim : Tendsto (fun k => dist a (x k) + dist (y k) b) atTop (𝓝 0) := by
    simpa using ((tendsto_const_nhds (x := a)).dist hx).add (hy.dist (tendsto_const_nhds (x := b)))
  simp only [ControlledApprox] at h ⊢
  refine le_antisymm (ge_of_tendsto' lim fun k => ?_) (asymptotic_dist_nonneg _ _ _)
  linarith [h k, asymptotic_dist_triangle Ξ a (x k) b, asymptotic_dist_triangle Ξ (x k) (y k) b, asymptotic_dist_le_dist Ξ a (x k),
    asymptotic_dist_le_dist Ξ (y k) b]
section Cone
variable {Y : Type} [MetricSpace Y] [MetricCone Y] [CompleteCATZeroSpace Y] {a b : Y} {x y : ℕ → Y}
omit [CompleteCATZeroSpace Y] in
theorem tendsto_scaled_inner (hx : Tendsto x atTop (𝓝 a)) (hy : Tendsto y atTop (𝓝 b)) :
    Tendsto (fun k => pairing2 (x k) (y k)) atTop (𝓝 (pairing2 a b)) :=
  ((((hx.dist tendsto_const_nhds).pow 2).add ((hy.dist tendsto_const_nhds).pow 2)).sub
    ((hx.dist hy).pow 2)).div_const 2
theorem tendsto_translated_box_error_zero (hx : Tendsto x atTop (𝓝 a)) (hy : Tendsto y atTop (𝓝 b)) :
    Tendsto (fun k => x k ⊞₂ y k) atTop (𝓝 (a ⊞₂ b)) :=
  tendsto_iff_dist_tendsto_zero.2 <| squeeze_zero (fun _ => dist_nonneg) (fun _ => dist_box_eq_of_compatible _ _ _ _)
    (by simpa using (tendsto_iff_dist_tendsto_zero.1 hx).add (tendsto_iff_dist_tendsto_zero.1 hy))
end Cone
variable [W.IsDense]
variable (D) in
theorem nonempty_graded_approximation (hp : 7 ≤ p) (h : isWindowWeight p γ) : Nonempty (GradedApproximationSequence D γ) := by
  choose δ X F lt using fun k : ℕ => exists_graded_family_approx D hp h (Nat.one_div_pos_of_nat (n := k))
  refine ⟨⟨δ, X, hp, h.1, F, ?_⟩⟩
  exact squeeze_zero (fun _ => MeasureTheory.integral_nonneg fun _ => sq_nonneg _)
    (fun k => (lt k).le) tendsto_one_div_add_atTop_nhds_zero_nat
theorem dist_low_eq_of_additivity (hp : 7 ≤ p) {E : SampleDomain → ZMod (p ^ n)} (hE : Uniform2 E) (h : isAdmissibleWeight p γ)
    (h' : isAdmissibleWeight p γ') (hj : j ≤ n) :
    dist (low D n γ j E) (low D n γ' j E) ^ 2 = j * logDistSq p γ γ' := by
  rw [dist_sq_eq_norm_sq_sub_inner, ← inner_self, ← inner_self, gram_image_translated_image hp hE h h hj, gram_image_translated_image hp hE h' h' hj,
    gram_image_translated_image hp hE h h' hj, logDistSq_eq h h', min_self]
  ring
namespace GradedApproximationSequence
variable (A : GradedApproximationSequence D γ) {E : SampleDomain → ZMod (p ^ n)}
theorem tendsto_low (hj : j ≤ n) (hE : Uniform2 E) :
    Tendsto (fun k => low D n (A.δ k) j E) atTop (𝓝 (low D n γ j E)) := by
  rw [tendsto_iff_dist_tendsto_zero]
  have e : ∀ k, dist (low D n (A.δ k) j E) (low D n γ j E) = Real.sqrt (j * logDistSq p γ (A.δ k)) :=
    fun k => by
      rw [dist_comm, ← dist_low_eq_of_additivity (D := D) A.hScaledBound8 hE A.weight3 (A.weightedColumnBlocks k).weight3 hj, Real.sqrt_sq dist_nonneg]
  simp only [e]
  simpa using (A.lim.const_mul (j : ℝ)).sqrt
theorem tendsto_level_function {E : SampleDomain → ZMod (p ^ j)} (hE : Uniform2 E) :
    Tendsto (fun k => A.X k j E) atTop (𝓝 (A.Z j E)) := by
  refine tendsto_nhds_limUnder (cauchySeq_tendsto_of_complete ?_)
  have d : ∀ k k', dist (A.X k j E) (A.X k' j E) =
      dist (low D j (A.δ k) j E) (low D j (A.δ k') j E) := fun k k' => by
    have e := (A.weightedColumnBlocks k).dist_eq2 A.hScaledBound8 (A.weightedColumnBlocks k') le_rfl hE
    rwa [up_self, up_self] at e
  have c := (A.tendsto_low le_rfl hE).cauchySeq
  rw [Metric.cauchySeq_iff] at c ⊢
  simpa only [d] using c
theorem tendsto_lifted_level_function (hj : j ≤ n) (hE : Uniform2 E) :
    Tendsto (fun k => (A.X k j).up n E) atTop (𝓝 ((A.Z j).up n E)) :=
  A.tendsto_level_function (hE.comp (balanced_reduce hj))
theorem approx_pull (hj : j ≤ n) (hE : Uniform2 E) : ControlledApprox (prefixPartitionSum W n E) ((A.Z j).up n E) (low D n γ j E) :=
  controlled_approx_of_tendsto (A.tendsto_lifted_level_function hj hE) (A.tendsto_low hj hE) fun k => (A.weightedColumnBlocks k).controlled_approx_of_same_point A.hScaledBound8 hj hE
theorem controlled_approx_of_same_point {E : SampleDomain → ZMod (p ^ j)} (hE : Uniform2 E) :
    ControlledApprox (prefixPartitionSum W j E) (A.Z j E) (weighted_digit_sum_mem D j (fun _ => γ) E) := by
  have h := A.approx_pull le_rfl hE
  rwa [up_self, low,
    DigitCombination.weighted_digit_sum_congr (γ' := fun _ => γ) (fun i hi => by simp [initialDigitWeights, hi]) E] at h
theorem blockMinGram (A' : GradedApproximationSequence D γ') (hj : j ≤ n) (hj' : j' ≤ n) (hE : Uniform2 E) :
    pairing2 ((A.Z j).up n E) ((A'.Z j').up n E) = (min j j' : ℕ) * logInner p γ γ' := by
  rw [← gram_image_translated_image (D := D) A.hScaledBound8 hE A.weight3 A'.weight3 hj]
  exact tendsto_nhds_unique (tendsto_scaled_inner (A.tendsto_lifted_level_function hj hE) (A'.tendsto_lifted_level_function hj' hE)) <|
    (tendsto_scaled_inner (A.tendsto_low hj hE) (A'.tendsto_low hj' hE)).congr fun k =>
    ((A.weightedColumnBlocks k).inner_eq_integral_mul A.hScaledBound8 (A'.weightedColumnBlocks k) hj hj' hE).symm
theorem mass2 {E : SampleDomain → ZMod (p ^ j)} (hE : Uniform2 E) : pairing2 (partitionValue W E) (A.Z j E) = j * logIntegral p γ := by
  rw [← gram_partition_low (D := D) A.hScaledBound8 hE A.weight3 le_rfl]
  refine tendsto_nhds_unique (tendsto_scaled_inner tendsto_const_nhds (A.tendsto_level_function hE)) ?_
  refine (tendsto_scaled_inner tendsto_const_nhds (A.tendsto_low le_rfl hE)).congr fun k => ?_
  have e := (A.weightedColumnBlocks k).mass2 A.hScaledBound8 le_rfl hE
  rw [up_self] at e
  exact e.symm
theorem topPath {E : SampleDomain → ZMod (p ^ 0)} (hE : Uniform2 E) : A.Z 0 E = 0 := by
  have h := A.blockMinGram A (j := 0) (j' := 0) le_rfl le_rfl hE
  rw [up_self, inner_self] at h
  simpa [norm2] using h
theorem symmetric2 (j : ℕ) : EquivariantPolarFamily (A.Z j) where
  eqv g E hE := tendsto_nhds_unique
    (((isometry_smul W.M.F g).continuous.tendsto _).comp (A.tendsto_level_function hE))
    ((A.tendsto_level_function (hE.rename2 g)).congr fun k => ((A.weightedColumnBlocks k).eqv j g E hE).symm)
  outputNode _ hE := in_fixed_polar_of_controlled_digit_sum A.hScaledBound8 hE (fun _ => A.weight3) (A.controlled_approx_of_same_point hE)
omit [W.IsDense] in
theorem scaleParameter (β : (ZMod (p ^ j))ˣ) {E : SampleDomain → ZMod (p ^ j)} (hE : Uniform2 E) :
    A.Z j (fun ω => β * E ω) = A.Z j E :=
  congrArg (limUnder atTop) (funext fun k => (A.weightedColumnBlocks k).unit j β E hE)
theorem shift2 (i : Fin 2) (hj : j ≤ n) (hj' : j' ≤ n) (hi : j ≤ j' + i) :
    DigitCombination.TaggedSlotIndex ((p : ZMod (p ^ n)) ^ (i : ℕ)) ((A.Z j).up n) ((A.Z j').up n) := fun E E' hE => by
  obtain ⟨h₁, h₂, -⟩ := nondegenerate_pair_iff.1 hE
  have h₃ := (nondegenerate_pair_iff.1 (DigitCombination.nondegenerate_shear2 hE ((p : ZMod (p ^ n)) ^ (i : ℕ)))).1
  exact tendsto_nhds_unique (tendsto_translated_box_error_zero (A.tendsto_lifted_level_function hj h₃) (A.tendsto_lifted_level_function hj' h₂))
    ((tendsto_translated_box_error_zero (A.tendsto_lifted_level_function hj h₁) (A.tendsto_lifted_level_function hj' h₂)).congr fun k =>
      ((A.weightedColumnBlocks k).sh n j j' i hj hj' hi E E' hE).symm)
theorem limit_eq_of_graded_family {X : ∀ j, LevelFunction W j} (F : StructuralData D γ X) {E : SampleDomain → ZMod (p ^ j)} (hE : Uniform2 E) :
    A.Z j E = X j E := by
  refine tendsto_nhds_unique (A.tendsto_level_function hE) <| tendsto_iff_dist_tendsto_zero.2 <|
    (tendsto_iff_dist_tendsto_zero.1 (A.tendsto_low le_rfl hE)).congr fun k => ?_
  have e := (A.weightedColumnBlocks k).dist_eq2 A.hScaledBound8 F le_rfl hE
  rw [up_self, up_self] at e
  exact e.symm
end GradedApproximationSequence
end AuxiliaryTheory.CoordinateModels.WindowConstruction
