/- Reading edition
Derives normalized identities for models with Gaussian step intersections, proves the
resulting point-model functional is additive and imported, and shows transport-entropy
subgradient bounds pass to limits and stay uniformly bounded.
-/

module

public import P.Auxiliary.M.ModelStructuresAndStepSetsPart2
import P.Auxiliary.G.GaussianFiltrationEmbedding
import P.Auxiliary.I.IntegratedStepDimensionOfSums
import P.Auxiliary.T.TransportEntropyCompactnessPart2
import P.Auxiliary.P.PartitionJoinAtAgreement

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
open MetricCone CompleteCATZeroSpace
set_option warn.classDefReducibility false
set_option linter.unusedSectionVars false
universe u

variable {N : Type} [SizedIndex N] [DecidableEq N]

theorem MetricCone.eq_box_of_dist_double {X : Type*} [MetricSpace X] [MetricCone X] [CompleteCATZeroSpace X] {w x y : X}
    (h₁ : dist w ((2 : ℝ≥0) • x) = dist x y) (h₂ : dist w ((2 : ℝ≥0) • y) = dist x y) :
    w = x ⊞₂ y := by
  have cn := CompleteCATZeroSpace.dist_mid_sq_le ((2 : ℝ≥0) • x) ((2 : ℝ≥0) • y) w
  rw [h₁, h₂, MetricCone.dist_smul_smul] at cn
  have hw : w = CompleteCATZeroSpace.mid ((2 : ℝ≥0) • x) ((2 : ℝ≥0) • y) :=
    dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1
      (le_antisymm (by push_cast at cn; nlinarith [cn]) (sq_nonneg _)))
  rw [hw, mid_eq_half_smul_box, ← smul_box, smul_smul]
  norm_num
theorem GaussianStepIntersections.normalized_model_identities {K : Type} [Field K] {M : FiniteRankModel.{u} K} (hm : M.mass2 = 1)
    {Q : PartitionPath N → Prop} (hQ : ChainClosure Q) {F : PartitionPath N → M.F} (h : GaussianStepIntersections Q F) :
    F PartitionPath.zeroPath = 0 ∧ (∀ x, Q x → (F x).mean2 = 0 ∧ norm2 (F x) = x.norm ∧
      (∀ b, FiniteRankModel.size2 ((F x).step b) = scaledGaussianTail x.norm b) ∧
      ∀ ξ : ℝ≥0, ξ ≠ 0 → F (x.rescaleTime ξ) = ξ • F x) ∧
    ∀ I x x', Q x → Q x' → PartitionPath.ComparableOn I x x' →
      pairing2 (F x) (F x') = PartitionPath.quantileInner I x x' ∧ dist (F x) (F x') = PartitionPath.quantileDist I x x' ∧
      ∀ ϑ, integratedColumnDimension F (PathScheme.pairOfPaths x x' ϑ) = ϑ + gaussianHinge (PartitionPath.quantileDist I x x') ϑ := by
  refine ⟨BoxCover.embed_base_eq_zero h hQ.zero, fun x hx => ?_, fun I x x' hx hx' hc =>
    ⟨BoxCover.inner_eq_integral_mul h hx hx' hc, BoxCover.dist_eq2 h hx hx' hc,
      BoxCover.integratedColumnDimension_pair h hm hx hx' hc⟩⟩
  obtain ⟨I, hI⟩ := hQ.plus hx
  exact ⟨BoxCover.state_comparison_of_same_subset h hx hI, BoxCover.norm_eq2 h hx hI, BoxCover.val_step_embed h hx hI,
    fun ξ hξ => BoxCover.scale_eq_smul h hQ hx hξ⟩
private theorem lift_preserves_chain {I : Finset N} {x : PartitionPath N} (hx : x.IsPosAdapted) (h : x.AdaptedTo I) {ϱ : ℝ}
    (hGammaLe10 : 0 ≤ ϱ) :
    (x.lift ϱ I).IsPosAdapted := by
  refine ⟨⟨I, h.lift hGammaLe10⟩, fun t ht => ?_⟩
  simp only [PartitionPath.lift, ht, ite_true, PartitionPath.joinAt, hx.2 (t - ϱ) (by linarith), bot_sup_eq]
  exact PartitionQuantiles.agreeOn_inf_agreeOff
theorem PointModel.map_lift_eq_box (m : PointModel N) {I : Finset N} {x : PartitionPath N} (hx : x.IsPosAdapted) (h : x.AdaptedTo I)
    (ϱ : ℝ≥0) :
    m.F (x.lift ϱ I) = (ϱ • m.F (PartitionPath.F (agreeOn I))) ⊞₂ m.F x := by
  have yz := (h.compatible_lifts_and_steps le_rfl le_rfl).2.1
  have hRowAux := (h.compatible_lifts_and_steps ϱ.2 le_rfl).1
  rw [h.lift_zero] at yz hRowAux
  exact BoxCover.map_box_of_quantile_inner_add m.normal (lift_preserves_chain hx h ϱ.2) hx (PartitionPath.admissible_F le_rfl) hRowAux
    (h.compatible_lifts_and_steps ϱ.2 le_rfl).2.1 yz fun u hu => PartitionPath.pairing_lift_left h hu ϱ.2
theorem PointModel.rep (m : PointModel N) : DegreeCompatible PartitionPath.IsPosAdapted (integratedColumnDimension m.F) m.M m.F :=
  ⟨m.mass, (GaussianStepIntersections.normalized_model_identities m.mass chainClosure_importedChain m.normal).1, fun _ _ => rfl⟩
private theorem PointModel.eval_move_eq (m : PointModel N) {ρ κ : Type} [Fintype ρ] [Fintype κ]
    (s : PathScheme N ρ κ) (g : Equiv.Perm (Config N)) (hs : ∀ i, (s.x i).IsPosAdapted) (hg : IsLocalRenaming g) :
    integratedColumnDimension m.F (s.mapPaths (PartitionPath.move g)) = integratedColumnDimension m.F s := by
  simp only [integrated_column_dimension_eq_integral, integratedStepDimension, normalizedStepDimension, PathScheme.mapPaths, m.move _ _ _ g hs hg]
private theorem PointModel.eval_add_disjoint_eq (m : PointModel N) {ρ κ : Type} [Fintype ρ] [DecidableEq ρ]
    [Fintype κ] (s : PathScheme N ρ κ) (I I' : Finset N) (x' : PartitionPath N) (hs : s.IsStandard PartitionPath.IsPosAdapted)
    (on : s.AllPathsAdaptedTo I) (hx' : x'.IsPosAdapted) (hOnOther : x'.AdaptedTo I') (hd : Disjoint I I') :
    integratedColumnDimension m.F (s.mapPaths fun x => x.add x') = integratedColumnDimension m.F s := by
  have box := BoxCover.integral_box_independent_common m.mass hs.2 (m.prod.linear_independent_of_cover hd) (SubmoduleModel.closed_generated _)
    (SubmoduleModel.closed_generated _) (fun i a => SubmoduleModel.Generated.gen ⟨s.x i, a, hs.1 i, on i, rfl⟩)
    (fun a => SubmoduleModel.Generated.gen ⟨x', a, hx', hOnOther, rfl⟩) s.β
  simp only [integrated_column_dimension_eq_integral, PathScheme.mapPaths,
    fun i => m.add I I' (s.x i) x' (hs.1 i) hx' (on i) hOnOther hd]
  rw [box, ((GaussianStepIntersections.normalized_model_identities m.mass chainClosure_importedChain m.normal).2.1 x' hx').1, mul_zero, add_zero]
private theorem PointModel.nestedPowerBound_massPath (m : PointModel N) : IsAdmissibleFunctional PartitionPath.IsPosAdapted (integratedColumnDimension m.F) := by
  refine ⟨integrated_column_dimension_sum m.mass _ m.F, fun x β hx => ?_, column_dimension_le_of_factorization m.mass _ m.F,
    column_dimension_sum_le_glue m.mass _ m.F, fun s g hs => m.eval_move_eq s g hs.1, m.eval_add_disjoint_eq,
    column_dimension_add_constant_shift m.mass _ m.F⟩
  simp only [integrated_column_dimension_eq_integral, PathScheme.diagonal, identity_column_integral_eq_sum m.mass, zero_add,
    fun j => ((GaussianStepIntersections.normalized_model_identities m.mass chainClosure_importedChain m.normal).2.1 (x j) (hx j)).1]
theorem PointModel.transform_limit_bound (m : PointModel N) : IsPartitionModel PartitionPath.IsPosAdapted (integratedColumnDimension m.F) m.Δ := by
  have facts := GaussianStepIntersections.normalized_model_identities m.mass chainClosure_importedChain m.normal
  refine ⟨m.nestedPowerBound_massPath, m.transfer_prime_family_laws, fun s i q hq _ _ => column_dimension_scale_column m.mass m.F s i q hq,
    fun s ξ hξ hs => ?_, fun s hs => (convex_on_column_integral_shifts m.mass hs.2 fun i => m.F (s.x i)).congr
      fun β _ => (integrated_column_dimension_eq_integral m.F (s.withShifts β)).symm,
    fun I x x' ϑ hx hx' hc => (facts.2.2 I x x' hx hx' hc).2.2 ϑ⟩
  lift ξ to ℝ≥0 using hξ.le
  have e : ∀ i, m.F ((s.x i).rescaleTime ξ) = ξ • m.F (s.x i) := fun i =>
    (facts.2.1 (s.x i) (hs.1 i)).2.2.2 ξ (NNReal.coe_pos.1 hξ).ne'
  simp only [integrated_column_dimension_eq_integral, PathScheme.rescaleTime, e]
  exact column_integral_smul m.mass hs.2 ξ _ _
theorem exists_support_of_tendsto {I : Type*} (l : Filter I) [l.NeBot] {ρ κ : Type} [Fintype ρ] [Fintype κ]
    (v : Matrix ρ κ ℤ) (β₀ : κ → ℝ) (J : I → (κ → ℝ) → ℝ) (J' : (κ → ℝ) → ℝ) (d : I → ℝ) (d' : ℝ)
    (hIndexJ : ∀ β, Tendsto (fun i => J i β) l (𝓝 (J' β))) (hd : Tendsto d l (𝓝 d'))
    (h : ∀ᶠ i in l, ∀ ε > 0, ∃ sh w, (∀ β, J i β₀ + ∑ k, sh k * (β k - β₀ k) ≤ J i β) ∧
      IsTransport v sh w ∧
      d i ≤ transportEntropy v w + ε) :
    ∃ sh w, (∀ β, J' β₀ + ∑ k, sh k * (β k - β₀ k) ≤ J' β) ∧ IsTransport v sh w ∧ d' ≤ transportEntropy v w := by
  refine BoxCover.exists_transport_of_tendsto (l := l ×ˢ 𝓝[>] 0)
    (fun β => (hIndexJ β).comp tendsto_fst) (hd.comp tendsto_fst)
    (tendsto_snd.mono_right nhdsWithin_le_nhds) ?_
  exact (h.prod_mk self_mem_nhdsWithin).mono fun p hp => hp.1 p.2 hp.2
theorem exists_matrix_value_upper_bound {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ) :
    ∃ C : ℝ, ∀ sh w, IsTransport v sh w → transportEntropy v w ≤ C := by
  obtain ⟨C, hC⟩ :=
    BoxCover.isCompact_unitCube.bddAbove_image (BoxCover.continuous_transportEntropy2 v).continuousOn
  exact ⟨C, fun sh w h => hC ⟨w, BoxCover.mem_of_transport h, rfl⟩⟩
theorem unit_bool_value_le_log_two {sh : Bool → ℝ} {w : Matrix Unit Bool ℝ} (h : IsTransport (fun _ _ => 1) sh w) :
    transportEntropy (fun (_ : Unit) (_ : Bool) => 1) w ≤ Real.log 2 := by
  have hUnitRow := h.row ()
  simp [transportEntropy] at hUnitRow ⊢
  rw [eq_sub_of_add_eq' hUnitRow, ← Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
  exact Real.binEntropy_le_log_two
theorem IsAdmissibleFunctional.sum_upper_bound {Q : PartitionPath N → Prop} {f : Functional N} (h : IsAdmissibleFunctional Q f) {ρ κ : Type}
    [Fintype ρ] [DecidableEq ρ] [Fintype κ] (s : PathScheme N ρ κ) (c : ρ → κ) (hs : s.IsStandard Q)
    (hc : ∀ j j', s.v j' (c j) = if j' = j then 1 else 0) : ∑ j, s.β (c j) ≤ f s := by
  classical
  have hx : ∀ j, Q (s.x (c j)) := fun j => hs.1 (c j)
  have le := h.mono s (PathScheme.diagonal (fun j => s.x (c j)) fun j => s.β (c j)) 1 1
    (Matrix.of fun i j => if i = c j then 1 else 0) hs ⟨hx, fun j => ⟨j, fun _ => Matrix.one_apply⟩⟩
    (Matrix.one_mul 1) (Matrix.one_mul 1) ?_ fun i j hq => ?_
  · rwa [h.diag _ _ hx] at le
  · ext j' j
    simp [PathScheme.diagonal, Matrix.mul_apply, Matrix.one_apply, hc]
  · obtain rfl : i = c j := by by_contra hNonzero; exact hq (by simp [hNonzero])
    exact ⟨rfl, le_rfl⟩
end AuxiliaryTheory
