/- Reading edition
Builds ultraproducts of dimension-theory models along an ultrafilter, with a class map on
subobjects and a limit map on flat-at-ultrafilter sequences. It shows limits respect box
sums, scaling, inner products, distances, group actions and maps.
-/

module

public import P.PrimeCoordinates.S.SwapSymmetricSequencesAndTheirCenters
public import P.PrimeCoordinates.F.FinitaryGLOnFiniteSequences
import P.Auxiliary.U.UniformApproximabilityAlongUltrafilter
import P.Auxiliary.O.OppositeFiltrationsAndCellSplits
import P.Auxiliary.B.BoundedStepProfilesAndIntegrals

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates
open MetricCone CompleteCATZeroSpace

variable {K : Type} [Field K] {G : Type} [Group G]
def IsFlatAt {I : Type} (𝒰 : Ultrafilter I) {N : I → FiniteRankModel.{0} K} (x : ∀ i, (N i).F) : Prop :=
  ∀ ε > 0, ∃ A, ∀ᶠ i in (𝒰 : Filter I), dist (x i) ((x i).truncate2 A) ≤ ε
structure DimensionUltraproduct {I : Type} (𝒰 : Ultrafilter I) (N : I → FiniteRankModel.{0} K) (Ω : FiniteRankModel.{0} K) where
  cls : ∀ (ι : Type) [Fintype ι], (∀ i, (N i).Sub ι) → Ω.Sub ι
  surj : ∀ ι [Fintype ι], Function.Surjective (cls ι)
  class_inf : ∀ ι [Fintype ι] S T, cls ι (fun i => S i ⊓ T i) = cls ι S ⊓ cls ι T
  class_sup : ∀ ι [Fintype ι] S T, cls ι (fun i => S i ⊔ T i) = cls ι S ⊔ cls ι T
  class_map : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι K) S,
    cls κ (fun i => (S i).map t) = (cls ι S).map t
  class_comap : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι K) S,
    cls ι (fun i => (S i).comap2 t) = (cls κ S).comap2 t
  class_top : ∀ ι [Fintype ι], cls ι (fun _ => ⊤) = ⊤
  measure_class_eq_ultralimit : ∀ ι [Fintype ι] S, FiniteRankModel.size2 (cls ι S) = exists_ultrafilter_limit 𝒰 fun i => FiniteRankModel.size2 (S i)
  lim : (∀ i, (N i).F) → Ω.F
  ultraproduct_step : ∀ x, IsFlatAt 𝒰 x → ∀ t, (lim x).step t = ⨅ s ∈ Set.Iio t, cls Unit fun i => (x i).step s
variable {I : Type} {𝒰 : Ultrafilter I} {N N' : I → FiniteRankModel.{0} K} {M Ω Ω' : FiniteRankModel.{0} K}
private theorem exists_extension {ι : Type} [Fintype ι] (s : Set I) (f : ∀ i ∈ s, (N i).Sub ι) :
    ∃ F : ∀ i, (N i).Sub ι, ∀ i (hi : i ∈ s), F i = f i hi := by
  classical exact ⟨fun i => if hi : i ∈ s then f i hi else ⊤, fun i hi => dite_eq_left hi⟩
theorem exists_dimension_ultraproduct (𝒰 : Ultrafilter I) (N : I → FiniteRankModel.{0} K) (h : ∀ i, (N i).mass2 = 1) :
    ∃ Ω, Nonempty (DimensionUltraproduct 𝒰 N Ω) := by
  obtain ⟨Ω, ⟨V⟩⟩ := FiniteRankModel.exists_ultraproduct_of_bdd 𝒰 N 1 fun i => (h i).le
  exact ⟨Ω, ⟨⟨fun ι _ => V.weightLevelSet, fun ι _ => V.quotient_map_surjective, fun ι _ => V.class_inf,
    fun ι _ => V.class_sup, V.class_map, V.class_comap, fun ι _ => V.class_top, fun ι _ => V.measure_class_eq_ultralimit, V.ultralimitFiltration,
    fun _ hx => (V.ultraLimitSub Unit).ultraproduct_step hx⟩⟩⟩
namespace DimensionUltraproduct
variable (U : DimensionUltraproduct 𝒰 N Ω) (h : ∀ i, (N i).mass2 = 1)
theorem class_bot (ι : Type) [Fintype ι] : U.cls ι (fun _ => ⊥) = ⊥ := by
  simpa using U.class_map (0 : Matrix ι ι K) fun _ => ⊤
private theorem exists_class_hom : ∃ φ : (SubmoduleModel.stack fun i => (N i).toSubmoduleModel).Hom Ω.toSubmoduleModel,
    ∀ ι [Fintype ι] S, φ.app ι (SubmoduleModel.piSub S) = U.cls ι S := by
  refine ⟨⟨fun ι _ => ⟨⟨⟨fun A => U.cls ι (SubmoduleModel.piComponent A), fun A B => ?_⟩, fun A B => ?_⟩, ?_, ?_⟩,
    fun t A => ?_, fun t A => ?_⟩, fun ι _ S => congrArg _ (SubmoduleModel.piComponent_piSub S)⟩
  all_goals
    try obtain ⟨S, rfl⟩ := SubmoduleModel.piSub_bijective.2 A
    try obtain ⟨T, rfl⟩ := SubmoduleModel.piSub_bijective.2 B
  · simp only [← SubmoduleModel.piSub_sup, SubmoduleModel.piComponent_piSub]; exact U.class_sup ι S T
  · simp only [← SubmoduleModel.piSub_inf, SubmoduleModel.piComponent_piSub]; exact U.class_inf ι S T
  · simp only [← SubmoduleModel.piSub_top, SubmoduleModel.piComponent_piSub]; exact U.class_top ι
  · simp only [← SubmoduleModel.piSub_bot, SubmoduleModel.piComponent_piSub]; exact U.class_bot ι
  · show U.cls _ (SubmoduleModel.piComponent _) = (U.cls _ (SubmoduleModel.piComponent _)).map t
    simpa only [← SubmoduleModel.piSub_map, SubmoduleModel.piComponent_piSub] using U.class_map t S
  · show U.cls _ (SubmoduleModel.piComponent _) = (U.cls _ (SubmoduleModel.piComponent _)).comap2 t
    simpa only [← SubmoduleModel.piSub_comap, SubmoduleModel.piComponent_piSub] using U.class_comap t S
include h in
theorem exists_compatible_ultralimit : ∃ V : FiniteRankModel.UltraLimit 𝒰 N Ω, (∀ ι [Fintype ι] S, V.weightLevelSet S = U.cls ι S) ∧
    ∀ x, IsFlatAt 𝒰 x → V.ultralimitFiltration x = U.lim x := by
  obtain ⟨φ, hφ⟩ := U.exists_class_hom
  refine ⟨⟨φ, fun ι _ B => ?_, fun ι _ S A hA => ?_, 1, .of_forall fun i => (h i).le⟩, hφ,
    fun x hx => ?_⟩
  · obtain ⟨S, rfl⟩ := U.surj ι B
    exact ⟨_, hφ ι S⟩
  · obtain rfl : A = SubmoduleModel.piSub S := SubmoduleModel.Sub.ext fun x => (hA x).trans SubmoduleModel.mem_piSub.symm
    rw [hφ]; exact U.measure_class_eq_ultralimit ι S
  · refine Filtration2.ext (funext fun t => ?_)
    rw [CompleteValuedLattice.UltraLimit.ultraproduct_step _ hx, U.ultraproduct_step x hx]
    simp only [FiniteRankModel.UltraLimit.lattice_ultraproduct_class, FiniteRankModel.UltraLimit.weightLevelSet, hφ]
include U h
theorem mass2 : Ω.mass2 = 1 :=
  let ⟨V, _⟩ := U.exists_compatible_ultralimit h
  tendsto_nhds_unique V.tendsto_mass (by simp only [h]; exact tendsto_const_nhds)
theorem tendsto_scaled_inner {x y} (hx : IsFlatAt 𝒰 x) (hy : IsFlatAt 𝒰 y) :
    Tendsto (fun i => pairing2 (x i) (y i)) 𝒰 (𝓝 (pairing2 (U.lim x) (U.lim y))) := by
  obtain ⟨V, -, hV⟩ := U.exists_compatible_ultralimit h
  rw [← hV x hx, ← hV y hy]; exact CompleteValuedLattice.UltraLimit.tendsto_scaled_inner _ hx hy
theorem tendsto_dist_ultraproduct {x y} (hx : IsFlatAt 𝒰 x) (hy : IsFlatAt 𝒰 y) :
    Tendsto (fun i => dist (x i) (y i)) 𝒰 (𝓝 (dist (U.lim x) (U.lim y))) := by
  obtain ⟨V, -, hV⟩ := U.exists_compatible_ultralimit h
  rw [← hV x hx, ← hV y hy]; exact CompleteValuedLattice.UltraLimit.tendsto_dist_ultraproduct _ hx hy
theorem tendsto_degree_ultraproduct {x} (hx : IsFlatAt 𝒰 x) : Tendsto (fun i => (x i).mean2) 𝒰 (𝓝 (U.lim x).mean2) := by
  obtain ⟨V, -, hV⟩ := U.exists_compatible_ultralimit h
  rw [← hV x hx]; exact CompleteValuedLattice.UltraLimit.tendsto_degree_ultraproduct _ hx
theorem ultraproduct_boxplus {x y} (hx : IsFlatAt 𝒰 x) (hy : IsFlatAt 𝒰 y) :
    U.lim (fun i => x i ⊞₂ y i) = U.lim x ⊞₂ U.lim y := by
  obtain ⟨V, -, hV⟩ := U.exists_compatible_ultralimit h
  obtain ⟨hb, e⟩ := (V.ultraLimitSub Unit).ultraproduct_boxplus hx hy
  rw [← hV x hx, ← hV y hy, ← hV _ hb]; exact e
theorem ultraproduct_smul (t : ℝ≥0) {x} (hx : IsFlatAt 𝒰 x) : U.lim (fun i => t • x i) = t • U.lim x := by
  obtain ⟨V, -, hV⟩ := U.exists_compatible_ultralimit h
  obtain ⟨hs, e⟩ := (V.ultraLimitSub Unit).ultraproduct_smul hx (tendsto_const_nhds (x := t))
  rw [← hV x hx, ← hV _ hs]; exact e
theorem ultraproduct_truncate (A : ℝ≥0) {x} (hx : IsFlatAt 𝒰 x) :
    U.lim (fun i => (x i).truncate2 A) = (U.lim x).truncate2 A := by
  obtain ⟨V, -, hV⟩ := U.exists_compatible_ultralimit h
  have hc : IsFlatAt 𝒰 fun i => (x i).truncate2 A :=
    Ultralimit3.uniformlyApproximableAlong.of_bounded (.of_forall fun i => Filtration2.truncate_supportedIn _ A)
  rw [← hV x hx, ← hV _ hc]; exact CompleteValuedLattice.UltraLimit.ultraproduct_truncate _ hx A
private theorem flat_and_lim_running_mean {x : ℕ → ∀ i, (N i).F} (hx : ∀ n, IsFlatAt 𝒰 (x n)) (n : ℕ) :
    IsFlatAt 𝒰 (fun i => runningMean (fun k => x k i) n) ∧
      U.lim (fun i => runningMean (fun k => x k i) n) = runningMean (fun k => U.lim (x k)) n := by
  obtain ⟨V, -, -⟩ := U.exists_compatible_ultralimit h
  have hSmulFlat (c : ℝ≥0) {y : ∀ i, (N i).F} (hy : IsFlatAt 𝒰 y) : IsFlatAt 𝒰 fun i => c • y i :=
    ((V.ultraLimitSub Unit).ultraproduct_smul hy tendsto_const_nhds).1
  induction n with
  | zero => exact ⟨hx 0, rfl⟩
  | succ n ih =>
    have ht : 1 / ((n : ℝ) + 2) ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨by positivity, div_le_one_of_le₀ (by linarith [n.cast_nonneg (α := ℝ)]) (by positivity)⟩
    simp only [runningMean, geodesic_eq_smul_box _ _ ht]
    have ha := hSmulFlat (1 - 1 / ((n : ℝ) + 2)).toNNReal ih.1
    have hb := hSmulFlat (1 / ((n : ℝ) + 2)).toNNReal (hx (n + 1))
    refine ⟨((V.ultraLimitSub Unit).ultraproduct_boxplus ha hb).1, ?_⟩
    rw [U.ultraproduct_boxplus h ha hb, U.ultraproduct_smul h _ ih.1, U.ultraproduct_smul h _ (hx _), ih.2]
theorem flat_and_lim_exchangeable_mean {x : ℕ → ∀ i, (N i).F} (hx : IsFlatAt 𝒰 (x 0)) (he : ∀ i, IsSwapSymmetric fun n => x n i)
    (hl : ∀ n i, (x n i).extendedGroupLaw = (x 0 i).extendedGroupLaw) (hOneLeE4 : IsSwapSymmetric fun n => U.lim (x n)) :
    IsFlatAt 𝒰 (fun i => vertexProduct fun n => x n i) ∧
      U.lim (fun i => vertexProduct fun n => x n i) = vertexProduct fun n => U.lim (x n) := by
  obtain ⟨V, -, -⟩ := U.exists_compatible_ultralimit h
  have hxn n : IsFlatAt 𝒰 (x n) := Filtration2.uniformlyApproximableAlong.of_eventually_measure_eq hx (.of_forall (hl n))
  obtain ⟨B, hB⟩ : ∃ B, ∀ᶠ i in (𝒰 : Filter I), norm2 (x 0 i) ^ 2 < B :=
    ⟨_, (((V.ultraLimitSub Unit).tendsto_scaled_norm hx).pow 2).eventually (gt_mem_nhds (lt_add_one _))⟩
  have hEventuallyDistLe n : ∀ᶠ i in (𝒰 : Filter I),
      dist (vertexProduct fun k => x k i) (runningMean (fun k => x k i) n) ≤ √(B / (n + 1)) :=
    hB.mono fun i hi => by
    rw [dist_comm]
    refine (le_abs_self _).trans (Real.abs_le_sqrt (((he i).dist_inductive_mean_sq_le n).trans ?_))
    gcongr
    exact (((he i).dist_limit_sq_eq_norm_sq_sub 0).trans_le (sub_le_self _ (sq_nonneg _))).trans hi.le
  have hr : Tendsto (fun n : ℕ => √(B / (n + 1))) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul B).sqrt
  have hT : IsFlatAt 𝒰 fun i => vertexProduct fun k => x k i := Filtration2.uniformlyApproximableAlong.of_uniform_approx fun ε hε => by
    obtain ⟨n, hn⟩ := (hr.eventually (ge_mem_nhds hε)).exists
    exact ⟨_, (U.flat_and_lim_running_mean h hxn n).1, (hEventuallyDistLe n).mono fun i hi => hi.trans hn⟩
  refine ⟨hT, tendsto_nhds_unique (tendsto_iff_dist_tendsto_zero.2
    (squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) hr)) hOneLeE4.tendsto_average⟩
  rw [← (U.flat_and_lim_running_mean h hxn n).2, dist_comm]
  exact le_of_tendsto (U.tendsto_dist_ultraproduct h hT (U.flat_and_lim_running_mean h hxn n).1) (hEventuallyDistLe n)
theorem exists_lifted_group_action (Γ : I → Subgroup G) (hΓ : ∀ g, ∀ᶠ i in (𝒰 : Filter I), g ∈ Γ i)
    (b : ∀ i, GroupAction2 (Γ i) (N i)) :
    ∃ a : GroupAction2 G Ω, ∀ g ι [Fintype ι] (S T : ∀ i, (N i).Sub ι),
      (∀ᶠ i in (𝒰 : Filter I), ∃ hg : g ∈ Γ i, T i = ((b i).hom ⟨g, hg⟩).app ι (S i)) →
      U.cls ι T = (a.hom g).app ι (U.cls ι S) := by
  classical
  obtain ⟨V, hV, -⟩ := U.exists_compatible_ultralimit h
  obtain ⟨B, hB⟩ := V.exists_lifted_group_action fun i => (⟨(b i).toGroupAction2, (b i).size2⟩ : FiniteRankModel.GroupAction2 (Γ i) (N i))
  let π : G → ∀ i, Γ i := fun g i => if hg : g ∈ Γ i then ⟨g, hg⟩ else 1
  have hπ : ∀ g, ∀ᶠ i in (𝒰 : Filter I), ∃ hg : g ∈ Γ i, π g i = ⟨g, hg⟩ :=
    fun g => (hΓ g).mono fun i hg => ⟨hg, dite_eq_left hg⟩
  refine ⟨⟨⟨fun g => B.hom (π g), fun ι _ A => ?_, fun g g' ι _ A => ?_⟩, fun g => B.size2 (π g)⟩,
    fun g ι _ S T hT => ?_⟩
  · rw [show π 1 = 1 from funext fun i => dite_eq_left (Γ i).one_mem]; exact B.one ι A
  · obtain ⟨S, rfl⟩ := V.quotient_map_surjective A
    simp only [hB]
    exact V.class_eq_of_eventually_eq (((hπ g).and (hπ g')).mono fun i ⟨⟨hg, e⟩, hg', e'⟩ => by
      rw [e, e', show π (g * g') i = ⟨g, hg⟩ * ⟨g', hg'⟩ from dite_eq_left ((Γ i).mul_mem hg hg')]
      exact (b i).mul _ _ ι _)
  · rw [← hV, ← hV]; show V.weightLevelSet T = (B.hom (π g)).app ι (V.weightLevelSet S); rw [hB]
    exact V.class_eq_of_eventually_eq ((hT.and (hπ g)).mono fun i ⟨⟨hg, e⟩, hg', e'⟩ => by rw [e, e'])
theorem exists_pushforward (s : Set I) (hs : s ∈ 𝒰) (d : ∀ i ∈ s, FiniteRankModel.DimensionPreservingMap M (N i)) :
    ∃ D : FiniteRankModel.DimensionPreservingMap M Ω, (∀ ι [Fintype ι] (S : M.Sub ι) (T : ∀ i, (N i).Sub ι),
        (∀ i (hi : i ∈ s), T i = (d i hi).inducedMap ι S) → D.inducedMap ι S = U.cls ι T) ∧
      ∀ (x : M.F) (y : ∀ i, (N i).F), (∀ i (hi : i ∈ s), y i = (d i hi).toFiltration3 x) →
        IsFlatAt 𝒰 y ∧ D.toFiltration3 x = U.lim y := by
  obtain ⟨V, hV, hl⟩ := U.exists_compatible_ultralimit h
  choose F hF using fun (ι : Type) (_ : Fintype ι) (A : M.Sub ι) =>
    exists_extension s fun i hi => (d i hi).inducedMap ι A
  have ev : ∀ {ι : Type} [Fintype ι] {X Y : ∀ i, (N i).Sub ι}, (∀ i ∈ s, X i = Y i) →
      V.weightLevelSet X = V.weightLevelSet Y := fun e => V.class_eq_of_eventually_eq (Filter.mem_of_superset hs e)
  have le : ∀ {ι : Type} [Fintype ι] {X Y : ∀ i, (N i).Sub ι}, (∀ i ∈ s, X i ≤ Y i) →
      V.weightLevelSet X ≤ V.weightLevelSet Y := fun {_ _ X Y} e =>
    (ev (Y := X ⊓ Y) fun i hi => (inf_eq_left.2 (e i hi)).symm).le.trans (V.weight_level_set_mono inf_le_right)
  let D : FiniteRankModel.DimensionPreservingMap M Ω := ⟨fun ι _ => ⟨fun A => V.weightLevelSet (F ι _ A), fun A B e =>
      le fun i hi => by simpa only [hF _ _ _ _ hi] using ((d i hi).inducedMap ι).mono e⟩,
    fun ι _ A => by
      show FiniteRankModel.size2 (V.weightLevelSet _) = _
      rw [V.measure_class_eq_ultralimit, ultrafilterLimit_congr (g := fun _ => FiniteRankModel.size2 A) (Filter.mem_of_superset hs fun i hi =>
        ((congrArg FiniteRankModel.size2 (hF _ _ _ _ hi)).trans ((d i hi).rank_split_eq ι A) :)), ultrafilterLimit_const],
    fun ι _ => (ev fun i hi => by rw [hF _ _ _ _ hi]; exact (d i hi).graph_subgroup_top_eq ι).trans V.class_top,
    fun t A => by
      show (V.weightLevelSet _).map t ≤ V.weightLevelSet _
      rw [← V.class_map]
      exact le fun i hi => by simpa only [hF _ _ _ _ hi] using (d i hi).map_le t A,
    fun t B => by
      show V.weightLevelSet _ ≤ (V.weightLevelSet _).comap2 t
      rw [← V.class_comap]
      exact le fun i hi => by simpa only [hF _ _ _ _ hi] using (d i hi).le_comap t B,
    fun A B => by
      show V.weightLevelSet _ = (V.weightLevelSet _).blockSum (V.weightLevelSet _)
      rw [← V.class_block_sum]; exact ev fun i hi => by simp only [hF _ _ _ _ hi, (d i hi).split_sum]⟩
  refine ⟨D, fun ι _ S T hT => ?_, fun x y hy => ?_⟩
  · rw [← hV]; exact ev fun i hi => by rw [hF _ _ _ _ hi, hT i hi]
  have ht : IsFlatAt 𝒰 y := Filtration2.uniformlyApproximableAlong.of_eventually_const_measure (μ := x.extendedGroupLaw)
    (Filter.mem_of_superset hs fun i hi => (hy i hi ▸ law_toFiltration _ x :))
  refine ⟨ht, ?_⟩
  rw [← hl y ht]
  refine Filtration2.ext (funext fun a => ?_)
  rw [CompleteValuedLattice.UltraLimit.ultraproduct_step _ ht, (D.toFiltration3 x).left]
  exact iInf_congr fun b => iInf_congr fun _ => ev fun i hi => by rw [hF _ _ _ _ hi, hy i hi]; rfl
theorem exists_hom_preservesDim (s : Set I) (hs : s ∈ 𝒰) (φ : ∀ i ∈ s, M.toSubmoduleModel.Hom (N i).toSubmoduleModel)
    (hφ : ∀ i hi ι [Fintype ι] (S : M.Sub ι), FiniteRankModel.size2 (M := N i) ((φ i hi).app ι S) = FiniteRankModel.size2 S) :
    ∃ Φ : M.toSubmoduleModel.Hom Ω.toSubmoduleModel, ∀ ι [Fintype ι] (S : M.Sub ι),
      FiniteRankModel.size2 (M := Ω) (Φ.app ι S) = FiniteRankModel.size2 S ∧
      ∀ T : ∀ i, (N i).Sub ι, (∀ i (hi : i ∈ s), T i = (φ i hi).app ι S) →
        Φ.app ι S = U.cls ι T := by
  obtain ⟨V, hV, -⟩ := U.exists_compatible_ultralimit h
  choose F hF using fun (ι : Type) (_ : Fintype ι) (A : M.Sub ι) =>
    exists_extension s fun i hi => (φ i hi).app ι A
  have ev : ∀ {ι : Type} [Fintype ι] {X Y : ∀ i, (N i).Sub ι}, (∀ i ∈ s, X i = Y i) →
      U.cls ι X = U.cls ι Y := fun e => by
    rw [← hV, ← hV]; exact V.class_eq_of_eventually_eq (Filter.mem_of_superset hs e)
  refine ⟨⟨fun ι _ => ⟨⟨⟨fun A => U.cls ι (F ι _ A), fun A B => (ev fun i hi => by
      simp only [hF _ _ _ _ hi]; exact map_sup _ A B).trans (U.class_sup ι _ _)⟩,
      fun A B => (ev fun i hi => by
      simp only [hF _ _ _ _ hi]; exact map_inf _ A B).trans (U.class_inf ι _ _)⟩,
      (ev fun i hi => by rw [hF _ _ _ _ hi]; exact map_top _).trans (U.class_top ι),
      (ev fun i hi => by rw [hF _ _ _ _ hi]; exact map_bot _).trans (U.class_bot ι)⟩,
    fun t A => (ev fun i hi => by
      simp only [hF _ _ _ _ hi]; exact (φ i hi).mapComm t A).trans (U.class_map t _),
    fun t A => (ev fun i hi => by
      simp only [hF _ _ _ _ hi]; exact (φ i hi).comapComm t A).trans (U.class_comap t _)⟩,
    fun ι _ S => ⟨(U.measure_class_eq_ultralimit ι _).trans ((ultrafilterLimit_congr (g := fun _ => FiniteRankModel.size2 S)
      (Filter.mem_of_superset hs fun i hi =>
        ((congrArg FiniteRankModel.size2 (hF _ _ _ _ hi)).trans (hφ i hi ι S) :))).trans (ultrafilterLimit_const _)),
      fun T hT => ev fun i hi => by rw [hF _ _ _ _ hi, hT i hi]⟩⟩
private theorem to_filtration_lim_eq_lim (U' : DimensionUltraproduct 𝒰 N' Ω') (d : ∀ i, FiniteRankModel.DimensionPreservingMap (N i) (N' i)) (D : FiniteRankModel.DimensionPreservingMap Ω Ω')
    (hD : ∀ ι [Fintype ι] S, D.inducedMap ι (U.cls ι S) = U'.cls ι fun i => (d i).inducedMap ι (S i))
    {x} (hx : IsFlatAt 𝒰 x) :
    D.toFiltration3 (U.lim x) = U'.lim fun i => (d i).toFiltration3 (x i) := by
  obtain ⟨V, hV, hl⟩ := U.exists_compatible_ultralimit h
  obtain ⟨V', hV', hl'⟩ := U'.exists_compatible_ultralimit fun i => (mass_eq_of_dimensionMap (d i)).trans (h i)
  have hy : IsFlatAt 𝒰 fun i => (d i).toFiltration3 (x i) := Filtration2.uniformlyApproximableAlong.of_eventually_measure_eq hx (.of_forall fun i => law_toFiltration _ _)
  rw [← hl x hx, ← hl' _ hy]
  exact V.map_ultralimitFiltration V' d (fun ι _ S => by rw [hV, hV', hD]) hx
theorem exists_induced_dimension_map (U' : DimensionUltraproduct 𝒰 N' Ω') (d : ∀ i, FiniteRankModel.DimensionPreservingMap (N i) (N' i)) :
    ∃ D : FiniteRankModel.DimensionPreservingMap Ω Ω',
      (∀ ι [Fintype ι] S, D.inducedMap ι (U.cls ι S) = U'.cls ι fun i => (d i).inducedMap ι (S i)) ∧
      ∀ x, IsFlatAt 𝒰 x → D.toFiltration3 (U.lim x) = U'.lim fun i => (d i).toFiltration3 (x i) := by
  obtain ⟨V, hV, -⟩ := U.exists_compatible_ultralimit h
  obtain ⟨V', hV', -⟩ := U'.exists_compatible_ultralimit fun i => (mass_eq_of_dimensionMap (d i)).trans (h i)
  obtain ⟨D, hD⟩ := V.exists_pushforward V' d
  have hD' : ∀ ι [Fintype ι] S, D.inducedMap ι (U.cls ι S) = U'.cls ι fun i => (d i).inducedMap ι (S i) :=
    fun ι _ S => by rw [← hV, ← hV', hD]
  exact ⟨D, hD', fun x hx => U.to_filtration_lim_eq_lim h U' d D hD' hx⟩
end DimensionUltraproduct
theorem IsFlatAt.box {x y : ∀ i, (N i).F} (_h : ∀ i, (N i).mass2 = 1) (hx : IsFlatAt 𝒰 x)
    (hy : IsFlatAt 𝒰 y) :
    IsFlatAt 𝒰 fun i => x i ⊞₂ y i := Ultralimit3.uniformlyApproximableAlong.box hx hy
theorem IsFlatAt.const (x : M.F) : IsFlatAt 𝒰 (N := fun _ => M) fun _ => x :=
  Filtration2.uniformlyApproximableAlong.of_eventually_const_measure (.of_forall fun _ => rfl)
theorem IsFlatAt.of_eventually_measure_eq {x : ∀ i, (N i).F} {y : ∀ i, (N' i).F} (hx : IsFlatAt 𝒰 x)
    (h : ∀ i, (y i).extendedGroupLaw = (x i).extendedGroupLaw) :
    IsFlatAt 𝒰 y := Filtration2.uniformlyApproximableAlong.of_eventually_measure_eq hx (.of_forall h)

structure UltrapowerExtension (𝒰 : Ultrafilter I) (S T : admissibleDefect K G) extends Ext S T where
  U : DimensionUltraproduct 𝒰 (fun _ => S.src.M) T.src.M
  U' : DimensionUltraproduct 𝒰 (fun _ => S.tgt.M) T.tgt.M
  i_eq_const : ∀ ι [Fintype ι] A, i.hom.app ι A = U.cls ι fun _ => A
  clsApp : ∀ ι [Fintype ι] A, i'.hom.app ι A = U'.cls ι fun _ => A
  act : ∀ g ι [Fintype ι] A,
    (T.src.a.hom g).app ι (U.cls ι A) = U.cls ι fun n => (S.src.a.hom g).app ι (A n)
  act' : ∀ g ι [Fintype ι] A,
    (T.tgt.a.hom g).app ι (U'.cls ι A) = U'.cls ι fun n => (S.tgt.a.hom g).app ι (A n)
  inducedMap : ∀ ι [Fintype ι] A, T.d.inducedMap ι (U.cls ι A) = U'.cls ι fun n => S.d.inducedMap ι (A n)
private theorem diagonal_eq_lim_const {O : AdmissibleData K G} {b : GroupAction2 G Ω} (U : DimensionUltraproduct 𝒰 (fun _ => O.M) Ω) (i : EquivariantEmbedding O.a b)
    (hi : ∀ ι [Fintype ι] A, i.hom.app ι A = U.cls ι fun _ => A) (x) :
    i.toFiltration3 x = U.lim fun _ => x := by
  obtain ⟨V, hc, hl⟩ := U.exists_compatible_ultralimit fun _ => O.one
  refine .trans ?_ ((V.induced_eq_graded_filtration (fun _ => (EquivariantEmbedding.refl2 O.a).pushforward2.toDimensionPreservingMap) x).trans
    (hl _ (.const x)))
  exact Filtration2.ext (funext fun _ => (hi Unit _).trans (hc Unit _).symm)
private theorem exists_equivariant_ultrapower (𝒰 : Ultrafilter I) (O : AdmissibleData K G) :
    ∃ (P : AdmissibleData K G) (U : DimensionUltraproduct 𝒰 (fun _ => O.M) P.M) (i : EquivariantEmbedding O.a P.a),
      (∀ ι [Fintype ι] A, i.hom.app ι A = U.cls ι fun _ => A) ∧
      ∀ g ι [Fintype ι] A,
        (P.a.hom g).app ι (U.cls ι A) = U.cls ι fun n => (O.a.hom g).app ι (A n) := by
  obtain ⟨Ω, ⟨U⟩⟩ := exists_dimension_ultraproduct 𝒰 (fun _ => O.M) fun _ => O.one
  obtain ⟨a, ha⟩ := U.exists_lifted_group_action (fun _ => O.one) (fun _ => ⊤)
    (fun _ => .of_forall fun _ => trivial) fun _ => O.a.comp (⊤ : Subgroup G).subtype
  obtain ⟨Φ, hΦ⟩ := U.exists_hom_preservesDim (fun _ => O.one) Set.univ univ_mem (fun _ _ => (EquivariantEmbedding.refl2 O.a).hom)
    fun _ _ _ _ _ => rfl
  have hd : ∀ ι [Fintype ι] A, Φ.app ι A = U.cls ι fun _ => A := fun ι _ A =>
    (hΦ ι A).2 (fun _ => A) fun _ _ => rfl
  exact ⟨⟨Ω, a, U.mass2 fun _ => O.one⟩, U, ⟨Φ, fun ι _ A => (hΦ ι A).1, fun g ι _ A => by
    rw [hd, hd]; exact ha g ι _ _ (.of_forall fun _ => ⟨trivial, rfl⟩)⟩, hd,
    fun g ι _ A => (ha g ι A _ (.of_forall fun _ => ⟨trivial, rfl⟩)).symm⟩
theorem exists_ultrapower_extension (𝒰 : Ultrafilter I) (S : admissibleDefect K G) : ∃ T, Nonempty (UltrapowerExtension 𝒰 S T) := by
  obtain ⟨P, U, i, hi, ha⟩ := exists_equivariant_ultrapower 𝒰 S.src
  obtain ⟨P', U', i', hi', ha'⟩ := exists_equivariant_ultrapower 𝒰 S.tgt
  obtain ⟨D, hD, hl⟩ := U.exists_induced_dimension_map (fun _ => S.src.one) U' fun _ => S.d.toDimensionPreservingMap
  refine ⟨⟨P, P', D, fun g ι _ A => ?_⟩, ⟨⟨i, i', fun x => ?_⟩, U, U', hi, hi', ha, ha', hD⟩⟩
  · obtain ⟨B, rfl⟩ := U.surj ι A
    rw [ha, hD, hD, ha']
    exact congrArg (U'.cls ι) (funext fun n => S.d.hEquivariant g ι (B n))
  · rw [diagonal_eq_lim_const U i hi, diagonal_eq_lim_const U' i' hi']
    exact hl _ (.const x)
namespace UltrapowerExtension
variable {S T : admissibleDefect K G} (E : UltrapowerExtension 𝒰 S T)
theorem source_embedding_eq_lim_const (x) : E.i.toFiltration3 x = E.U.lim fun _ => x :=
  diagonal_eq_lim_const E.U E.i E.i_eq_const x
theorem target_embedding_eq_lim_const (x) : E.i'.toFiltration3 x = E.U'.lim fun _ => x :=
  diagonal_eq_lim_const E.U' E.i' E.clsApp x
theorem action_ultralimitFiltration (g) {x} (hx : IsFlatAt 𝒰 x) :
    T.src.a.toFiltration3 g (E.U.lim x) = E.U.lim fun n => S.src.a.toFiltration3 g (x n) := by
  obtain ⟨V, hc, hl⟩ := E.U.exists_compatible_ultralimit fun _ => S.src.one
  rw [← hl _ hx, ← hl (fun n => S.src.a.toFiltration3 g (x n)) (hx.of_eventually_measure_eq fun n => FiniteRankModel.isoTransfer_preserves_total _ _ (x n))]
  exact V.action_ultralimitFiltration (b := ⟨T.src.a.toGroupAction2, T.src.a.size2⟩) (fun _ => S.src.a.size2 g)
    (fun A => (congrArg _ (hc Unit A)).trans ((E.act g Unit A).trans (hc Unit _).symm)) hx
theorem dimension_map_lim {x} (hx : IsFlatAt 𝒰 x) : T.d.toFiltration3 (E.U.lim x) = E.U'.lim fun n => S.d.toFiltration3 (x n) :=
  E.U.to_filtration_lim_eq_lim (fun _ => S.src.one) E.U' (fun _ => S.d.toDimensionPreservingMap) T.d.toDimensionPreservingMap E.inducedMap hx
end UltrapowerExtension

end AuxiliaryTheory.PrimeCoordinates
