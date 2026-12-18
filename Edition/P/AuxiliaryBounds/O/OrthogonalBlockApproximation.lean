/- Reading edition
Shows that the projection to the dual cone kills pairings, that disjointly supported
blocks combine with Pythagorean distances, and builds orthogonal approximants for
independent random families.
-/

module
public import P.AuxiliaryBounds.A.AdaptedPathMassDefectOverField
public import P.AuxiliaryBounds.N.NumberFieldBoxSumApproximation
public import P.AuxiliaryBounds.F.FixedProjectionAndPolarDecomposition
public import P.AuxiliaryBounds.S.SupportedLocalFixedDecomposition
public import P.AuxiliaryBounds.P.PrimeReductionAndWeightedBounds
public import P.PrimeCoordinates.A.ApproximateShiftInvarianceOrder
public import P.PrimeCoordinates.B.BoxSumAndControlledApproxCalculus
public import P.ZeroEstimates.D.DisjointInvolutiveSwapsExistence
public import P.AuxiliaryBounds.O.OrthogonalApproximantsInCATZeroCones

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open scoped NNReal BigOperators
namespace ZeroEstimates.Field.Quantitative2
open AuxiliaryTheory MetricCone AuxiliaryTheory.PrimeCoordinates ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace OrthogonalBlocks

theorem generated_mono2 {R : Type} [CommRing R] {M : SubmoduleModel R} {𝒰 𝒱 : Set (M.Sub Unit)} (h𝒰 : 𝒰 ⊆ 𝒱) {ι : Type}
    [Fintype ι] {S : M.Sub ι} (hS : SubmoduleModel.Generated 𝒰 ι S) : SubmoduleModel.Generated 𝒱 ι S := by
  induction hS with
  | gen hU => exact .gen (h𝒰 hU)
  | bot ι => exact .bot ι
  | inf _ _ ih1 ih2 => exact .inf ih1 ih2
  | sup _ _ ih1 ih2 => exact .sup ih1 ih2
  | map t _ ih => exact .map t ih
  | comap t _ ih => exact .comap t ih

theorem exists_support_of_finiteBasic (h : Ext L) {y : h.W.M.F} (hy : h.isFiniteBasic y) : ∃ I : Finset CoordSlot, SupportedOn I y := by
  classical
  let f : h.W.M.Sub Unit → Finset CoordSlot := fun S =>
    if hS : h.W.Generated S then (exists_finite_support_generated (W := h.W) hS).choose else ∅
  refine ⟨hy.1.toFinset.biUnion f, supported_of_steps_in_approx_closure fun t => FiniteRankModel.generated_mem_approxClosure ?_⟩
  have hw : h.W.Generated (y.step t) := hy.2 t
  have hf : SubmoduleModel.Generated (supportedSteps PartitionPath.IsFinitelyAdapted h.W.F (f (y.step t))) Unit (y.step t) := by
    simp only [f, dif_pos hw]; exact (exists_finite_support_generated (W := h.W) hw).choose_spec
  exact generated_mono2 (supported_steps_mono (W := h.W) (Finset.subset_biUnion_of_mem f
    (hy.1.mem_toFinset.mpr ⟨t, rfl⟩))) hf

theorem gram_fixedProj_eq_zero (h : Ext L) {a : h.W.M.F} (ha : InFixedPolar a) (c : h.W.M.F) : pairing2 (fixedProj a) (fixedProj c) = 0 := by
  rw [← h.gram_eq_gram_fixed_proj a (fixedProj c) (h.fixed_proj_properties c c 0 1).1]
  exact (h.fixed_polar_iff_fixed_proj_eq_zero a).1 ha _ (h.fixed_proj_properties c c 0 1).1

theorem dist_box_sum_sq_of_disjoint_support (h : Ext L) {I J : Finset CoordSlot} (hIJ : Disjoint I J) {x x' u u' : h.W.M.F} (hx : SupportedOn I x)
    (hx' : SupportedOn I x') (hu : SupportedOn J u) (hu' : SupportedOn J u') (hN : InFixedPolar x) (hN' : InFixedPolar x') :
    dist (x ⊞₂ u) (x' ⊞₂ u') ^ 2 = dist x x' ^ 2 + dist u u' ^ 2 := by
  have e1 := (h.box_interchange_and_gram_of_disjoint I J hIJ x x u u hx hx hu hu).2.2
  have e2 := (h.box_interchange_and_gram_of_disjoint I J hIJ x' x' u' u' hx' hx' hu' hu').2.2
  have hPairEstimate := (h.box_interchange_and_gram_of_disjoint I J hIJ x x' u u' hx hx' hu hu').2.2
  simp only [gram_fixedProj_eq_zero h hN, gram_fixedProj_eq_zero h hN', add_zero] at e1 e2 hPairEstimate
  rw [dist_sq_eq_norm_sq_sub_inner (x ⊞₂ u), dist_sq_eq_norm_sq_sub_inner x x', dist_sq_eq_norm_sq_sub_inner u u', ← inner_self (x ⊞₂ u), ← inner_self (x' ⊞₂ u'),
    ← inner_self x, ← inner_self x', ← inner_self u, ← inner_self u', e1, e2, hPairEstimate]
  ring

theorem dist_foldr_box_sum_le_sum_dist {X σ : Type} [MetricSpace X] [MetricCone X] [CompleteCATZeroSpace X] (u v : σ → X) (l : List σ) :
    dist ((l.map u).foldr (· ⊞₂ ·) 0) ((l.map v).foldr (· ⊞₂ ·) 0) ≤ (l.map fun k => dist (u k) (v k)).sum := by
  induction l with
  | nil => simp
  | cons j l ih =>
    simp only [List.map_cons, List.foldr_cons, List.sum_cons]
    exact (dist_box_eq_of_compatible _ _ _ _).trans (add_le_add le_rfl ih)

end OrthogonalBlocks

theorem dist_sq_foldr_disjoint_blocks {h : LocalExpansionData L} {σ : Type} [DecidableEq σ] (pairSets : σ → Finset CoordSlot) (y b : σ → h.W.M.F)
    (hy : ∀ k, SupportedOn (pairSets k) (y k)) (hb : ∀ k, SupportedOn (pairSets k) (b k)) (hy0 : ∀ k, InFixedPolar (y k))
    (hNonneg6 : ∀ k, InFixedPolar (b k)) :
    ∀ l : List σ, l.Pairwise (fun a c => Disjoint (pairSets a) (pairSets c)) →
      dist ((l.map y).foldr (· ⊞₂ ·) 0) ((l.map b).foldr (· ⊞₂ ·) 0) ^ 2 =
        (l.map fun k => dist (y k) (b k) ^ 2).sum := by
  intro l
  induction l with
  | nil => intro _; simp
  | cons j l ih =>
    intro hp
    rw [List.pairwise_cons] at hp
    simp only [List.map_cons, List.foldr_cons, List.sum_cons]
    have hjl : Disjoint (pairSets j) (l.toFinset.biUnion pairSets) :=
      (Finset.disjoint_biUnion_right _ _ _).mpr fun k hk => hp.1 k (List.mem_toFinset.mp hk)
    have hon : ∀ u : σ → h.W.M.F, (∀ k, SupportedOn (pairSets k) (u k)) →
        SupportedOn (l.toFinset.biUnion pairSets) ((l.map u).foldr (· ⊞₂ ·) 0) := fun u hu =>
      ZeroEstimates.foldr_midpoint_mem_of_tangentRealization (supported_on_closed_subcone _).1 u l fun k hk =>
        (hu k).mono (Finset.subset_biUnion_of_mem pairSets (List.mem_toFinset.mpr hk))
    rw [← ih hp.2]
    exact OrthogonalBlocks.dist_box_sum_sq_of_disjoint_support h.toExt hjl (hy j) (hb j) (hon y hy) (hon b hb) (hy0 j) (hNonneg6 j)

variable (w : Setup2 L)

theorem exists_orthogonal_approximants {Γ Index11 : Type} [Fintype Γ] [Fintype Index11] (evalMap8 : (SampleDomain → Γ) → w.W.M.F) (hEquivariant4 : Eqv evalMap8)
    (hVanish31 : ∀ X, Uniform2 X → InFixedPolar (evalMap8 X)) {R D ε' δ : ℝ}
    (hy₀ : ∀ X, Uniform2 X → ∃ y₀, w.IsRat y₀ R D ∧ dist y₀ (evalMap8 X) ≤ ε' ∧ norm2 (fixedProj y₀) ≤ δ)
    {N : ℕ} (hN : 1 ≤ N) (inputVars : Fin N → SampleDomain → Γ) (auxVar2 : Fin N → SampleDomain → Index11)
    (hU : Uniform2 fun ω i => (inputVars i ω, auxVar2 i ω))
    (I : Fin N → Finset CoordSlot) (hIn : ∀ i, DependsOn (pair2 (inputVars i) (auxVar2 i)) (I i : Set CoordSlot))
    (hId : Pairwise fun i j => Disjoint (I i) (I j)) :
    ∃ y : Fin N → w.W.M.F, (∀ i, w.IsRat (y i) R D) ∧ (∀ i, dist (y i) (evalMap8 (inputVars i)) ≤ ε') ∧
      (∀ i, norm2 (fixedProj (y i)) ≤ δ) ∧
      dist (coneSum Finset.univ y) (coneSum Finset.univ fun i => evalMap8 (inputVars i)) ≤ √N * ε' + N * δ ∧
      ∀ i j, i ≠ j → ∀ u : w.W.M.F, InFixedPolar u → Invariant2 (pair2 (inputVars j) (auxVar2 j)) u → pairing2 (y i) u = 0 := by
  classical
  obtain ⟨hPairNondegenerate, -⟩ := (nondegenerate_family_iff (E := fun i => pair2 (inputVars i) (auxVar2 i))).mp hU
  have hFirstNondegenerate : ∀ i, Uniform2 (inputVars i) := fun i => (nondegenerate_pair_iff.mp (hPairNondegenerate i)).1
  have hFirstDependsOn : ∀ i, DependsOn (inputVars i) (I i : Set CoordSlot) := fun i ω ω' h => congrArg Prod.fst (hIn i h)
  choose approxPoint4 hRat hSmulDist hApprox25 using fun i => hy₀ (inputVars i) (hFirstNondegenerate i)
  choose K hK using fun i => OrthogonalBlocks.exists_support_of_finiteBasic w.toExt (hRat i).fin
  obtain ⟨g, J, hGStep, hJDisjoint⟩ := exists_disjoint_involutive_swaps Finset.univ (fun i => K i \ I i) (Finset.univ.biUnion I)
  have hISubsetBiUnion : ∀ i, I i ⊆ Finset.univ.biUnion I := fun i => Finset.subset_biUnion_of_mem I (Finset.mem_univ i)
  have hJI : ∀ i j, Disjoint (J i) (I j) := fun i j =>
    ((Finset.disjoint_union_right.mp (hGStep i (Finset.mem_univ i)).2).2).mono_right (hISubsetBiUnion j)
  have hDisjointI : ∀ i, Disjoint (K i \ I i ∪ J i) (I i) := fun i =>
    Finset.disjoint_union_left.mpr ⟨Finset.sdiff_disjoint, hJI i i⟩
  have hRenaming : ∀ i, Renaming (g i).1 (K i \ I i ∪ J i) := fun i => (hGStep i (Finset.mem_univ i)).1.renaming.1
  have hRenamingFixesFirst : ∀ i, rename2 (g i) (inputVars i) = inputVars i := fun i => Renaming.rename_eq_of_disjoint (hRenaming i) (hDisjointI i) (hFirstDependsOn i)
  have hBg : ∀ i, g i • evalMap8 (inputVars i) = evalMap8 (inputVars i) := fun i => by rw [hEquivariant4 (g i) (inputVars i) (hFirstNondegenerate i), hRenamingFixesFirst i]
  have hyL : ∀ i, SupportedOn (I i ∪ J i) (g i • approxPoint4 i) := fun i =>
    SupportedOn.swap_action ((hK i).mono (by rw [Finset.union_sdiff_self_eq_union]; exact Finset.subset_union_right))
      (hGStep i (Finset.mem_univ i)).1 (hDisjointI i).symm
  have hUnionProperty : ∀ i, SupportedOn (I i ∪ J i) (evalMap8 (inputVars i)) := fun i =>
    (hEquivariant4.perm_apply_eq_of_fixes_torsion (hFirstNondegenerate i)).supported_on_of_depends_on ((hFirstDependsOn i).mono (by exact_mod_cast Finset.subset_union_left))
  have hUnionsPairwiseDisjoint : Pairwise fun i j => Disjoint (I i ∪ J i) (I j ∪ J j) := fun i j hij =>
    Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_right.mpr ⟨hId hij, (hJI j i).symm⟩,
      Finset.disjoint_union_right.mpr ⟨hJI i j, hJDisjoint i (Finset.mem_univ i) j (Finset.mem_univ j) hij⟩⟩
  have hSmulDistLe : ∀ i, dist (g i • approxPoint4 i) (evalMap8 (inputVars i)) ≤ ε' := fun i => by
    rw [← hBg i, _root_.dist_smul]; exact hSmulDist i
  have hyp : ∀ i, fixedProj (g i • approxPoint4 i) = fixedProj (approxPoint4 i) := fun i => (fixed_proj_invariant_and_fixed (g i) (approxPoint4 i)).1
  have hB0 : ∀ i, InFixedPolar (evalMap8 (inputVars i)) := fun i => hVanish31 _ (hFirstNondegenerate i)
  have hListSumEqFinsetSum : ∀ f : Fin N → ℝ, ((Finset.univ.toList).map f).sum = ∑ i, f i := fun f => Finset.sum_map_toList _ _
  refine ⟨fun i => g i • approxPoint4 i, fun i => Setup2.IsRat.g w (hRat i) (g i), hSmulDistLe, fun i => (hyp i) ▸ hApprox25 i, ?_, ?_⟩
  · have h1 : dist (coneSum Finset.univ fun i => g i • approxPoint4 i) (coneSum Finset.univ fun i => w.normalizedFiltration (g i • approxPoint4 i)) ≤
        N * δ := by
      refine (OrthogonalBlocks.dist_foldr_box_sum_le_sum_dist _ _ _).trans ?_
      rw [hListSumEqFinsetSum]
      have : ∀ i, dist (g i • approxPoint4 i) (w.normalizedFiltration (g i • approxPoint4 i)) ≤ δ := fun i => by
        rw [dist_comm, (w.polar_part_decomposition (g i • approxPoint4 i)).2.2, hyp i]; exact hApprox25 i
      calc ∑ i, dist (g i • approxPoint4 i) (w.normalizedFiltration (g i • approxPoint4 i)) ≤ ∑ _i : Fin N, δ := Finset.sum_le_sum fun i _ => this i
        _ = N * δ := by simp
    have hsq := dist_sq_foldr_disjoint_blocks (h := w.toLocalExpansionData) (fun i => I i ∪ J i) (fun i => w.normalizedFiltration (g i • approxPoint4 i))
      (fun i => evalMap8 (inputVars i)) (fun i => (w.polar_part_preserves_support (g i • approxPoint4 i) (I i ∪ J i) (inputVars i)).1 (hyL i)) hUnionProperty
      (fun i => (w.polar_part_decomposition (g i • approxPoint4 i)).1) hB0 Finset.univ.toList
      ((Finset.nodup_toList _).pairwise_of_forall_ne fun a _ c _ hac => hUnionsPairwiseDisjoint hac)
    have hrd : ∀ i, dist (w.normalizedFiltration (g i • approxPoint4 i)) (evalMap8 (inputVars i)) ≤ ε' := fun i => by
      calc dist (w.normalizedFiltration (g i • approxPoint4 i)) (evalMap8 (inputVars i)) = dist (w.normalizedFiltration (g i • approxPoint4 i)) (w.normalizedFiltration (evalMap8 (inputVars i))) := by
            rw [w.polar_part_eq_self_of_polar _ (hB0 i)]
        _ ≤ dist (g i • approxPoint4 i) (evalMap8 (inputVars i)) := w.polar_part_lipschitz _ _
        _ ≤ ε' := hSmulDistLe i
    have hs : (Finset.univ.toList.map fun k => dist (w.normalizedFiltration (g k • approxPoint4 k)) (evalMap8 (inputVars k)) ^ 2).sum ≤ N * ε' ^ 2 := by
      rw [hListSumEqFinsetSum]
      calc ∑ i, dist (w.normalizedFiltration (g i • approxPoint4 i)) (evalMap8 (inputVars i)) ^ 2 ≤ ∑ _i : Fin N, ε' ^ 2 :=
            Finset.sum_le_sum fun i _ => pow_le_pow_left₀ dist_nonneg (hrd i) 2
        _ = N * ε' ^ 2 := by simp
    have hε : 0 ≤ ε' := le_trans dist_nonneg (hSmulDistLe ⟨0, hN⟩)
    have hBoxSumDistSqBound : dist (coneSum Finset.univ fun i => w.normalizedFiltration (g i • approxPoint4 i)) (coneSum Finset.univ fun i => evalMap8 (inputVars i)) ^ 2 ≤
        (√N * ε') ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg N)]
      exact (show dist (coneSum Finset.univ fun i => w.normalizedFiltration (g i • approxPoint4 i)) (coneSum Finset.univ fun i => evalMap8 (inputVars i)) ^ 2 = _
        from hsq) ▸ hs
    have h2 := abs_le_of_sq_le_sq' hBoxSumDistSqBound (by positivity) |>.2
    linarith [dist_triangle (coneSum Finset.univ fun i => g i • approxPoint4 i)
      (coneSum Finset.univ fun i => w.normalizedFiltration (g i • approxPoint4 i)) (coneSum Finset.univ fun i => evalMap8 (inputVars i))]
  · intro i j hij u hu hfix
    have hFixIj : SupportedOn (I j) u := hfix.supported_on_of_depends_on (hIn j)
    have hd : Disjoint (I i ∪ J i) (I j) := (hUnionsPairwiseDisjoint hij).mono_right Finset.subset_union_left
    rw [(w.box_interchange_and_gram_of_disjoint (I i ∪ J i) (I j) hd (g i • approxPoint4 i) 0 u 0 (hyL i) (supported_on_closed_subcone _).1.zero hFixIj
      (supported_on_closed_subcone _).1.zero).2.1, inner_comm (fixedProj (g i • approxPoint4 i)) (fixedProj u)]
    exact OrthogonalBlocks.gram_fixedProj_eq_zero w.toExt hu _

end ZeroEstimates.Field.Quantitative2
