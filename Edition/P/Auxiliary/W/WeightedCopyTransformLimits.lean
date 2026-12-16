/- Reading edition
Shows weighted-copy transforms preserve adaptedness and commute with gluing, sums, pairs,
scaling, renaming and disjoint translation, then transfers additivity, homogeneity,
convexity and prime-defect laws to ultrafilter limits of bounded functionals.
-/

module
public import P.Auxiliary.F.FullLimitConstructionConditionsPart2

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
open MetricCone CompleteCATZeroSpace

namespace SystemTransform
variable (W : SystemTransform) {ρ κ ρ' κ' : Type}

theorem map_preserves_admissibility {x : PartitionPath CoordSlot} (h : x.IsFinitelyAdapted) : (W.weightedCopies x).IsFinitelyAdapted :=
  Exists.elim h fun _ hI => ⟨_, W.supported_weighted_copies hI⟩

theorem map_system_admissible [DecidableEq ρ] {s : PathScheme CoordSlot ρ κ} (h : s.IsStandard PartitionPath.IsFinitelyAdapted) :
    (s.mapPaths W.weightedCopies).IsStandard PartitionPath.IsFinitelyAdapted :=
  ⟨fun i => W.map_preserves_admissibility (h.1 i), h.2⟩

theorem map_matrix_combine (s : PathScheme CoordSlot ρ κ) (u : Matrix ρ κ' ℤ) (s' : PathScheme CoordSlot ρ' κ') :
    (s.glueWith u s').mapPaths W.weightedCopies = (s.mapPaths W.weightedCopies).glueWith u (s'.mapPaths W.weightedCopies) := by
  unfold PathScheme.glueWith PathScheme.mapPaths
  congr 1
  funext i
  cases i <;> rfl

private theorem map_paths_weighted_copies_combine (s : PathScheme CoordSlot ρ κ) (s' : PathScheme CoordSlot ρ' κ') :
    (s.directSum s').mapPaths W.weightedCopies = (s.mapPaths W.weightedCopies).directSum (s'.mapPaths W.weightedCopies) :=
  W.map_matrix_combine s 0 s'

theorem map_towerEval (x x' : PartitionPath CoordSlot) (ϑ : ℝ) :
    (PathScheme.pairOfPaths x x' ϑ).mapPaths W.weightedCopies = PathScheme.pairOfPaths (W.weightedCopies x) (W.weightedCopies x') ϑ := by
  unfold PathScheme.pairOfPaths PathScheme.mapPaths
  congr 1
  funext b
  cases b <;> rfl

theorem map_scale2 (s : PathScheme CoordSlot ρ κ) {ξ : ℝ} (hξ : 0 < ξ) :
    (s.rescaleTime ξ).mapPaths W.weightedCopies = (s.mapPaths W.weightedCopies).rescaleTime ξ := by
  unfold PathScheme.rescaleTime PathScheme.mapPaths
  congr 1
  funext i
  exact W.weighted_copies_scale hξ _

theorem exists_move_commuting_with_map [DecidableEq ρ] [Fintype κ] {s : PathScheme CoordSlot ρ κ} (hs : s.IsStandard PartitionPath.IsFinitelyAdapted)
    {g : Equiv.Perm (Config CoordSlot)} (hg : IsLocalRenaming g) : ∃ g', IsLocalRenaming g' ∧
      (s.mapPaths (PartitionPath.move g)).mapPaths W.weightedCopies = (s.mapPaths W.weightedCopies).mapPaths (PartitionPath.move g') := by
  obtain ⟨I₀, hI₀⟩ := hg
  obtain ⟨I₁, hI₁⟩ := PartitionPath.exists_common_support s.x hs.1
  obtain ⟨g', hg', e⟩ := W.exists_move_weighted_copies (hI₀.mono (Finset.subset_union_left : I₀ ⊆ I₀ ∪ I₁))
  refine ⟨g', hg', ?_⟩
  unfold PathScheme.mapPaths
  congr 1
  funext i
  exact e _ ((hI₁ i).mono2 Finset.subset_union_right)

theorem map_add_of_disjoint {s : PathScheme CoordSlot ρ κ} {I I' : Finset CoordSlot} {x' : PartitionPath CoordSlot} (hs : s.AllPathsAdaptedTo I) (hx' : x'.AdaptedTo I')
    (hd : Disjoint I I') :
    (s.mapPaths fun x => x.add x').mapPaths W.weightedCopies = (s.mapPaths W.weightedCopies).mapPaths fun x => x.add (W.weightedCopies x') := by
  unfold PathScheme.mapPaths
  congr 1
  funext i
  exact W.weighted_copies_add_of_disjoint (hs i) hx' hd
end SystemTransform

section Valid
variable {ρ κ ρ' κ' : Type} [DecidableEq ρ] [DecidableEq ρ'] {Q : PartitionPath CoordSlot → Prop}

private theorem sum_preserves_predicate {s : PathScheme CoordSlot ρ κ} {s' : PathScheme CoordSlot ρ' κ'} (h : s.IsStandard Q) (h' : s'.IsStandard Q) :
    (s.directSum s').IsStandard Q := by
  refine ⟨fun i => ?_, fun j => ?_⟩
  · cases i
    · exact h.1 _
    · exact h'.1 _
  · cases j with
    | inl j =>
      obtain ⟨i, hi⟩ := h.2 j
      exact ⟨Sum.inl i, fun j' => by cases j' <;> simp [PathScheme.directSum, PathScheme.glueWith, hi]⟩
    | inr j =>
      obtain ⟨i, hi⟩ := h'.2 j
      exact ⟨Sum.inr i, fun j' => by cases j' <;> simp [PathScheme.directSum, PathScheme.glueWith, hi]⟩

private theorem diag_preserves_predicate {x : ρ → PartitionPath CoordSlot} (hx : ∀ j, Q (x j)) (β : ρ → ℝ) : (PathScheme.diagonal x β).IsStandard Q :=
  ⟨hx, fun j => ⟨j, fun _ => Matrix.one_apply⟩⟩

end Valid

private theorem isAdapted_scale_of_pos {x : PartitionPath CoordSlot} (h : x.IsFinitelyAdapted) {ξ : ℝ} (hξ : 0 < ξ) : (x.rescaleTime ξ).IsFinitelyAdapted :=
  Exists.elim h fun _ hI => ⟨_, hI.rescaleTime hξ⟩

structure TransformLimit {I : Type*} (l : Filter I) (W : I → SystemTransform) (f f' : Functional CoordSlot) : Prop where
  tendsto : ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (s : PathScheme CoordSlot ρ κ), s.IsStandard PartitionPath.IsFinitelyAdapted →
    Tendsto (fun i => f (s.mapPaths (W i).weightedCopies)) l (𝓝 (f' s))

namespace TransformLimit
variable {I : Type*} {l : Filter I} [l.NeBot] {W : I → SystemTransform} {f f' : Functional CoordSlot} (lim : TransformLimit l W f f')
  {ρ κ ρ' κ' : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] [Fintype ρ'] [DecidableEq ρ'] [Fintype κ']
include lim

theorem eq {s : PathScheme CoordSlot ρ κ} {s' : PathScheme CoordSlot ρ' κ'} (hs : s.IsStandard PartitionPath.IsFinitelyAdapted) (hs' : s'.IsStandard PartitionPath.IsFinitelyAdapted)
    (h : ∀ i, f (s.mapPaths (W i).weightedCopies) = f (s'.mapPaths (W i).weightedCopies)) : f' s = f' s' :=
  tendsto_nhds_unique ((lim.tendsto s hs).congr h) (lim.tendsto s' hs')

theorem le {s : PathScheme CoordSlot ρ κ} {s' : PathScheme CoordSlot ρ' κ'} (hs : s.IsStandard PartitionPath.IsFinitelyAdapted) (hs' : s'.IsStandard PartitionPath.IsFinitelyAdapted)
    (h : ∀ i, f (s.mapPaths (W i).weightedCopies) ≤ f (s'.mapPaths (W i).weightedCopies)) : f' s ≤ f' s' :=
  le_of_tendsto_of_tendsto' (lim.tendsto s hs) (lim.tendsto s' hs') h

theorem additionLawsExistIff (h : IsAdmissibleFunctional PartitionPath.IsFinitelyAdapted f) : IsAdmissibleFunctional PartitionPath.IsFinitelyAdapted f' where
  add s s' hs hs' := by
    refine tendsto_nhds_unique (lim.tendsto _ (sum_preserves_predicate hs hs')) ?_
    refine ((lim.tendsto s hs).add (lim.tendsto s' hs')).congr fun i => ?_
    rw [SystemTransform.map_paths_weighted_copies_combine, h.add _ _ ((W i).map_system_admissible hs) ((W i).map_system_admissible hs')]
  diag x β hx := by
    refine tendsto_nhds_unique (lim.tendsto _ (diag_preserves_predicate hx β)) ?_
    exact tendsto_const_nhds.congr fun i =>
      (h.diag (fun j => (W i).weightedCopies (x j)) β fun j => (W i).map_preserves_admissibility (hx j)).symm
  mono s s' p p' q hs hs' hpp hp'p hWitness hx :=
    lim.le hs' hs fun i => h.mono _ _ p p' q ((W i).map_system_admissible hs) ((W i).map_system_admissible hs') hpp hp'p hWitness
      fun a b hq => ⟨congrArg (W i).weightedCopies (hx a b hq).1, (hx a b hq).2⟩
  sum_le_glue s u s' hs hs' hb := by
    refine lim.le (sum_preserves_predicate hs hs') hb fun i => ?_
    have hb' := (W i).map_system_admissible hb
    rw [SystemTransform.map_matrix_combine] at hb'
    rw [SystemTransform.map_paths_weighted_copies_combine, SystemTransform.map_matrix_combine]
    exact h.sum_le_glue _ u _ ((W i).map_system_admissible hs) ((W i).map_system_admissible hs') hb'
  move s g hs hg := by
    have hWitness : (s.mapPaths (PartitionPath.move g)).IsStandard PartitionPath.IsFinitelyAdapted := ⟨fun i => (hs.1 i).move hg, hs.2⟩
    refine lim.eq hWitness hs fun i => ?_
    obtain ⟨g', hg', e⟩ := (W i).exists_move_commuting_with_map hs hg
    rw [e]
    exact h.move _ g' ((W i).map_system_admissible hs) hg'
  context s I I' x' hs hSqrtIRelation hx' hxAdd hd := by
    have hWitness : (s.mapPaths fun x => x.add x').IsStandard PartitionPath.IsFinitelyAdapted :=
      ⟨fun i => ⟨_, (hSqrtIRelation i).add hxAdd hd⟩, hs.2⟩
    refine lim.eq hWitness hs fun i => ?_
    rw [(W i).map_add_of_disjoint hSqrtIRelation hxAdd hd]
    exact h.context _ _ _ _ ((W i).map_system_admissible hs) (fun j => (W i).supported_weighted_copies (hSqrtIRelation j)) ((W i).map_preserves_admissibility hx')
      ((W i).supported_weighted_copies hxAdd) ((W i).disjoint_copy_support hd)
  raise s c hs :=
    tendsto_nhds_unique (lim.tendsto (s.withShifts fun i => s.β i + c) hs)
      (((lim.tendsto s hs).add_const _).congr fun i => (h.raise _ c ((W i).map_system_admissible hs)).symm)

theorem map_rescaleTime {Δ : ℕ → Functional CoordSlot} (h : IsPartitionModel PartitionPath.IsFinitelyAdapted f Δ) (s : PathScheme CoordSlot ρ κ) {ξ : ℝ} (hξ : 0 < ξ)
    (hs : s.IsStandard PartitionPath.IsFinitelyAdapted) : f' (s.rescaleTime ξ) = ξ * f' s := by
  have hWitness : (s.rescaleTime ξ).IsStandard PartitionPath.IsFinitelyAdapted := ⟨fun i => isAdapted_scale_of_pos (hs.1 i) hξ, hs.2⟩
  refine tendsto_nhds_unique (lim.tendsto _ hWitness) (((lim.tendsto s hs).const_mul ξ).congr fun i => ?_)
  rw [(W i).map_scale2 s hξ]
  exact (h.scale _ ξ hξ ((W i).map_system_admissible hs)).symm

theorem convexOn_weights {Δ : ℕ → Functional CoordSlot} (h : IsPartitionModel PartitionPath.IsFinitelyAdapted f Δ) (s : PathScheme CoordSlot ρ κ) (hs : s.IsStandard PartitionPath.IsFinitelyAdapted) :
    ConvexOn ℝ Set.univ fun β => f' (s.withShifts β) := by
  refine ⟨convex_univ, ?_⟩
  intro β _ β' _ a b ha hb hab
  have t : ∀ γ, Tendsto (fun i => f ((s.withShifts γ).mapPaths (W i).weightedCopies)) l (𝓝 (f' (s.withShifts γ))) :=
    fun γ => lim.tendsto (s.withShifts γ) hs
  simp only [smul_eq_mul]
  refine le_of_tendsto_of_tendsto' (t _) (((t β).const_mul a).add ((t β').const_mul b)) fun i => ?_
  have hi := (h.convex _ ((W i).map_system_admissible hs)).2 (Set.mem_univ β) (Set.mem_univ β') ha hb hab
  simp only [smul_eq_mul] at hi
  exact hi

theorem transfer_prime_family_laws {Δ Δ' : ℕ → Functional CoordSlot} (h : PrimeDefects PartitionPath.IsFinitelyAdapted f Δ)
    (hPrimeRel : ∀ ℓ : ℕ, ℓ.Prime → TransformLimit l W (Δ ℓ) (Δ' ℓ)) : PrimeDefects PartitionPath.IsFinitelyAdapted f' Δ' where
  prime_functional_axioms ℓ hℓ := (hPrimeRel ℓ hℓ).additionLawsExistIff (h.prime_functional_axioms ℓ hℓ)
  prime ℓ hℓ _ _ _ _ _ _ s k hs hs' := (hPrimeRel ℓ hℓ).eq hs' hs fun i =>
    h.prime ℓ hℓ _ k ((W i).map_system_admissible hs) ((W i).map_system_admissible hs')
  le ℓ hℓ _ _ _ _ _ s hs :=
    le_of_tendsto_of_tendsto' ((hPrimeRel ℓ hℓ).tendsto s hs) (lim.tendsto s hs) fun i => h.le ℓ hℓ _ ((W i).map_system_admissible hs)
  star s hs P hP ε hε := by
    obtain ⟨sh, w, share, hShare, hShareAux⟩ := exists_support_of_tendsto l s.v s.β
      (fun i β => f ((s.withShifts β).mapPaths (W i).weightedCopies)) (fun β => f' (s.withShifts β))
      (fun i => ∑ ℓ ∈ P, Real.log ℓ * (f (s.mapPaths (W i).weightedCopies) - Δ ℓ (s.mapPaths (W i).weightedCopies)))
      (∑ ℓ ∈ P, Real.log ℓ * (f' s - Δ' ℓ s)) (fun β => lim.tendsto (s.withShifts β) hs)
      (tendsto_finsetSum _ fun ℓ hℓ => ((lim.tendsto s hs).sub ((hPrimeRel ℓ (hP ℓ hℓ)).tendsto s hs)).const_mul _)
      (.of_forall fun i => h.star _ ((W i).map_system_admissible hs) P hP)
    exact ⟨sh, w, share, hShare, hShareAux.trans (le_add_of_nonneg_right hε.le)⟩
end TransformLimit

namespace LimitConstruction
variable (P : LimitConstruction) {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ]

theorem exists_uniform_J_bound {s : PathScheme CoordSlot ρ κ} (hs : s.IsStandard PartitionPath.IsFinitelyAdapted) :
    ∃ C, ∀ W : SystemTransform, P.J (s.mapPaths W.weightedCopies) ≤ C := by
  have z : (PartitionPath.zeroPath : PartitionPath CoordSlot).IsFinitelyAdapted := ⟨∅, PartitionPath.topPath_adapted⟩
  refine ⟨integratedStepDimension s.v (fun _ => P.F PartitionPath.zeroPath) s.β + ∑ i, (s.x i).norm, fun W => ?_⟩
  have hx : ∀ i, (W.weightedCopies (s.x i)).IsFinitelyAdapted := fun i => W.map_preserves_admissibility (hs.1 i)
  have hd : ∀ i, dist (P.F (W.weightedCopies (s.x i))) (P.F PartitionPath.zeroPath) = (s.x i).norm := fun i => by
    obtain ⟨I, hI⟩ := hx i
    rw [P.rep.dist_eq_quantileDist chainClosure_reachable P.model (hx i) z hI.compatible_zero2, hI.dist_zero_eq_norm, W.norm_weighted_copies (hs.1 i)]
  rw [← P.rep.deg _ (W.map_system_admissible hs), integrated_column_dimension_eq_integral]
  show integratedStepDimension s.v (fun i => P.F (W.weightedCopies (s.x i))) s.β ≤ _
  have e := abs_column_integral_sub_le_sum_dist P.rep.mass hs.2 (fun i => P.F (W.weightedCopies (s.x i))) (fun _ => P.F PartitionPath.zeroPath) s.β
  simp only [hd] at e
  linarith [le_abs_self (integratedStepDimension s.v (fun i => P.F (W.weightedCopies (s.x i))) s.β - integratedStepDimension s.v (fun _ => P.F PartitionPath.zeroPath) s.β)]

theorem exists_uniform_abs_bound {f : Functional CoordSlot} (hf : NestedPowerBound PartitionPath.IsFinitelyAdapted P.J f) {s : PathScheme CoordSlot ρ κ}
    (hs : s.IsStandard PartitionPath.IsFinitelyAdapted) : ∃ C, ∀ W : SystemTransform, |f (s.mapPaths W.weightedCopies)| ≤ C := by
  obtain ⟨C, hC⟩ := P.exists_uniform_J_bound hs
  choose c hc using hs.2
  have low : ∀ W : SystemTransform, ∑ j, s.β (c j) ≤ f (s.mapPaths W.weightedCopies) := fun W => by
    classical
    have hx : ∀ j, (W.weightedCopies (s.x (c j))).IsFinitelyAdapted := fun j => W.map_preserves_admissibility (hs.1 (c j))
    refine (hf.additionLawsExistIff.diag (fun j => W.weightedCopies (s.x (c j))) (fun j => s.β (c j)) hx).symm.le.trans ?_
    refine hf.additionLawsExistIff.mono _ _ 1 1 (Matrix.of fun i j => if i = c j then 1 else 0) (W.map_system_admissible hs)
      (diag_preserves_predicate hx _) (Matrix.one_mul 1) (Matrix.one_mul 1) ?_ fun i j hq => ?_
    · ext j' j
      simp [PathScheme.diagonal, PathScheme.mapPaths, Matrix.mul_apply, Matrix.one_apply, hc]
    · have e : i = c j := by
        by_contra hNonzero
        exact hq (by simp [hNonzero])
      subst e
      exact ⟨rfl, le_rfl⟩
  refine ⟨max C (-∑ j, s.β (c j)), fun W => abs_le.2 ⟨?_, ?_⟩⟩
  · linarith [low W, le_max_right C (-∑ j, s.β (c j))]
  · exact (hf.le _ (W.map_system_admissible hs)).trans ((hC W).trans (le_max_left _ _))

theorem transform_limit_ultralimit_weighted_copies {f : Functional CoordSlot} (hf : NestedPowerBound PartitionPath.IsFinitelyAdapted P.J f) {I : Type*} (𝒰 : Ultrafilter I)
    (W : I → SystemTransform) : TransformLimit 𝒰 W f fun s => exists_ultrafilter_limit 𝒰 fun i => f (s.mapPaths (W i).weightedCopies) where
  tendsto s hs := by
    obtain ⟨C, hC⟩ := P.exists_uniform_abs_bound hf hs
    exact tendsto_ultrafilterLimit_of_bounded 𝒰 (Filter.Eventually.of_forall fun i => hC (W i))
end LimitConstruction

end AuxiliaryTheory
