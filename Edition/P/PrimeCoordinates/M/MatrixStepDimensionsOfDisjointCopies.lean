/- Reading edition
Lifts matrixStepDimension-preserving relations with (0,0) via a common source, shows
paired graphs are IsPairedFibreCone, and proves normalized disjoint-copy invariance.
-/

module

public import P.PrimeCoordinates.E.EquivariantWeightedSupportSystems
public import P.Auxiliary.D.DimensionPreservingMapsAndGenerators
public import P.PrimeCoordinates.F.FlatSubconeBoxSumAlgebra

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates.NormalizedScaling
open MetricCone

section Graph
variable {K : Type} [Field K] {M N : FiniteRankModel.{0} K}
def matrixStepDimension {ρ κ : Type} [Fintype ρ] (v : Matrix ρ κ K) (y : κ → M.F) (a : κ → ℝ) : ℝ :=
  FiniteRankModel.relativeDimension (M := M) (⨆ i, SubmoduleModel.Sub.mapVector (fun r => v r i) ((y i).step (a i)))

theorem exists_common_source_of_step_dims_eq (R : Set (M.F × N.F)) (h0 : (0, 0) ∈ R)
    (h : ∀ {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ K) (z : κ → M.F × N.F) (a : κ → ℝ), (∀ i, z i ∈ R) →
      matrixStepDimension v (fun i => (z i).1) a = matrixStepDimension v (fun i => (z i).2) a) :
    ∃ (M₀ : FiniteRankModel.{0} K) (φ : M₀.toSubmoduleModel.Hom M.toSubmoduleModel) (ψ : M₀.toSubmoduleModel.Hom N.toSubmoduleModel)
      (hφ : ∀ S : M₀.Sub Unit, FiniteRankModel.relativeDimension (M := M) (φ.app Unit S) = FiniteRankModel.relativeDimension S)
      (hψ : ∀ S : M₀.Sub Unit, FiniteRankModel.relativeDimension (M := N) (ψ.app Unit S) = FiniteRankModel.relativeDimension S),
      ∀ z ∈ R, ∃ x, FiniteRankModel.mapFiltration φ hφ x = z.1 ∧ FiniteRankModel.mapFiltration ψ hψ x = z.2 := by
  let tag : Option (R × ℝ) → R × ℝ := fun j => j.getD (⟨_, h0⟩, 0)
  let 𝒰 : Set (M.Sub Unit) := Set.range fun j : R × ℝ => j.1.1.1.step j.2
  have mem : ∀ j : R × ℝ, j.1.1.1.step j.2 ∈ Set.range ((M.closureInclusion 𝒰).app Unit) := fun j =>
    (M.mem_range_closureInclusion_iff 𝒰).2 (M.generated_mem_approxClosure2 𝒰 (.gen ⟨j, rfl⟩))
  have inj := FiniteRankModel.injective_app_of_preserves_dim (ι := Unit) _ (M.dim_closureInclusion 𝒰)
  choose U hU using id mem
  obtain ⟨ψ, hPsi, hψ⟩ := FiniteRankModel.exists_hom_of_generators (M.gen 𝒰) N (U ∘ tag) (fun j => (tag j).1.1.2.step (tag j).2)
    (inj ((hU _).trans (Filtration2.step_const_of_le le_rfl))) (Filtration2.step_const_of_le le_rfl)
    (fun ι _ => FiniteRankModel.approxClosure_eq_univ_of_lifts (by rintro _ ⟨j, rfl⟩; exact ⟨_, ⟨some j, rfl⟩, hU j⟩)) fun a t => by
      rw [← M.dim_closureInclusion 𝒰, FiniteRankModel.app_iSup_finite]
      simp only [SubmoduleModel.Hom.app_vectorImage, Function.comp_apply, hU]
      exact h t (fun i => (tag (a i)).1.1) (fun i => (tag (a i)).2) fun i => (tag (a i)).1.2
  refine ⟨_, M.closureInclusion 𝒰, ψ, M.dim_closureInclusion 𝒰, hψ Unit, fun z hz => ?_⟩
  obtain ⟨x, hx⟩ := FiniteRankModel.exists_mapFiltration_of_steps_in_range _ (M.dim_closureInclusion 𝒰) (y := z.1) fun a => mem (⟨z, hz⟩, a)
  refine ⟨x, hx, Filtration2.ext (funext fun a => ?_)⟩
  have : x.step a = U (⟨z, hz⟩, a) := inj ((congrArg (·.step a) hx).trans (hU (⟨z, hz⟩, a)).symm)
  rw [FiniteRankModel.mapFiltration_step, this]
  exact hPsi (some (⟨z, hz⟩, a))
end Graph

theorem graph_isPairedFibreCone {p : ℕ} [Fact p.Prime] {M₀ M N : FiniteRankModel.{0} (PrimeFieldClosure p)} (φ : M₀.toSubmoduleModel.Hom M.toSubmoduleModel)
    (ψ : M₀.toSubmoduleModel.Hom N.toSubmoduleModel) (hφ) (hψ) : IsPairedFibreCone (Set.range fun x => (FiniteRankModel.mapFiltration φ hφ x, FiniteRankModel.mapFiltration ψ hψ x)) where
  zero := ⟨0, Prod.ext (isoTransfer_zero φ hφ) (isoTransfer_zero ψ hψ)⟩
  smul c _ _ := by
    rintro ⟨x, ⟨⟩⟩
    exact ⟨c • x, Prod.ext (isoTransfer_smul φ hφ c x) (isoTransfer_smul ψ hψ c x)⟩
  box _ _ _ _ := by
    rintro ⟨x, ⟨⟩⟩ ⟨y, ⟨⟩⟩
    exact ⟨x ⊞₂ y, Prod.ext (isoTransfer_add φ hφ x y) (isoTransfer_add ψ hψ x y)⟩
  closed := (Isometry.of_dist_eq fun x y => by
    rw [Prod.dist_eq, (isometry_mapFiltration φ hφ).dist_eq, (isometry_mapFiltration ψ hψ).dist_eq, max_self]).isClosedEmbedding.2
  fib C z z' s h := by
    choose! x hx using h
    have node : ∀ v ∈ C.map (embed2 p), Function.invFun (embed2 (K := PrimeFieldClosure p) p) v ∈ C := fun v hWitness => by
      obtain ⟨w, hw, rfl⟩ := Finset.mem_map.1 hWitness
      rwa [Function.leftInverse_invFun (embed2 p).injective]
    refine ⟨fibreInterp p C x s, Prod.ext ?_ ?_⟩
    · exact (supportFiberLimit_map p _ _ _ φ hφ).symm.trans (supportFiberLimit_congr p _ _ _ _ fun v hWitness => congrArg Prod.fst (hx _ (node v hWitness)))
    · exact (supportFiberLimit_map p _ _ _ ψ hψ).symm.trans (supportFiberLimit_congr p _ _ _ _ fun v hWitness => congrArg Prod.snd (hx _ (node v hWitness)))

section Power
variable {K : Type} [Field K] {W : EquivariantModel K}
theorem map_partition_sum_of_disjoint {J : Type} (s : Finset J) (x : J → PartitionPath CoordSlot) (A : J → Finset CoordSlot) (h : ∀ j, (x j).AdaptedTo (A j))
    (hd : Pairwise fun i j => Disjoint (A i) (A j)) : W.F (PartitionPath.sum2 s x) = coneSum s fun j => W.F (x j) := by
  classical
  have list : ∀ l : List J, l.Nodup →
      W.F (PartitionPath.sum2 l.toFinset x) = (l.map fun j => W.F (x j)).foldr (· ⊞₂ ·) 0 := fun l hl => by
    induction l with
    | nil => rw [List.toFinset_nil, PartitionPath.sum_empty2, W.embed_base_eq_zero]; rfl
    | cons j l ih =>
      obtain ⟨hj, hl⟩ := List.nodup_cons.1 hl
      rw [List.toFinset_cons, PartitionPath.sum_insert2, List.map_cons, List.foldr_cons, ← ih hl]
      refine W.add _ _ _ _ (h j) (PartitionPath.supported_sum_of_pairwise_disjoint _ x A (fun i _ => h i) fun _ _ _ _ ne => hd ne) ?_
      exact (Finset.disjoint_biUnion_right ..).2 fun i hi => hd fun e => hj (e ▸ List.mem_toFinset.1 hi)
  simpa only [Finset.toList_toFinset, coneSum] using list _ s.nodup_toList

theorem partition_sum_eq_of_others_top {J : Type} [Fintype J] [DecidableEq J] (j : J) {x : J → PartitionPath CoordSlot}
    (h : ∀ i ≠ j, x i = PartitionPath.zeroPath) : PartitionPath.sum2 Finset.univ x = x j := by
  have zero : ∀ s : Finset J, j ∉ s → PartitionPath.sum2 s x = PartitionPath.zeroPath := fun s hs => by
    induction s using Finset.induction_on with
    | empty => exact PartitionPath.sum_empty2 x
    | insert i s _ ih =>
      rw [PartitionPath.sum_insert2, ih fun h' => hs (Finset.mem_insert_of_mem h'), PartitionPath.add_zero2]
      exact h i fun e => hs (e ▸ Finset.mem_insert_self i s)
  rw [← Finset.insert_erase (Finset.mem_univ j), PartitionPath.sum_insert2, zero _ (Finset.notMem_erase _ _), PartitionPath.add_zero2]

theorem map_copy_power_single_update {m : ℕ} (c : DisjointCopySystem m) (j : Fin m) {x : PartitionPath CoordSlot} (hx : x.AdaptedTo (c.I j)) :
    W.F (c.pow (Function.update (fun _ => .zeroPath) j x)) =
      (NNReal.sqrt (c.q j))⁻¹ • coneSum Finset.univ fun k => c.g j k • W.F x := by
  have pos : ∀ i, 0 < 1 / √(c.q i) := fun i => by have := c.pos i; positivity
  have on : ∀ k, (x.move (c.g j k).1).AdaptedTo (c.I' j k) := fun k => hx.move (c.move_agreeOn j k) (c.move_agreeOff j k)
  have hDisjoint7 : Pairwise fun k k' => Disjoint (c.I' j k) (c.I' j k') := fun k k' ne =>
    c.hDisjoint3 (i := ⟨j, k⟩) (j := ⟨j, k'⟩) (by simpa using ne)
  have scale : 1 / √(c.q j) = ((NNReal.sqrt (c.q j))⁻¹ : ℝ≥0) := by simp
  rw [DisjointCopySystem.pow, PartitionPath.list_sum_of_fn_eq_sum, partition_sum_eq_of_others_top j fun i hi => ?_, Function.update_self, PartitionPath.list_sum_of_fn_eq_sum, scale,
    W.scale _ _ (by simpa using (c.pos j).ne') ⟨_, PartitionPath.supported_sum_of_pairwise_disjoint _ _ _ (fun k _ => on k) fun _ _ _ _ ne => hDisjoint7 ne⟩,
    map_partition_sum_of_disjoint _ _ _ on hDisjoint7]
  · exact congrArg _ (finsetBoxSum_congr fun k _ => (smul_F_of_adapted _ ⟨_, hx⟩).symm)
  · simp only [Function.update_of_ne hi, PartitionPath.move_zero]
    rw [PartitionPath.list_sum_of_fn_eq_sum, partition_sum_eq_of_others_top ⟨0, c.pos i⟩ fun _ _ => rfl, PartitionPath.scale_zero2 (pos i)]

theorem matrixStepDimension_disjoint_copies {σ : Type} [Fintype σ] {I : σ → Finset CoordSlot} (hDisjoint7 : Pairwise fun α β => Disjoint (I α) (I β))
    {q : σ → ℕ} (pos : ∀ α, 0 < q α) {g : ∀ α, Fin (q α) → RenamingGroup} {I' : ∀ α, Fin (q α) → Finset CoordSlot}
    (hMoveBoth : ∀ α k, (agreeOn (I α)).move (g α k).1 = agreeOn (I' α k) ∧ (agreeOff (I α)).move (g α k).1 = agreeOff (I' α k))
    (hDisjoint3 : Pairwise fun a b : Σ α, Fin (q α) => Disjoint (I' a.1 a.2) (I' b.1 b.2))
    {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ K) (z : κ → W.M.F × W.M.F) (a : κ → ℝ)
    (hz : ∀ i, z i = (0, 0) ∨ ∃ α x, PartitionPath.AdaptedTo x (I α) ∧
      z i = (W.F x, (NNReal.sqrt (q α))⁻¹ • coneSum Finset.univ fun k => g α k • W.F x)) :
    matrixStepDimension v (fun i => (z i).1) a = matrixStepDimension v (fun i => (z i).2) a := by
  let e := (Fintype.equivFin σ).symm
  let c : DisjointCopySystem (Fintype.card σ) := ⟨fun j => I (e j), fun _ _ ne => hDisjoint7 (e.injective.ne ne), fun j => q (e j),
    fun j => pos _, fun j => g (e j), fun j => I' (e j), fun j k => (hMoveBoth _ k).1, fun j k => (hMoveBoth _ k).2,
    fun _ _ ne => hDisjoint3 (((Equiv.sigmaCongrLeft (β := fun α => Fin (q α)) e).injective.ne ne))⟩
  have hExistsTuple : ∀ i, ∃ x : Fin (Fintype.card σ) → PartitionPath CoordSlot, (∀ j, (x j).AdaptedTo (c.I j)) ∧
      (z i).1 = W.F (PartitionPath.listSum2 (List.ofFn x)) ∧ (z i).2 = W.F (c.pow x) := fun i => by
    rcases hz i with h | ⟨α, x, hx, h⟩ <;> rw [h]
    · exact ⟨fun _ => .zeroPath, fun _ => PartitionPath.supported_zero, by rw [c.pow_and_list_sum_zero.2, W.embed_base_eq_zero], by rw [c.pow_and_list_sum_zero.1, W.embed_base_eq_zero]⟩
    obtain ⟨j, rfl⟩ := e.surjective α
    refine ⟨Function.update (fun _ => .zeroPath) j x, fun j' => ?_, ?_, (map_copy_power_single_update c j hx).symm⟩
    · rcases eq_or_ne j' j with rfl | ne
      · rwa [Function.update_self]
      · rw [Function.update_of_ne ne]; exact PartitionPath.supported_zero
    · rw [PartitionPath.list_sum_of_fn_eq_sum, partition_sum_eq_of_others_top j fun _ ne => Function.update_of_ne ne _ _, Function.update_self]
  choose x on h₁ h₂ using hExistsTuple
  simp only [matrixStepDimension, h₁, h₂]
  exact (W.power c v x a on).symm
end Power

end AuxiliaryTheory.PrimeCoordinates.NormalizedScaling
