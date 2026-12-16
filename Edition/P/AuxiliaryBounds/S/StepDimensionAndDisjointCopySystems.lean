/- Reading edition
Defines the dimension of joined step submodules weighted by a matrix. Proves box sums of
disjointly supported partition paths, and shows that disjoint copy systems preserve these
dimensions, which yields a common submodel.
-/

module

public import P.AuxiliaryBounds.W.WeightedSupportSystemLinearity
public import P.Auxiliary.D.DimensionPreservingHomTransfer
public import P.PrimeCoordinates.F.FlatSubconeBoxSumAlgebraPart2

namespace AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates
export _root_.AuxiliaryTheory.PrimeCoordinates (smul_F_of_adapted)
end AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates
namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates.LogCircle
open _root_.AuxiliaryTheory _root_.AuxiliaryTheory.PrimeCoordinates

open MetricCone

section Graph

variable {K : Type} [Field K] {M N : FiniteRankModel.{0} K}

def matrixStepDim {ρ κ : Type} [Fintype ρ] (v : Matrix ρ κ K) (y : κ → M.F) (a : κ → ℝ) : ℝ :=
  FiniteRankModel.size2 (M := M) (⨆ i, SubmoduleModel.Sub.mapVector (fun r => v r i) ((y i).step (a i)))

theorem exists_common_extension_of_matrixStepDim (R : Set (M.F × N.F)) (h0 : (0, 0) ∈ R)
    (h : ∀ {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ K) (z : κ → M.F × N.F)
      (a : κ → ℝ), (∀ i, z i ∈ R) → matrixStepDim v (fun i => (z i).1) a = matrixStepDim v (fun i => (z i).2) a) :
    ∃ (M₀ : FiniteRankModel.{0} K) (φ : M₀.toSubmoduleModel.Hom M.toSubmoduleModel) (ψ : M₀.toSubmoduleModel.Hom N.toSubmoduleModel)
      (hφ : ∀ S : M₀.Sub Unit, FiniteRankModel.size2 (M := M) (φ.app Unit S) = FiniteRankModel.size2 S)
      (hψ : ∀ S : M₀.Sub Unit, FiniteRankModel.size2 (M := N) (ψ.app Unit S) = FiniteRankModel.size2 S),
      ∀ z ∈ R, ∃ x, FiniteRankModel.mapFiltration φ hφ x = z.1 ∧ FiniteRankModel.mapFiltration ψ hψ x = z.2 := by
  classical
  let T := {t : (M.F × N.F) × ℝ // t.1 ∈ R}
  let subRange : Set (M.Sub Unit) := Set.range fun t : T => t.1.1.1.step t.1.2
  let φ := M.closureInclusion subRange
  have hφ : ∀ (ι : Type) [Fintype ι] (A : (M.gen subRange).Sub ι), FiniteRankModel.size2 (φ.app ι A) = FiniteRankModel.size2 A :=
    fun _ _ => FiniteRankModel.dim_closureInclusion M subRange
  choose S hS using fun t : T => (FiniteRankModel.mem_range_closureInclusion_iff M subRange).2
    (FiniteRankModel.generated_mem_approxClosure2 M subRange (.gen ⟨t, rfl⟩))
  let U : Option T → (M.gen subRange).Sub Unit := fun o => o.elim ⊤ S
  let V : Option T → N.Sub Unit := fun o => o.elim ⊤ fun t => t.1.1.2.step t.1.2
  have hgen : ∀ (ι : Type) [Fintype ι], (M.gen subRange).approxClosure (Set.range U) ι = Set.univ := fun ι _ =>
    FiniteRankModel.approxClosure_eq_univ_of_lifts fun _ ⟨t, ht⟩ => ⟨S t, ⟨some t, rfl⟩, (hS t).trans ht⟩
  let pair : Option T → M.F × N.F := fun o => o.elim (0, 0) fun t => t.1.1
  let level : Option T → ℝ := fun o => o.elim 0 fun t => t.1.2
  have hPairMem : ∀ o, pair o ∈ R := by rintro (_ | t); exacts [h0, t.2]
  have hU : ∀ o, φ.app Unit (U o) = (pair o).1.step (level o) := by
    rintro (_ | t)
    exacts [by simpa [U, pair, level, Filtration2.zero_step] using φ.app_top, hS t]
  have hV : ∀ o, V o = (pair o).2.step (level o) := by
    rintro (_ | t) <;> simp [V, pair, level, Filtration2.zero_step]
  have hMatrixAux : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (a : ι → Option T) (t : Matrix κ ι K),
      FiniteRankModel.size2 (⨆ i, SubmoduleModel.Sub.mapVector (fun k => t k i) (U (a i))) =
        FiniteRankModel.size2 (⨆ i, SubmoduleModel.Sub.mapVector (fun k => t k i) (V (a i))) := by
    intro ι κ _ _ a t
    rw [← hφ κ (⨆ i, SubmoduleModel.Sub.mapVector (fun k => t k i) (U (a i))), FiniteRankModel.app_iSup_finite]
    simp only [SubmoduleModel.Hom.app_vectorImage, hU, hV]
    exact h t (fun i => pair (a i)) (fun i => level (a i)) fun i => hPairMem (a i)
  obtain ⟨ψ, hPsiProp, hψ⟩ := FiniteRankModel.exists_hom_preservesDim (M.gen subRange) N U V rfl rfl hgen hMatrixAux
  refine ⟨M.gen subRange, φ, ψ, hφ Unit, hψ Unit, fun z hz => ?_⟩
  obtain ⟨x, hx⟩ := FiniteRankModel.exists_mapFiltration_of_steps_in_range φ (hφ Unit) (y := z.1) fun a => ⟨S ⟨(z, a), hz⟩, hS _⟩
  exact ⟨x, hx, Filtration2.ext (funext fun a => (congrArg (ψ.app Unit) (FiniteRankModel.injective_app_of_preserves_dim φ (hφ Unit)
    ((congrArg (Filtration2.step · a) hx).trans (hS ⟨(z, a), hz⟩).symm))).trans (hPsiProp (some ⟨(z, a), hz⟩)))⟩

end Graph

theorem isPairedFibreCone_graph2 {p : ℕ} [Fact p.Prime] {M₀ M N : FiniteRankModel.{0} (PrimeFieldClosure p)} (φ : M₀.toSubmoduleModel.Hom M.toSubmoduleModel)
    (ψ : M₀.toSubmoduleModel.Hom N.toSubmoduleModel) (hφ) (hψ) :
    IsPairedFibreCone (Set.range fun x => (FiniteRankModel.mapFiltration φ hφ x, FiniteRankModel.mapFiltration ψ hψ x)) := by
  refine
    { zero := ⟨0, Prod.ext (FiniteRankModel.isoTransfer_zero φ hφ) (FiniteRankModel.isoTransfer_zero ψ hψ)⟩
      smul := ?_, box := ?_, closed := ?_, fib := ?_ }
  · rintro c _ _ ⟨x, ⟨⟩⟩
    exact ⟨c • x, Prod.ext (FiniteRankModel.isoTransfer_smul φ hφ c x) (FiniteRankModel.isoTransfer_smul ψ hψ c x)⟩
  · rintro _ _ _ _ ⟨x, ⟨⟩⟩ ⟨y, ⟨⟩⟩
    exact ⟨MetricCone.box x y, Prod.ext (FiniteRankModel.isoTransfer_add φ hφ x y) (FiniteRankModel.isoTransfer_add ψ hψ x y)⟩
  · exact (Isometry.of_dist_eq fun x y => by
      rw [Prod.dist_eq, (FiniteRankModel.isometry_isoTransfer φ hφ).dist_eq, (FiniteRankModel.isometry_isoTransfer ψ hψ).dist_eq,
        max_self]).isClosedEmbedding.isClosed_range
  · classical
    intro nodes z z' s hz
    choose x hx using hz
    let y : OnePoint (ZMod p) → M₀.F := fun v => if h : v ∈ nodes then x v h else 0
    refine ⟨fibreInterp p nodes y s, Prod.ext ?_ ?_⟩ <;> dsimp only <;> rw [fibreInterp, fibreInterp, ← supportFiberLimit_map] <;>
      refine supportFiberLimit_congr p _ _ _ _ fun v hvMem => ?_ <;>
      obtain ⟨u, hu, rfl⟩ := Finset.mem_map.1 hvMem <;>
      rw [Function.leftInverse_invFun (embed2 p).injective u] <;>
      simp [y, hu, Prod.mk.inj (hx u hu)]

section Power

variable {K : Type} [Field K] {W : EquivariantModel K}

private theorem sum_eq_topPath {J : Type} [DecidableEq J] (s : Finset J) {x : J → PartitionPath CoordSlot}
    (hx : ∀ i ∈ s, x i = PartitionPath.zeroPath) : PartitionPath.sum2 s x = PartitionPath.zeroPath := by
  induction s using Finset.induction_on with
  | empty => exact PartitionPath.sum_empty2 x
  | insert j s hj ih => rw [PartitionPath.sum_insert2, hx j (Finset.mem_insert_self j s),
      ih fun i hi => hx i (Finset.mem_insert_of_mem hi), PartitionPath.add_zero2]

private theorem sum_eq_foldr {J : Type} [DecidableEq J] (x : J → PartitionPath CoordSlot) (l : List J)
    (hl : l.Nodup) : PartitionPath.sum2 l.toFinset x = l.foldr (fun j y => (x j).add y) PartitionPath.zeroPath := by
  induction l with
  | nil => exact PartitionPath.sum_empty2 x
  | cons j l ih => rw [List.toFinset_cons, PartitionPath.sum_insert2, ih hl.of_cons, List.foldr_cons]

private theorem F_foldr_of_disjoint {J : Type} [DecidableEq J] (x : J → PartitionPath CoordSlot) (A : J → Finset CoordSlot)
    (hx : ∀ j, (x j).AdaptedTo (A j)) (hA : Pairwise fun i j => Disjoint (A i) (A j)) (l : List J)
    (hl : l.Nodup) : W.F (l.foldr (fun j y => (x j).add y) PartitionPath.zeroPath) =
      (l.map fun j => W.F (x j)).foldr MetricCone.box 0 := by
  induction l with
  | nil => exact W.embed_base_eq_zero
  | cons j l ih =>
    have hj : j ∉ l := (List.nodup_cons.1 hl).1
    have hFoldAdapted : (l.foldr (fun j y => (x j).add y) PartitionPath.zeroPath).AdaptedTo (l.toFinset.biUnion A) := by
      rw [← sum_eq_foldr x l hl.of_cons]
      exact PartitionPath.supported_sum_of_pairwise_disjoint _ x A (fun i _ => hx i) fun i _ k _ ne => hA ne
    have hdisj : Disjoint (A j) (l.toFinset.biUnion A) := Finset.disjoint_biUnion_right _ _ _
      |>.2 fun i hi => hA fun e => hj (e ▸ List.mem_toFinset.1 hi)
    rw [List.foldr_cons, W.add _ _ _ _ (hx j) hFoldAdapted hdisj, ih hl.of_cons, List.map_cons,
      List.foldr_cons]

theorem F_sum_of_disjoint {J : Type} (s : Finset J) (x : J → PartitionPath CoordSlot) (A : J → Finset CoordSlot)
    (h : ∀ j, (x j).AdaptedTo (A j)) (hd : Pairwise fun i j => Disjoint (A i) (A j)) :
    W.F (PartitionPath.sum2 s x) = coneSum s fun j => W.F (x j) := by
  classical
  conv_lhs => rw [← Finset.toList_toFinset s]
  rw [sum_eq_foldr x _ s.nodup_toList, F_foldr_of_disjoint x A h hd _ s.nodup_toList]
  rfl

theorem sum_univ_eq_single {J : Type} [Fintype J] [DecidableEq J] (j : J) {x : J → PartitionPath CoordSlot}
    (h : ∀ i ≠ j, x i = PartitionPath.zeroPath) : PartitionPath.sum2 Finset.univ x = x j := by
  rw [← Finset.insert_erase (Finset.mem_univ j), PartitionPath.sum_insert2,
    sum_eq_topPath _ fun i hi => h i (Finset.ne_of_mem_erase hi), PartitionPath.add_zero2]

theorem F_pow_update {m : ℕ} (c : DisjointCopySystem m) (j : Fin m) {x : PartitionPath CoordSlot} (hx : x.AdaptedTo (c.I j)) :
    W.F (c.pow (Function.update (fun _ => .zeroPath) j x)) =
      (NNReal.sqrt (c.q j))⁻¹ • coneSum Finset.univ fun k => c.g j k • W.F x := by
  have hPowUpdate : c.pow (Function.update (fun _ => PartitionPath.zeroPath) j x) =
      (PartitionPath.sum2 Finset.univ fun k => x.move (c.g j k).1).rescaleTime (1 / √(c.q j : ℝ)) := by
    rw [DisjointCopySystem.pow, PartitionPath.list_sum_of_fn_eq_sum, sum_univ_eq_single j fun i hi => ?_]
    · rw [Function.update_self, PartitionPath.list_sum_of_fn_eq_sum]
    · rw [Function.update_of_ne hi, PartitionPath.list_sum_of_fn_eq_sum]
      simp only [PartitionPath.move_zero]
      rw [sum_eq_topPath _ fun _ _ => rfl, PartitionPath.scale_zero2
        (one_div_pos.2 (Real.sqrt_pos.2 (Nat.cast_pos.2 (c.pos i))))]
  have hMoveAdapted : ∀ k, (x.move (c.g j k).1).AdaptedTo (c.I' j k) := fun k =>
    hx.move (c.exists_uniform_gram_eq j k) (c.hMove4 j k)
  have hd : Pairwise fun k k' => Disjoint (c.I' j k) (c.I' j k') := fun k k' ne =>
    c.hDisjoint3 (i := ⟨j, k⟩) (j := ⟨j, k'⟩) fun e => ne (by simpa using e)
  have hcoe : ((NNReal.sqrt (c.q j))⁻¹ : NNReal) = (1 / √(c.q j : ℝ) : ℝ) := by simp
  rw [hPowUpdate, ← hcoe,
    W.scale _ _ (by simpa using (c.pos j).ne')
      ⟨_, PartitionPath.supported_sum_of_pairwise_disjoint _ _ _ (fun k _ => hMoveAdapted k) fun k _ k' _ ne => hd ne⟩,
    F_sum_of_disjoint _ _ (c.I' j) hMoveAdapted hd]
  congr 2
  funext k
  exact (smul_F_of_adapted (c.g j k) ⟨_, hx⟩).symm

private noncomputable def disjointCopySystem {σ : Type} [Fintype σ] {I : σ → Finset CoordSlot}
    (hI : Pairwise fun α β => Disjoint (I α) (I β)) {q : σ → ℕ} (hq : ∀ α, 0 < q α)
    {g : ∀ α, Fin (q α) → RenamingGroup}
    {I' : ∀ α, Fin (q α) → Finset CoordSlot}
    (hg : ∀ α k, (agreeOn (I α)).move (g α k).1 = agreeOn (I' α k) ∧
      (agreeOff (I α)).move (g α k).1 = agreeOff (I' α k))
    (hI' : Pairwise fun a b : Σ α, Fin (q α) => Disjoint (I' a.1 a.2) (I' b.1 b.2)) :
    DisjointCopySystem (Fintype.card σ) where
  I j := I ((Fintype.equivFin σ).symm j)
  hDisjoint7 j j' ne := hI ((Fintype.equivFin σ).symm.injective.ne ne)
  q j := q ((Fintype.equivFin σ).symm j)
  pos j := hq _
  g j k := g _ k
  I' j k := I' _ k
  exists_uniform_gram_eq j k := (hg _ k).1
  hMove4 j k := (hg _ k).2
  hDisjoint3 := by
    rintro ⟨a, k⟩ ⟨b, l⟩ ne
    refine hI' (i := ⟨_, k⟩) (j := ⟨_, l⟩) fun e => ne ?_
    obtain ⟨e₁, e₂⟩ := Sigma.mk.inj_iff.1 e
    obtain rfl := (Fintype.equivFin σ).symm.injective e₁
    rw [eq_of_heq e₂]

theorem matrixStepDim_eq_of_copies {σ : Type} [Fintype σ] {I : σ → Finset CoordSlot}
    (hDisjoint7 : Pairwise fun α β => Disjoint (I α) (I β))
    {q : σ → ℕ} (pos : ∀ α, 0 < q α) {g : ∀ α, Fin (q α) → RenamingGroup} {I' : ∀ α, Fin (q α) → Finset CoordSlot}
    (exists_uniform_gram_eq : ∀ α k, (agreeOn (I α)).move (g α k).1 = agreeOn (I' α k) ∧
      (agreeOff (I α)).move (g α k).1 = agreeOff (I' α k))
    (hDisjoint3 : Pairwise fun a b : Σ α, Fin (q α) => Disjoint (I' a.1 a.2) (I' b.1 b.2))
    {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ K) (z : κ → W.M.F × W.M.F) (a : κ → ℝ)
    (hz : ∀ i, z i = (0, 0) ∨ ∃ α x, PartitionPath.AdaptedTo x (I α) ∧
      z i = (W.F x, (NNReal.sqrt (q α))⁻¹ • coneSum Finset.univ fun k => g α k • W.F x)) :
    matrixStepDim v (fun i => (z i).1) a = matrixStepDim v (fun i => (z i).2) a := by
  classical
  set c := disjointCopySystem hDisjoint7 pos exists_uniform_gram_eq hDisjoint3
  have hExistsChain : ∀ i, ∃ x : Fin (Fintype.card σ) → PartitionPath CoordSlot, (∀ j, (x j).AdaptedTo (c.I j)) ∧
      z i = (W.F (PartitionPath.listSum2 (List.ofFn x)), W.F (c.pow x)) := by
    intro i
    rcases hz i with hziZero | ⟨α, x, hx, hzi⟩
    · refine ⟨fun _ => PartitionPath.zeroPath, fun _ => PartitionPath.topPath_adapted, ?_⟩
      rw [hziZero, c.pow_and_list_sum_zero.1, c.pow_and_list_sum_zero.2, W.embed_base_eq_zero]
    · obtain ⟨j, rfl⟩ := (Fintype.equivFin σ).symm.surjective α
      refine ⟨Function.update (fun _ => PartitionPath.zeroPath) j x, fun j' => ?_, ?_⟩
      · by_cases h : j' = j <;> simp [h, PartitionPath.topPath_adapted]
        exact hx
      · rw [hzi, PartitionPath.list_sum_of_fn_eq_sum, sum_univ_eq_single j fun i hi => Function.update_of_ne hi _ _,
          Function.update_self, F_pow_update c j hx]
        rfl
  choose x hx hzx using hExistsChain
  simp only [hzx]
  exact (W.power c v x a hx).symm

end Power

end AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates.LogCircle
