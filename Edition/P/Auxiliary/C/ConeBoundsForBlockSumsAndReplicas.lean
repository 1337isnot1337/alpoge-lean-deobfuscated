/- Reading edition
Combines projection defects and dimension identities to transfer cone lower bounds through
block sums, rearrangements, and replication, including a binary entropy correction.
-/

module
public import P.Auxiliary.B.BlockDiagonalReplicationInvariance

@[expose] public section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
namespace ArithmeticModel
namespace ConeFamilies
variable {A : ArithmeticModel} {ι κ μ ν : Type} [Fintype ι] [Fintype κ] [Fintype μ] [Fintype ν] {α s s' : ℝ}

omit [Fintype ι] in
private theorem zero_fun_mem_sub (S : A.M.Sub ι) : (fun _ : ι => (0 : A.M.W)) ∈ S.1 := S.1.zero_mem

private theorem flat_blockSum2 (S : A.M.Sub ι) (T : A.M.Sub κ) : flat (blockSum2 S T) = T :=
  sub_ext fun x => by
    rw [mem_flat, mem_blockSum]
    simp [zero_fun_mem_sub]

private theorem projLeft_image_blockSum (S : A.M.Sub ι) (T : A.M.Sub κ) : sharp_inequalities_and_all_degrees (blockSum2 S T) = S :=
  sub_ext fun x => by
    rw [mem_fstProjection]
    constructor
    · rintro ⟨z, hz⟩
      exact ((mem_blockSum _ _ _).1 hz).1
    · intro hx
      exact ⟨0, (mem_blockSum _ _ _).2 ⟨hx, zero_fun_mem_sub T⟩⟩

private theorem dim_blockSum (S : A.M.Sub ι) (T : A.M.Sub κ) : FiniteRankModel.size2 (blockSum2 S T) = FiniteRankModel.size2 S + FiniteRankModel.size2 T := by
  have h := mass_flat_add_mass_complement (blockSum2 S T)
  rw [flat_blockSum2, projLeft_image_blockSum] at h
  linarith

theorem hasBound_sum {S : A.M.Sub ι} {T : A.M.Sub κ} (hS : A.HasConeLowerBound S α s) (hT : A.HasConeLowerBound T α s') :
    A.HasConeLowerBound (blockSum2 S T) α (s + s') := by
  have h1 : A.HasConeLowerBound (flat (blockSum2 S T)) α s' := by rw [flat_blockSum2]; exact hT
  have h2 : A.HasConeLowerBound (sharp_inequalities_and_all_degrees (blockSum2 S T)) α s := by rw [projLeft_image_blockSum]; exact hS
  exact (HasConeLowerBound.of_flat_and_projection h1 h2).mono (by linarith [ENNReal.toReal_nonneg (a := A.globalMapDefect (projLeft ι κ) (blockSum2 S T))])

def rearrangeSum (X : A.M.Sub (ι ⊕ κ)) (Y : A.M.Sub μ) (Z : A.M.Sub ν) : A.M.Sub ((ι ⊕ μ) ⊕ (κ ⊕ ν)) :=
  perm_matrix (Equiv.sumSumSumComm ι κ μ ν) (blockSum2 X (blockSum2 Y Z))

theorem mem_rearrangeSum_iff (X : A.M.Sub (ι ⊕ κ)) (Y : A.M.Sub μ) (Z : A.M.Sub ν) (x : ι ⊕ μ → A.M.W)
    (z : κ ⊕ ν → A.M.W) : Sum.elim x z ∈ (rearrangeSum X Y Z).1 ↔
      Sum.elim (fun i => x (.inl i)) (fun k => z (.inl k)) ∈ X.1 ∧ (fun m => x (.inr m)) ∈ Y.1 ∧
        (fun n => z (.inr n)) ∈ Z.1 := by
  have h : (fun j => Sum.elim x z (Equiv.sumSumSumComm ι κ μ ν (.inl j))) =
      Sum.elim (fun i => x (.inl i)) (fun k => z (.inl k)) := by
    funext j; cases j <;> rfl
  rw [rearrangeSum, mem_reindex, mem_blockSum, mem_blockSum, h]
  rfl

theorem flat_rearrangeSum (X : A.M.Sub (ι ⊕ κ)) (Y : A.M.Sub μ) (Z : A.M.Sub ν) :
    flat (rearrangeSum X Y Z) = blockSum2 (flat X) Z :=
  sub_ext fun z => by
    rw [mem_flat, mem_rearrangeSum_iff, mem_blockSum, mem_flat]
    simp [zero_fun_mem_sub]

theorem projection_rearrangeSum (X : A.M.Sub (ι ⊕ κ)) (Y : A.M.Sub μ) (Z : A.M.Sub ν) :
    sharp_inequalities_and_all_degrees (rearrangeSum X Y Z) = blockSum2 (sharp_inequalities_and_all_degrees X) Y :=
  sub_ext fun x => by
    rw [mem_fstProjection, mem_blockSum, mem_fstProjection]
    constructor
    · rintro ⟨z, hz⟩
      rw [mem_rearrangeSum_iff] at hz
      exact ⟨⟨fun k => z (.inl k), hz.1⟩, hz.2.1⟩
    · rintro ⟨⟨z, hz⟩, hy⟩
      refine ⟨Sum.elim z 0, ?_⟩
      rw [mem_rearrangeSum_iff]
      exact ⟨hz, hy, zero_fun_mem_sub Z⟩

private theorem globalMapDefect_projLeft_rearrangeSum (X : A.M.Sub (ι ⊕ κ)) (Y : A.M.Sub μ) (Z : A.M.Sub ν) :
    A.globalMapDefect (projLeft (ι ⊕ μ) (κ ⊕ ν)) (rearrangeSum X Y Z) = A.globalMapDefect (projLeft ι κ) X + A.globalMapDefect (projLeft μ ν) (blockSum2 Y Z) := by
  have e1 : ∀ i, Equiv.sumSumSumComm ι κ μ ν (.inl (.inl i)) = .inl (.inl i) := fun _ => rfl
  have e2 : ∀ i, Equiv.sumSumSumComm ι κ μ ν (.inl (.inr i)) = .inr (.inl i) := fun _ => rfl
  have hCommInrInl : ∀ i, Equiv.sumSumSumComm ι κ μ ν (.inr (.inl i)) = .inl (.inr i) := fun _ => rfl
  have hCommInrInr : ∀ i, Equiv.sumSumSumComm ι κ μ ν (.inr (.inr i)) = .inr (.inr i) := fun _ => rfl
  have h : ∀ k i, projLeft (ι ⊕ μ) (κ ⊕ ν) ((Equiv.refl _) k) (Equiv.sumSumSumComm ι κ μ ν i) =
      Matrix.fromBlocks (projLeft ι κ) 0 0 (projLeft μ ν) k i := by
    rintro (k | k) ((i | i) | (i | i)) <;> simp only [Equiv.refl_apply] <;>
      (first | rw [e1] | rw [e2] | rw [hCommInrInl] | rw [hCommInrInr]) <;> simp [projLeft, Matrix.fromBlocks] <;> split_ifs <;> simp_all
  rw [rearrangeSum, localDefect_reindex _ _ h, localDefect_fromBlocks]

theorem localDefect_le_rearrangeSum (X : A.M.Sub (ι ⊕ κ)) (Y : A.M.Sub μ) (Z : A.M.Sub ν) :
    A.globalMapDefect (projLeft ι κ) X ≤ A.globalMapDefect (projLeft _ _) (rearrangeSum X Y Z) := by
  rw [globalMapDefect_projLeft_rearrangeSum]
  exact le_self_add

theorem hasBound_sum_triple {X : A.M.Sub (ι ⊕ κ)} {Y : A.M.Sub μ} {Z : A.M.Sub ν} (hX : A.Generated X) (hY : A.Generated Y)
    (hDataZ : A.Generated Z) (hopen : A.HasConeLowerBound (blockSum2 (flat X) Z) α s') (hBlockConeLower : A.HasConeLowerBound (blockSum2 (sharp_inequalities_and_all_degrees X) Y) α s) :
    A.HasConeLowerBound (blockSum2 X (blockSum2 Y Z)) α (s + s' + A.tau2 (projLeft ι κ) X) := by
  have h1 : A.HasConeLowerBound (flat (rearrangeSum X Y Z)) α s' := by rw [flat_rearrangeSum]; exact hopen
  have h2 : A.HasConeLowerBound (sharp_inequalities_and_all_degrees (rearrangeSum X Y Z)) α s := by rw [projection_rearrangeSum]; exact hBlockConeLower
  have hfin : A.globalMapDefect (projLeft (ι ⊕ μ) (κ ⊕ ν)) (rearrangeSum X Y Z) ≠ ∞ := by
    rw [globalMapDefect_projLeft_rearrangeSum]
    exact ENNReal.add_ne_top.2 ⟨matrix_cost_ne_top_of_generated _ hX, matrix_cost_ne_top_of_generated _ (generated_direct_sum hY hDataZ)⟩
  have hle := ENNReal.toReal_mono hfin (localDefect_le_rearrangeSum X Y Z)
  rw [← tau_eq_toReal_extendedTau (matrix_cost_ne_top_of_generated _ hX)] at hle
  have h3 : A.HasConeLowerBound (rearrangeSum X Y Z) α (s + s' + A.tau2 (projLeft ι κ) X) :=
    (HasConeLowerBound.of_flat_and_projection h1 h2).mono (by linarith)
  exact (EquivariantBasisChanges.symm ⟨Equiv.sumSumSumComm ι κ μ ν, rfl⟩ : EquivariantBasisChanges (rearrangeSum X Y Z) (blockSum2 X (blockSum2 Y Z))).has_bound h3

theorem hasBound_projection_replicate {X : A.M.Sub (ι ⊕ κ)} (hX : A.Generated X) (hmid : A.HasConeLowerBound (blockSum2 (flat X) (sharp_inequalities_and_all_degrees X)) α s)
    (q : ℕ) :
    A.HasConeLowerBound (blockSum2 (sharp_inequalities_and_all_degrees X) (replicate2 q X)) α (α * FiniteRankModel.size2 (sharp_inequalities_and_all_degrees X) + q * (s + A.tau2 (projLeft ι κ) X)) := by
  induction q with
  | zero =>
    exact ((blockSum_empty_right_reindex (sharp_inequalities_and_all_degrees X) (replicate2 0 X)).symm.has_bound (HasConeLowerBound.self2 _ α)).mono (by simp)
  | succ q ih =>
    have hTransformedX : A.Generated (sharp_inequalities_and_all_degrees X) := generated_map _ hX
    have h1 := hasBound_sum_triple hX (generated_replicate q hX) hTransformedX hmid ih
    have hiso : EquivariantBasisChanges (blockSum2 X (blockSum2 (replicate2 q X) (sharp_inequalities_and_all_degrees X))) (blockSum2 (sharp_inequalities_and_all_degrees X) (replicate2 (q + 1) X)) :=
      ((blockSum_assoc_reindex X (replicate2 q X) (sharp_inequalities_and_all_degrees X)).symm.trans (blockSum_comm_reindex _ _)).trans
        ((EquivariantBasisChanges.refl2 _).blockSum2 (blockSum_copies_reindex_succ q X))
    exact (hiso.has_bound h1).mono (le_of_eq (by push_cast; ring))

theorem hasBound_replicate_succ {X : A.M.Sub (ι ⊕ κ)} (hX : A.Generated X) (hmid : A.HasConeLowerBound (blockSum2 (flat X) (sharp_inequalities_and_all_degrees X)) α s)
    (q : ℕ) : A.HasConeLowerBound (replicate2 (q + 1) X) α (α * FiniteRankModel.size2 X + q * s + (q + 1) * A.tau2 (projLeft ι κ) X) := by
  have h0 : A.HasConeLowerBound (blockSum2 (flat X) (replicate2 0 X)) α (α * FiniteRankModel.size2 (flat X)) :=
    (blockSum_empty_right_reindex (flat X) (replicate2 0 X)).symm.has_bound (HasConeLowerBound.self2 _ α)
  have h1 := hasBound_sum_triple hX (generated_replicate q hX) (generated_replicate 0 hX) h0 (hasBound_projection_replicate hX hmid q)
  have hiso : EquivariantBasisChanges (blockSum2 X (blockSum2 (replicate2 q X) (replicate2 0 X))) (replicate2 (q + 1) X) :=
    ((EquivariantBasisChanges.refl2 X).blockSum2 (blockSum_empty_right_reindex _ _)).trans (blockSum_copies_reindex_succ q X)
  have hXIdentity := mass_flat_add_mass_complement X
  exact (hiso.has_bound h1).mono (le_of_eq (by linear_combination (-α) * hXIdentity))

theorem hasBound_sub_binEntropy {θ : Type} [Fintype θ] {I : A.M.Sub ι} {K : A.M.Sub κ} {U : μ → A.M.Sub Unit}
    {S : A.M.Sub ν} {T : A.M.Sub θ} (hU : ∀ j, U j ∈ A.basicSubs) (hc : EquivariantBasisChanges (blockSum2 (blockSum2 I K) (LocalModels.productSub U)) (blockSum2 S T))
    (hl : FiniteRankModel.size2 K + FiniteRankModel.size2 I = FiniteRankModel.size2 S) (n : ℕ) (h : A.HasConeLowerBound (replicate2 n S) α s) :
    A.HasConeLowerBound (blockSum2 (replicate2 n K) (replicate2 n I)) α (s - n * ∑ j, Real.binEntropy (FiniteRankModel.size2 (U j))) := by
  have hT : FiniteRankModel.size2 T = ∑ j, FiniteRankModel.size2 (U j) := by
    have h' := hc.mass_eq
    simp only [dim_blockSum, rank_sigmaTensor] at h'
    linarith
  have h2 : A.HasConeLowerBound (blockSum2 (replicate2 n S) (replicate2 n T)) α (s + α * (n * FiniteRankModel.size2 T)) := by
    have h' := hasBound_sum h (HasConeLowerBound.self2 (replicate2 n T) α)
    rwa [mass_copies] at h'
  have hBlockSumToReplicate : EquivariantBasisChanges (blockSum2 (replicate2 n S) (replicate2 n T)) (replicate2 n (blockSum2 S T)) := (copies_blockSum_reindex n S T).symm
  have hReplicateBasisChange : EquivariantBasisChanges (replicate2 n (blockSum2 S T)) (replicate2 n (blockSum2 (blockSum2 I K) (LocalModels.productSub U))) := hc.symm.replicate2 n
  have hReplicateToBlockSum : EquivariantBasisChanges (replicate2 n (blockSum2 (blockSum2 I K) (LocalModels.productSub U))) (blockSum2 (replicate2 n (blockSum2 I K)) (replicate2 n (LocalModels.productSub U))) :=
    copies_blockSum_reindex n _ _
  have hReplicateToSwappedSum : EquivariantBasisChanges (replicate2 n (blockSum2 I K)) (blockSum2 (replicate2 n K) (replicate2 n I)) :=
    (copies_blockSum_reindex n I K).trans (blockSum_comm_reindex _ _)
  have hBlockSumBasisChange : EquivariantBasisChanges (blockSum2 (replicate2 n (blockSum2 I K)) (replicate2 n (LocalModels.productSub U)))
      (blockSum2 (blockSum2 (replicate2 n K) (replicate2 n I)) (replicate2 n (LocalModels.productSub U))) := hReplicateToSwappedSum.blockSum2 (EquivariantBasisChanges.refl2 _)
  have h3 := (hBlockSumToReplicate.trans (hReplicateBasisChange.trans (hReplicateToBlockSum.trans hBlockSumBasisChange))).has_bound h2
  rw [copies_sigmaTensor] at h3
  have h4 := HasConeLowerBound.remove_basic_tensor (U := fun p : μ × Fin n => U p.1) (fun p => hU p.1) h3
  refine h4.mono (le_of_eq ?_)
  simp only [weightedEntropyBound, Fintype.sum_prod_type, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, hT]
  ring

end ConeFamilies
end ArithmeticModel
end AuxiliaryTheory
