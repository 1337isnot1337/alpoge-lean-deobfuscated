/- Reading edition
Studies pulling partition paths back along refined pair indices, showing that imported and
adapted chains, disjointness, comparability and quantile inner products are preserved,
with convergence statements for point models and renamings.
-/

module
public import P.Analytic.S.SingleModuleReexportC
public import P.Auxiliary.B.BinaryApproximationDualCore
import P.Auxiliary.P.PullbackPathsAndEntropyContinuity

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
open MetricCone CompleteCATZeroSpace
set_option warn.classDefReducibility false
universe u

namespace PartitionPath
variable {I I' : Finset CoordSlot} {x x' : PartitionPath CoordSlot} (k : ℕ)
set_option linter.unusedVariables false in
theorem pull_chain_and_adapted (hx : x.ImportedChain) (h : x.Adapted2 I) : (x.pull k).ImportedChain ∧ (x.pull k).Adapted2 (CoordSlot.bitIndices k I) :=
  BinaryEncoding.pull_chain_and_adapted k h
theorem disjoint_binary_index_sets (h : Disjoint I I') (k' : ℕ) : Disjoint (CoordSlot.bitIndices k I) (CoordSlot.bitIndices k' I') := by
  refine Finset.disjoint_left.2 fun b hb hb' => ?_
  obtain ⟨n, hn, j, -, rfl⟩ := BinaryEncoding.mem_bitIndices.1 hb
  obtain ⟨n', hn', j', -, e⟩ := BinaryEncoding.mem_bitIndices.1 hb'
  obtain ⟨rfl, -⟩ := BinaryEncoding.bitIndex_injective e
  exact Finset.disjoint_left.1 h hn hn'
theorem pull_add (x x' : PartitionPath CoordSlot) : (x.add x').pull k = (x.pull k).add (x'.pull k) := by
  funext t
  by_cases ht : t ≤ 0 <;> simp [PartitionPath.pull, PartitionPath.add, ht]
  rfl

private theorem pull_apply_of_pos {x : PartitionPath CoordSlot} {t : ℝ} (ht : 0 < t) :
    x.pull k t = Setoid.comap (CoordSlot.approx k) (x t) := by
  simp only [PartitionPath.pull, not_le.2 ht, ↓reduceIte]

private theorem joinAt_nonpos_le_joinAt {J : Finset BinaryIndex} {y z : PartitionPath BinaryIndex} (hy : y.ImportedChain) {s : ℝ}
    (hs : s ≤ 0) (hz : z.ImportedChain) (hzJ : z.Adapted2 J) (t : ℝ) : y.joinAt J s ≤ z.joinAt J t := by
  rw [BinaryEncoding.join_at_of_nonpos hy hs]
  rcases le_or_gt t 0 with ht | ht
  · rw [BinaryEncoding.join_at_of_nonpos hz ht]
  · exact (BinaryEncoding.join_at_of_pos hzJ ht).symm ▸ hzJ.pos t ht

set_option linter.unusedVariables false in
theorem comparable_pull (hx : x.ImportedChain) (hx' : x'.ImportedChain) (h : Comparable3 I x x') :
    Comparable3 (CoordSlot.bitIndices k I) (x.pull k) (x'.pull k) := by
  obtain ⟨hI, hI', hc⟩ := h
  obtain ⟨c, hIndexJ⟩ := BinaryEncoding.pull_chain_and_adapted k hI
  obtain ⟨c', hJ'⟩ := BinaryEncoding.pull_chain_and_adapted k hI'
  refine ⟨hIndexJ, hJ', fun s t => ?_⟩
  rcases le_or_gt s 0 with hs | hs
  · exact Or.inl (joinAt_nonpos_le_joinAt c hs c' hJ' t)
  rcases le_or_gt t 0 with ht | ht
  · exact Or.inr (joinAt_nonpos_le_joinAt c' ht c hIndexJ s)
  rw [BinaryEncoding.join_at_of_pos hIndexJ hs, BinaryEncoding.join_at_of_pos hJ' ht, pull_apply_of_pos k hs, pull_apply_of_pos k ht]
  have e := hc s t
  rw [BinaryEncoding.join_at_of_pos hI hs, BinaryEncoding.join_at_of_pos hI' ht] at e
  exact e.imp (fun e => BinaryEncoding.comap_mono2 _ e) (fun e => BinaryEncoding.comap_mono2 _ e)
theorem tendsto_quantileInner_pull (hx : x.ImportedChain) (hx' : x'.ImportedChain) (h : Comparable3 I x x') :
    Tendsto (fun k => quantileInner (CoordSlot.bitIndices k I) (x.pull k) (x'.pull k)) atTop (𝓝 (quantileInner I x x')) :=
  BinaryEncoding.tendsto_quantileInner_pull hx hx' h.1 h.2.1
end PartitionPath

theorem PointModel.cauchySeq_map_pull (m : PointModel BinaryIndex) {x : PartitionPath CoordSlot} (hx : x.ImportedChain) :
    CauchySeq fun k => m.F (x.pull k) := by
  obtain ⟨I, hI⟩ := hx.1
  refine Metric.cauchySeq_iff'.2 fun ε hε => ?_
  obtain ⟨δ, hδ, hF⟩ := BinaryEncoding.dist_pullback_small_of_mismatch m hI (half_pos hε)
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt ((∑ n ∈ I, SizedIndex.size n : ℝ) / δ) one_lt_two
  refine ⟨k, fun n hn => ?_⟩
  have hIndexJ : CoordSlot.bitIndices k I ⊆ CoordSlot.bitIndices n I := BinaryEncoding.bitIndices_mono hn subset_rfl
  rw [div_lt_iff₀ hδ] at hk
  rw [BinaryEncoding.pull_eq_approx, BinaryEncoding.pull_eq_approx, dist_comm]
  refine lt_of_le_of_lt (hF (CoordSlot.bitIndices n I) (CoordSlot.approx k) (CoordSlot.approx n)
    (BinaryEncoding.agreeOn_le_comap_approx hIndexJ) (BinaryEncoding.agreeOn_le_comap_approx subset_rfl)
    ((BinaryEncoding.prob_not_agreeOn_le hn hIndexJ).trans ?_)) (half_lt_self hε)
  rw [div_le_iff₀ (by positivity)]
  linarith
theorem PointModel.exists_localRenaming_pull_tendsto (m : PointModel BinaryIndex) {I : Finset CoordSlot} {g : Equiv.Perm (Config CoordSlot)}
    (hg : Renaming g I) : ∃ h : ℕ → Equiv.Perm (Config BinaryIndex), (∀ k, IsLocalRenaming (h k)) ∧
      ∀ x : PartitionPath CoordSlot, x.ImportedChain → x.Adapted2 I →
        Tendsto (fun k => dist (m.F ((x.move g).pull k)) (m.F ((x.pull k).move (h k)))) atTop (𝓝 0) := by
  obtain ⟨h, hh, hlim⟩ := BinaryEncoding.exists_binary_renamings_approx hg
  refine ⟨h, fun k => ⟨_, hh k⟩, fun x _ hx => Metric.tendsto_atTop.2 fun ε hε => ?_⟩
  obtain ⟨δ, hδ, hF⟩ := BinaryEncoding.dist_pullback_small_of_mismatch m hx (half_pos hε)
  obtain ⟨K, hK⟩ := Metric.tendsto_atTop.1 hlim δ hδ
  refine ⟨K, fun k hk => ?_⟩
  have e₁ : (x.move g).pull k = BinaryEncoding.pullbackPath (g.symm ∘ CoordSlot.approx k) x := rfl
  rw [e₁, BinaryEncoding.pull_eq_approx, BinaryEncoding.move_pullback_path, Real.dist_0_eq_abs,
    abs_of_nonneg dist_nonneg]
  refine lt_of_le_of_lt (hF (CoordSlot.bitIndices k I) _ _ (fun ω ω' hω => ?_) (fun ω ω' hω => ?_) ?_)
    (half_lt_self hε)
  · exact (Renaming.inv2 hg).2 _ _ (BinaryEncoding.agreeOn_le_comap_approx subset_rfl hω)
  · exact BinaryEncoding.agreeOn_le_comap_approx subset_rfl ((Renaming.inv2 (hh k)).2 _ _ hω)
  · exact (le_abs_self _).trans (by simpa using (hK k hk).le)

end AuxiliaryTheory
