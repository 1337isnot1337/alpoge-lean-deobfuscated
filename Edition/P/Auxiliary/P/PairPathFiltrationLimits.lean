/- Reading edition
Constructs filtrations for pair-indexed paths by binary pullback limits and establishes
renaming invariance, Gaussian step intersections, disjoint addition and dimension
products.
-/

module

public import P.Auxiliary.B.BinaryPullbacksOfPartitionPathsPart2
import P.Auxiliary.G.GaussianPairContinuityAndCovariance
import P.Auxiliary.C.ColumnSpanDimensionBounds
import P.Auxiliary.L.LatticeExpressionClosure
import P.Auxiliary.F.FiltrationStepConvergence

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.BinaryToPair
open MetricCone PartitionPath ValuedLattice

variable {I : Finset CoordSlot} {x x' : PartitionPath CoordSlot}

theorem pull_top_path (k : ℕ) : (topPath : PartitionPath CoordSlot).pull k = topPath := by
  funext t
  by_cases ht : t ≤ 0
  · simp only [pull, topPath, F, ht, ite_true]
  · simp only [pull, topPath, F, ht, ite_false, ite_self]
    rfl

theorem imported_chain_pull (hx : x.ImportedChain) (k : ℕ) : (x.pull k).ImportedChain := let ⟨_, h⟩ := hx.1; (pull_chain_and_adapted k hx h).1

theorem comparable_self2 (h : x.Adapted2 I) : Comparable3 I x x :=
  ⟨h, h, fun s t => (le_total s t).imp (fun le => sup_le_sup_right (h.mono le) _)
    fun le => sup_le_sup_right (h.mono le) _⟩

theorem tendsto_norm_pull (hx : x.ImportedChain) : Tendsto (fun k => (x.pull k).norm) atTop (𝓝 x.norm) := by
  obtain ⟨I, h⟩ := hx.1
  have lim := (tendsto_quantileInner_pull hx hx (comparable_self2 h)).sqrt
  simpa only [← h.norm_sq_eq_pairing, fun k => (pull_chain_and_adapted k hx h).2.norm_sq_eq_pairing.symm, Real.sqrt_sq (PartitionPath.norm_nonneg2 _)] using lim

theorem abs_dim_column_span_sub_le {M : FiniteRankModel.{0} ℚ} {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ)
    (U V : κ → M.Sub Unit) : |FiniteRankModel.size2 (columnSpan v U) - FiniteRankModel.size2 (columnSpan v V)| ≤ ∑ i, dist2 (U i) (V i) := by
  have hColumnSpanDimSubLe : ∀ U V : κ → M.Sub Unit, FiniteRankModel.size2 (columnSpan v U) - FiniteRankModel.size2 (columnSpan v V) ≤ ∑ i, dist2 (U i) (V i) :=
    fun U V => (ColumnSpanTheory.dim_columnSpan_sub_le_sum_rel v U V).trans (Finset.sum_le_sum fun i _ => by
      rw [valDist_eq_rel_add_rel]; exact le_add_of_nonneg_right (rel_nonneg _ _))
  exact abs_sub_le_iff.2 ⟨hColumnSpanDimSubLe U V, by simpa only [valDist_comm] using hColumnSpanDimSubLe V U⟩

variable (m : PointModel BinaryIndex)

def limitFiltration (x : PartitionPath CoordSlot) : m.M.F := limUnder atTop fun k => m.F (x.pull k)

theorem tendsto_filtration_pull (hx : x.ImportedChain) : Tendsto (fun k => m.F (x.pull k)) atTop (𝓝 (limitFiltration m x)) :=
  haveI := Filtration2.importedComplete (L := m.M.Sub Unit)
  (m.cauchySeq_map_pull hx).tendsto_limUnder

theorem limit_filtration_top_path : limitFiltration m topPath = m.F topPath :=
  tendsto_nhds_unique (tendsto_filtration_pull m admissible_chain_closure.zero) (by simpa only [pull_top_path] using tendsto_const_nhds)

theorem val_step_limit_filtration (hx : x.ImportedChain) (ne : x ≠ topPath) (b : ℝ) : val ((limitFiltration m x).step b) = scaledGaussianTail x.norm b := by
  have pos : x.norm ≠ 0 := fun e => ne (hx.1.norm_eq_zero_iff2.1 e)
  refine Filtration2.val_step_eq_of_tendsto (L := m.M.Sub Unit) m.mass (tendsto_filtration_pull m hx)
    (continuous_iff_continuousAt.2 fun c =>
      (continuous_at_scaled_gaussian_tail pos c).comp (continuousAt_const.prodMk continuousAt_id)) (fun c => ?_) b
  refine ((continuous_at_scaled_gaussian_tail pos c).tendsto.comp
    ((tendsto_norm_pull hx).prodMk_nhds tendsto_const_nhds)).congr fun k => ?_
  exact (m.rep.val_step_embed admissible_chain_closure m.isModelIff (imported_chain_pull hx k) c).symm

structure PathApproximation (y : ℕ → PartitionPath BinaryIndex) (x : PartitionPath CoordSlot) : Prop where
  chain : x.ImportedChain
  tendsto : Tendsto (fun k => m.F (y k)) atTop (𝓝 (limitFiltration m x))
  zero : x = topPath → ∀ k, y k = topPath

theorem pull_path_approximation (hx : x.ImportedChain) : PathApproximation m (fun k => x.pull k) x :=
  ⟨hx, tendsto_filtration_pull m hx, fun e k => e ▸ pull_top_path k⟩

variable {m} in
theorem PathApproximation.tendsto_dist {y : ℕ → PartitionPath BinaryIndex} (h : PathApproximation m y x) (b : ℝ) :
    Tendsto (fun k => dist2 ((m.F (y k)).step b) ((limitFiltration m x).step b)) atTop (𝓝 0) := by
  by_cases e : x = PartitionPath.topPath
  · simpa only [h.zero e, e, limit_filtration_top_path, valDist_self] using tendsto_const_nhds
  refine Filtration2.tendsto_dist_step_of_continuousAt (L := m.M.Sub Unit) m.mass h.tendsto ?_
  simp only [val_step_limit_filtration m h.chain e]
  exact (continuous_at_scaled_gaussian_tail (fun n => e (h.chain.1.norm_eq_zero_iff2.1 n)) b).comp
    (continuousAt_const.prodMk continuousAt_id)

theorem exists_renamings_approximating_move {κ : Type} [Finite κ] {x : κ → PartitionPath CoordSlot} (hx : ∀ i, (x i).ImportedChain)
    {g : Equiv.Perm (Config CoordSlot)} (hg : IsLocalRenaming g) : ∃ h : ℕ → Equiv.Perm (Config BinaryIndex),
      (∀ k, IsLocalRenaming (h k)) ∧ ∀ i, PathApproximation m (fun k => ((x i).pull k).move (h k)) ((x i).move g) := by
  obtain ⟨I, hI⟩ := hg
  obtain ⟨I', on⟩ := exists_common_support x fun i => (hx i).1
  obtain ⟨h, reindex2, lim⟩ := m.exists_localRenaming_pull_tendsto (hI.mono (Finset.subset_union_left (s₂ := I')))
  have chain := fun i => admissible_chain_closure.move (hx i) ⟨I, hI⟩
  refine ⟨h, reindex2, fun i => ⟨chain i, (tendsto_filtration_pull m (chain i)).congr_dist
    (lim _ (hx i) ((on i).mono2 Finset.subset_union_right)), fun e k => ?_⟩⟩
  have : x i = PartitionPath.topPath := by
    rw [← (hx i).1.norm_eq_zero_iff2, ← (hx i).1.norm_move ⟨I, hI⟩, (chain i).1.norm_eq_zero_iff2, e]
  rw [this, pull_top_path, move_zero]

theorem tendsto_column_span_dimension {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ) {x : κ → PartitionPath CoordSlot}
    {y : κ → ℕ → PartitionPath BinaryIndex} (h : ∀ i, PathApproximation m (y i) (x i)) (a : κ → ℝ) :
    Tendsto (fun k => FiniteRankModel.size2 (columnSpan v fun i => (m.F (y i k)).step (a i))) atTop
      (𝓝 (FiniteRankModel.size2 (columnSpan v fun i => (limitFiltration m (x i)).step (a i)))) := by
  refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg)
    (fun k => abs_dim_column_span_sub_le v _ _) ?_)
  simpa using tendsto_finsetSum Finset.univ fun i _ => (h i).tendsto_dist (a i)

theorem column_span_dimension_move {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (x : κ → PartitionPath CoordSlot) (a : κ → ℝ)
    (g : Equiv.Perm (Config CoordSlot)) (hx : ∀ i, (x i).ImportedChain) (hg : IsLocalRenaming g) :
    FiniteRankModel.size2 (columnSpan v fun i => (limitFiltration m ((x i).move g)).step (a i)) =
      FiniteRankModel.size2 (columnSpan v fun i => (limitFiltration m (x i)).step (a i)) := by
  obtain ⟨h, reindex2, approx⟩ := exists_renamings_approximating_move m hx hg
  exact tendsto_nhds_unique ((tendsto_column_span_dimension m v approx a).congr fun k =>
    m.move v _ a (h k) (fun i => imported_chain_pull (hx i) k) (reindex2 k))
    (tendsto_column_span_dimension m v (fun i => pull_path_approximation m (hx i)) a)

theorem tendsto_dim_of_limit {ι : Type} [Fintype ι] (w : LatticeExpr ℚ ({x : PartitionPath CoordSlot // x.ImportedChain} × ℝ) ι) :
    Tendsto (fun k => FiniteRankModel.size2 (M := m.M) (w.eval (stepAt PartitionPath.ImportedChain fun x => m.F (x.pull k)))) atTop
      (𝓝 (FiniteRankModel.size2 (M := m.M) (w.eval (stepAt PartitionPath.ImportedChain (limitFiltration m))))) := by
  obtain ⟨l, hLimit⟩ := w.exists_list_dist_bound.{0}
  refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg)
    (fun k => (abs_val_sub_le_valDist (L := m.M.Sub ι) _ _).trans (hLimit _ _ _)) ?_)
  simpa [stepAt] using tendsto_list_sum l fun a _ => (pull_path_approximation m a.1.2).tendsto_dist a.2

theorem quantile_gram_factorization {N : Type} [SizedIndex N] [DecidableEq N] {I : Finset N} {x x' : PartitionPath N}
    (hc : Comparable3 I x x') : x.norm ^ 2 = quantileInner I x x ∧ x.norm * (quantileInner I x x' / x.norm) = quantileInner I x x' ∧
      (quantileInner I x x' / x.norm) ^ 2 + √(quantileInner I x' x' - (quantileInner I x x' / x.norm) ^ 2) ^ 2 = quantileInner I x' x' := by
  have root : √(quantileInner I x x) = x.norm := by rw [← hc.1.norm_sq_eq_pairing, Real.sqrt_sq x.norm_nonneg2]
  exact root ▸ gram_factorization_of_sq_le_mul (hc.1.norm_sq_eq_pairing ▸ sq_nonneg _) (hc.2.1.norm_sq_eq_pairing ▸ sq_nonneg _) (pairing_sq_le_mul_self hc.1 hc.2.1)

theorem tendsto_normalized_quantile_inner (hx : x.ImportedChain) (hx' : x'.ImportedChain) (hc : Comparable3 I x x') :
    Tendsto (fun k => quantileInner (CoordSlot.bitIndices k I) (x.pull k) (x'.pull k) / (x.pull k).norm) atTop
      (𝓝 (quantileInner I x x' / x.norm)) := by
  by_cases e : x.norm = 0
  · have zero : ∀ k, (x.pull k).norm = 0 := fun k => by
      rw [(imported_chain_pull hx k).1.norm_eq_zero_iff2, hx.1.norm_eq_zero_iff2.1 e, pull_top_path]
    simpa only [e, zero, div_zero] using tendsto_const_nhds
  · exact (tendsto_quantileInner_pull hx hx' hc).div (tendsto_norm_pull hx) e

theorem gaussian_step_intersections_limit : GaussianStepIntersections PartitionPath.ImportedChain (limitFiltration m) := by
  intro I x x' hx hx' hc p q r hp hq hr a b
  have law : ∀ k, Filtration2.jointMeasure (m.F (x.pull k)) (m.F (x'.pull k)) = gaussianPair _ _ _ := fun k =>
    have h := quantile_gram_factorization (comparable_pull k hx hx' hc)
    Filtration2.jointMeasure_unique _ _ fun a b => (gaussianPair_quadrant _ _ _ a b).trans (m.normal _ _ _ (imported_chain_pull hx k)
      (imported_chain_pull hx' k) (comparable_pull k hx hx' hc) _ _ _ h.1 h.2.1 h.2.2 a b).symm
  obtain ⟨h₁, h₂, h₃⟩ := quantile_gram_factorization hc
  rw [← gaussianPair_quadrant, gaussian_pair_eq_of_covariance_eq (hp.trans h₁.symm) (hq.trans h₂.symm) (hr.trans h₃.symm),
    ← FiniteRankModel.val_eq_dim, ← Filtration2.jointMeasure_Ici_prod_Ici]
  congr 1
  refine eq_of_quadrant_and_weak_limit (l := atTop) (fun k => Filtration2.jointMeasure (m.F (x.pull k)) (m.F (x'.pull k)))
    (fun a b => ?_) fun f hf bound => ?_
  · have word := tendsto_dim_of_limit m ((LatticeExpr.gen (⟨x, hx⟩, a)).inf (.gen (⟨x', hx'⟩, b)))
    simp only [LatticeExpr.eval, stepAt] at word
    simp only [Filtration2.jointMeasure_Ici_prod_Ici]
    exact word
  · have hLaw := tendsto_normalized_quantile_inner hx hx' hc
    simp only [law]
    exact tendsto_integral_gaussian_pair (tendsto_norm_pull hx) hLaw
      ((tendsto_quantileInner_pull hx' hx' (comparable_self2 hc.2.1)).sub (hLaw.pow 2)).sqrt hf bound

theorem limit_filtration_add_of_disjoint (I I' : Finset CoordSlot) (x x' : PartitionPath CoordSlot) (hx : x.ImportedChain) (hx' : x'.ImportedChain) (on : x.Adapted2 I)
    (hGenerated : x'.Adapted2 I') (hd : Disjoint I I') : limitFiltration m (x.add x') = limitFiltration m x ⊞₂ limitFiltration m x' := by
  refine tendsto_nhds_unique (tendsto_filtration_pull m (admissible_chain_closure.add hx hx' on hGenerated hd))
    (((continuous_box.tendsto _).comp ((tendsto_filtration_pull m hx).prodMk_nhds (tendsto_filtration_pull m hx'))).congr fun k => ?_)
  rw [pull_add]
  exact (m.add _ _ _ _ (imported_chain_pull hx k) (imported_chain_pull hx' k) (pull_chain_and_adapted k hx on).2 (pull_chain_and_adapted k hx' hGenerated).2
    (disjoint_binary_index_sets k hd k)).symm

theorem disjoint_dimension_product_limit : DisjointDimensionProduct PartitionPath.ImportedChain (limitFiltration m) := by
  intro I I' hd ι κ _ _ S T hS hT
  obtain ⟨w, rfl, on⟩ := exists_expr_of_generated hS
  obtain ⟨w', rfl, hGenerated⟩ := exists_expr_of_generated hT
  obtain ⟨v, hVSpec⟩ := w.exists_vectorTimesRow w'
  have step : ∀ k {A : Finset CoordSlot} (x : PartitionPath CoordSlot) (a : ℝ), x.ImportedChain → x.Adapted2 A →
      (m.F (x.pull k)).step a ∈ supportedSteps PartitionPath.ImportedChain m.F (CoordSlot.bitIndices k A) :=
    fun k _ x a hx hA => ⟨_, a, imported_chain_pull hx k, (pull_chain_and_adapted k hx hA).2, rfl⟩
  have lim := tendsto_dim_of_limit m v
  rw [hVSpec m.M.toSubmoduleModel] at lim
  refine tendsto_nhds_unique (lim.congr fun k => ?_) ((tendsto_dim_of_limit m w).mul (tendsto_dim_of_limit m w'))
  rw [hVSpec m.M.toSubmoduleModel]
  exact m.prod _ _ (disjoint_binary_index_sets k hd k) _ _ (on _ _ _ (step k)) (hGenerated _ _ _ (step k))

end AuxiliaryTheory.BinaryToPair
