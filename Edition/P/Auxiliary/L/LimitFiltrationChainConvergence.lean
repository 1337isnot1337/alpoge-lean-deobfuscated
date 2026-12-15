/- Reading edition
Defines the limit filtration of a chain as the limit of pulled filtrations, proves
convergence of dimensions and lattice expressions, and verifies Gaussian and product
structure for the limit.
-/

module
public import P.Auxiliary.P.PartitionPathPullbackLimits
import P.Auxiliary.G.GaussianPairMeasureContinuity
import P.Auxiliary.C.ColumnSpanDimensionTheory
import P.Auxiliary.L.LatticeExpressionClosurePart2
import P.Auxiliary.F.FiltrationStepConvergenceAtContinuity

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.GramFactorization
open MetricCone PartitionPath ValuedLattice

variable {I : Finset CoordSlot} {x x' : PartitionPath CoordSlot}

theorem pull_top_path (k : ℕ) : (topPath : PartitionPath CoordSlot).pull k = topPath := by
  funext t
  simp only [PartitionPath.pull, PartitionPath.topPath, PartitionPath.F]
  split_ifs
  · rfl
  all_goals exact Setoid.ext fun _ _ => by simp [Setoid.comap_rel]

theorem imported_chain_pull (hx : x.ImportedChain) (k : ℕ) : (x.pull k).ImportedChain :=
  (pull_chain_and_adapted k hx hx.1.choose_spec).1

private theorem comparable_self_aux {N : Type} [SizedIndex N] [DecidableEq N] {I : Finset N} {y : PartitionPath N}
    (h : y.Adapted2 I) : Comparable3 I y y := by
  simpa only [h.lift_zero] using (h.compatible_lifts_and_steps le_rfl le_rfl).1

theorem comparable_self2 (h : x.Adapted2 I) : Comparable3 I x x := comparable_self_aux h

theorem tendsto_norm_pull (hx : x.ImportedChain) : Tendsto (fun k => (x.pull k).norm) atTop (𝓝 x.norm) := by
  obtain ⟨I, hI⟩ := hx.1
  have lim := (tendsto_quantileInner_pull hx hx (comparable_self2 hI)).sqrt
  rw [← hI.norm_sq_eq_pairing, Real.sqrt_sq (PartitionPath.norm_nonneg2 x)] at lim
  refine lim.congr fun k => ?_
  rw [← (pull_chain_and_adapted k hx hI).2.norm_sq_eq_pairing, Real.sqrt_sq (PartitionPath.norm_nonneg2 _)]

theorem abs_dim_column_span_sub_le {M : FiniteRankModel.{0} ℚ} {ρ κ : Type} [Fintype ρ] [Fintype κ]
    (v : Matrix ρ κ ℤ)
    (U V : κ → M.Sub Unit) : |FiniteRankModel.size2 (columnSpan v U) - FiniteRankModel.size2 (columnSpan v V)| ≤ ∑ i,
        dist2 (U i) (V i) := by
  have h1 := ColumnSpan.dim_columnSpan_sub_le_sum_rel v U V
  have h2 := ColumnSpan.dim_columnSpan_sub_le_sum_rel v V U
  have s : ∑ i, dist2 (U i) (V i) = ∑ i, ValuedLattice.rel (U i) (V i) + ∑ i, ValuedLattice.rel (V i) (U i) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => valDist_eq_rel_add_rel _ _
  have n1 : 0 ≤ ∑ i, ValuedLattice.rel (U i) (V i) := Finset.sum_nonneg fun i _ => rel_nonneg _ _
  have hRelSumNonneg : 0 ≤ ∑ i, ValuedLattice.rel (V i) (U i) := Finset.sum_nonneg fun i _ => rel_nonneg _ _
  rw [abs_sub_le_iff]
  constructor <;> linarith

variable (m : PointModel BinaryIndex)

def limitFiltration (x : PartitionPath CoordSlot) : m.M.F := limUnder atTop fun k => m.F (x.pull k)

theorem tendsto_filtration_pull (hx : x.ImportedChain) : Tendsto (fun k => m.F (x.pull k)) atTop (𝓝 (limitFiltration m x)) :=
  tendsto_nhds_limUnder (cauchySeq_tendsto_of_complete (m.cauchySeq_map_pull hx))

theorem limit_filtration_top_path : limitFiltration m topPath = m.F topPath := by
  simp only [limitFiltration, pull_top_path]
  exact tendsto_const_nhds.limUnder_eq

private theorem dim_step_eq_gaussian_tail {y : PartitionPath BinaryIndex} (hy : y.ImportedChain) (b : ℝ) :
    FiniteRankModel.size2 ((m.F y).step b) = scaledGaussianTail y.norm b := by
  obtain ⟨J, hJSpec⟩ := hy.1
  have h := m.normal J y y hy hy (comparable_self_aux hJSpec) y.norm y.norm 0 hJSpec.norm_sq_eq_pairing
    (by rw [← sq, hJSpec.norm_sq_eq_pairing]) (by rw [hJSpec.norm_sq_eq_pairing]; ring) b b
  rw [inf_idem] at h
  rw [h, gaussianQuadrant, scaledGaussianTail]
  have e : {z : ℝ × ℝ | b ≤ y.norm * z.1 ∧ b ≤ y.norm * z.1 + 0 * z.2} =
      {z : ℝ | b ≤ y.norm * z} ×ˢ Set.univ := by
    ext z
    simp
  rw [e, measureReal_prod_prod, probReal_univ, mul_one]

theorem val_step_limit_filtration (hx : x.ImportedChain) (ne : x ≠ topPath) (b : ℝ) : val ((limitFiltration m x).step b) =
    scaledGaussianTail x.norm b := by
  have hm : mass2 (m.M.Sub Unit) = 1 := m.mass
  have hd : x.norm ≠ 0 := fun h => ne ((hx.1.norm_eq_zero_iff2).1 h)
  refine Filtration2.val_step_eq_of_tendsto hm (tendsto_filtration_pull m hx) ?_ (fun c => ?_) b
  · exact continuous_iff_continuousAt.2 fun c =>
      (continuous_at_scaled_gaussian_tail hd c).comp (continuousAt_const.prodMk continuousAt_id)
  · have := (continuous_at_scaled_gaussian_tail hd c).tendsto.comp
      ((tendsto_norm_pull hx).prodMk_nhds tendsto_const_nhds)
    exact this.congr fun k => (dim_step_eq_gaussian_tail m (imported_chain_pull hx k) c).symm

structure PathApproximation (y : ℕ → PartitionPath BinaryIndex) (x : PartitionPath CoordSlot) : Prop where
  chain : x.ImportedChain
  tendsto : Tendsto (fun k => m.F (y k)) atTop (𝓝 (limitFiltration m x))
  zero : x = topPath → ∀ k, y k = topPath

theorem pull_path_approximation (hx : x.ImportedChain) : PathApproximation m (fun k => x.pull k) x :=
  ⟨hx, tendsto_filtration_pull m hx, fun h k => by rw [h, pull_top_path]⟩

variable {m} in
theorem PathApproximation.tendsto_dist {y : ℕ → PartitionPath BinaryIndex} (h : PathApproximation m y x) (b : ℝ) :
    Tendsto (fun k => dist2 ((m.F (y k)).step b) ((limitFiltration m x).step b)) atTop (𝓝 0) := by
  by_cases hz : x = PartitionPath.topPath
  · subst hz
    simp only [h.zero rfl, limit_filtration_top_path, valDist_self, tendsto_const_nhds]
  have hd : x.norm ≠ 0 := fun e => hz ((h.chain.1.norm_eq_zero_iff2).1 e)
  have hm : mass2 (m.M.Sub Unit) = 1 := m.mass
  refine Filtration2.tendsto_dist_step_of_continuousAt hm h.tendsto ?_
  have e : (fun c => val ((limitFiltration m x).step c)) = fun c => scaledGaussianTail x.norm c :=
    funext (val_step_limit_filtration m h.chain hz)
  rw [e]
  exact (continuous_at_scaled_gaussian_tail hd b).comp (continuousAt_const.prodMk continuousAt_id)

theorem exists_renamings_approximating_move {κ : Type} [Finite κ] {x : κ → PartitionPath CoordSlot} (hx : ∀ i, (x i).ImportedChain)
    {g : Equiv.Perm (Config CoordSlot)} (hg : IsLocalRenaming g) : ∃ h : ℕ → Equiv.Perm (Config BinaryIndex),
      (∀ k, IsLocalRenaming (h k)) ∧ ∀ i,
          PathApproximation m (fun k => ((x i).pull k).move (h k)) ((x i).move g) := by
  obtain ⟨I₀, hI₀⟩ := hg
  obtain ⟨I, hI⟩ := exists_common_support x fun i => (hx i).1
  obtain ⟨h, hh, lim⟩ := m.exists_localRenaming_pull_tendsto (hI₀.mono (Finset.subset_union_left (s₂ := I)))
  refine ⟨h, hh, fun i => ?_⟩
  have hxg : ((x i).move g).ImportedChain := chainClosure_importedChain.move (hx i) ⟨I₀, hI₀⟩
  refine ⟨hxg, (tendsto_filtration_pull m hxg).congr_dist
      (lim (x i) (hx i) ((hI i).mono2 Finset.subset_union_right)), ?_⟩
  intro e k
  have : x i = topPath := ((hx i).1.norm_eq_zero_iff2).1 (by
    rw [← (hx i).1.norm_move ⟨I₀, hI₀⟩, e, norm_zero2])
  simp only [this, pull_top_path, move_zero]

theorem tendsto_column_span_dimension {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ)
    {x : κ → PartitionPath CoordSlot}
    {y : κ → ℕ → PartitionPath BinaryIndex} (h : ∀ i, PathApproximation m (y i) (x i)) (a : κ → ℝ) :
    Tendsto (fun k => FiniteRankModel.size2 (columnSpan v fun i => (m.F (y i k)).step (a i))) atTop
      (𝓝 (FiniteRankModel.size2 (columnSpan v fun i => (limitFiltration m (x i)).step (a i)))) := by
  rw [tendsto_iff_dist_tendsto_zero]
  have lim := tendsto_finsetSum Finset.univ fun i _ => (h i).tendsto_dist (a i)
  rw [Finset.sum_const_zero] at lim
  exact squeeze_zero (fun _ => dist_nonneg) (fun k => (Real.dist_eq _ _).trans_le
    (abs_dim_column_span_sub_le v _ _)) lim

theorem column_span_dimension_move {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (x : κ → PartitionPath CoordSlot)
    (a : κ → ℝ)
    (g : Equiv.Perm (Config CoordSlot)) (hx : ∀ i, (x i).ImportedChain) (hg : IsLocalRenaming g) :
    FiniteRankModel.size2 (columnSpan v fun i => (limitFiltration m ((x i).move g)).step (a i)) =
      FiniteRankModel.size2 (columnSpan v fun i => (limitFiltration m (x i)).step (a i)) := by
  obtain ⟨h, hh, ap⟩ := exists_renamings_approximating_move m hx hg
  refine tendsto_nhds_unique (tendsto_column_span_dimension m v ap a) ?_
  refine (tendsto_column_span_dimension m v (fun i => pull_path_approximation m (hx i)) a).congr fun k => ?_
  exact (m.move v (fun i => (x i).pull k) a (h k) (fun i => imported_chain_pull (hx i) k) (hh k)).symm

private theorem dist_inf_inf_le_add3 {L : Type*} [Lattice L] [ValuedLattice L] (A A' B B' : L) :
    dist2 (A ⊓ B) (A' ⊓ B') ≤ dist2 A A' + dist2 B B' := by
  have e : dist2 (A' ⊓ B) (A' ⊓ B') ≤ dist2 B B' := by
    rw [inf_comm A', inf_comm A']
    exact valDist_inf_le _ _ _
  linarith [valDist_triangle (A ⊓ B) (A' ⊓ B) (A' ⊓ B'), valDist_inf_le A A' B]

private theorem dist_sup_sup_le_add3 {L : Type*} [Lattice L] [ValuedLattice L] (A A' B B' : L) :
    dist2 (A ⊔ B) (A' ⊔ B') ≤ dist2 A A' + dist2 B B' := by
  have e : dist2 (A' ⊔ B) (A' ⊔ B') ≤ dist2 B B' := by
    rw [sup_comm A', sup_comm A']
    exact valDist_sup_le _ _ _
  linarith [valDist_triangle (A ⊔ B) (A' ⊔ B) (A' ⊔ B'), valDist_sup_le A A' B]

private theorem abs_val_sub_le_dist2 {L : Type*} [Lattice L] [ValuedLattice L] (A B : L) : |val A - val B| ≤
    dist2 A B := by
  rw [abs_sub_le_iff, dist2]
  constructor <;> linarith [val_mono (le_sup_left : A ≤ A ⊔ B), val_mono (le_sup_right : B ≤ A ⊔ B),
    val_mono (inf_le_left : A ⊓ B ≤ A), val_mono (inf_le_right : A ⊓ B ≤ B)]

private theorem tendsto_zero_of_le_add {f g h : ℕ → ℝ} (hf : ∀ k, 0 ≤ f k) (le : ∀ k, f k ≤ g k + h k)
    (hg : Tendsto g atTop (𝓝 0)) (hh : Tendsto h atTop (𝓝 0)) : Tendsto f atTop (𝓝 0) := by
  have lim := hg.add hh
  rw [add_zero] at lim
  exact squeeze_zero hf le lim

private theorem tendsto_dist_eval_lattice_expr {ι : Type} [Fintype ι] (w : LatticeExpr ℚ ({x : PartitionPath CoordSlot // x.ImportedChain} × ℝ) ι) :
    Tendsto (fun k => dist2 (w.eval (M := m.M.toSubmoduleModel) (stepAt PartitionPath.ImportedChain fun x => m.F (x.pull k)))
      (w.eval (stepAt PartitionPath.ImportedChain (limitFiltration m)))) atTop (𝓝 0) := by
  induction w with
  | gen p => exact (pull_path_approximation m p.1.2).tendsto_dist p.2
  | bot ι => simp only [LatticeExpr.eval, valDist_self, tendsto_const_nhds]
  | inf w w' ih ih' =>
    exact tendsto_zero_of_le_add (fun _ => valDist_nonneg _ _) (fun _ => dist_inf_inf_le_add3 _ _ _ _) ih ih'
  | sup w w' ih ih' =>
    exact tendsto_zero_of_le_add (fun _ => valDist_nonneg _ _) (fun _ => dist_sup_sup_le_add3 _ _ _ _) ih ih'
  | map t w ih => exact squeeze_zero (fun _ => valDist_nonneg _ _) (fun _ => FiniteRankModel.dist_map_le2 t _ _) ih
  | comap t w ih => exact squeeze_zero (fun _ => valDist_nonneg _ _) (fun _ => FiniteRankModel.dist_comap_le t _ _) ih

theorem tendsto_dim_of_limit {ι : Type} [Fintype ι] (w : LatticeExpr ℚ ({x : PartitionPath CoordSlot // x.ImportedChain} × ℝ) ι) :
    Tendsto (fun k => FiniteRankModel.size2 (M := m.M)
        (w.eval (stepAt PartitionPath.ImportedChain fun x => m.F (x.pull k)))) atTop
      (𝓝 (FiniteRankModel.size2 (M := m.M) (w.eval (stepAt PartitionPath.ImportedChain (limitFiltration m))))) := by
  rw [tendsto_iff_dist_tendsto_zero]
  exact squeeze_zero (fun _ => dist_nonneg) (fun k => (Real.dist_eq _ _).trans_le (by
    rw [← FiniteRankModel.val_eq_dim, ← FiniteRankModel.val_eq_dim]; exact abs_val_sub_le_dist2 _ _)) (tendsto_dist_eval_lattice_expr m w)

theorem quantile_gram_factorization {N : Type} [SizedIndex N] [DecidableEq N] {I : Finset N} {x x' : PartitionPath N}
    (hc : Comparable3 I x x') : x.norm ^ 2 = quantileInner I x x ∧ x.norm * (quantileInner I x x' / x.norm) =
        quantileInner I x x' ∧
      (quantileInner I x x' / x.norm) ^ 2 + √(quantileInner I x' x' - (quantileInner I x x' / x.norm) ^ 2) ^ 2 =
          quantileInner I x' x' := by
  have hA := hc.1.norm_sq_eq_pairing
  have hC := hc.2.1.norm_sq_eq_pairing
  rw [← Real.sqrt_sq (PartitionPath.norm_nonneg2 x), hA]
  exact gram_factorization_of_sq_le_mul (hA ▸ sq_nonneg _) (hC ▸ sq_nonneg _) (pairing_sq_le_mul_self hc.1 hc.2.1)

theorem tendsto_normalized_quantile_inner (hx : x.ImportedChain) (hx' : x'.ImportedChain) (hc : Comparable3 I x x') :
    Tendsto (fun k => quantileInner (CoordSlot.bitIndices k I) (x.pull k) (x'.pull k) / (x.pull k).norm) atTop
      (𝓝 (quantileInner I x x' / x.norm)) := by
  by_cases h0 : x.norm = 0
  · obtain rfl : x = topPath := (hx.1.norm_eq_zero_iff2).1 h0
    simp only [pull_top_path, norm_zero2, div_zero]
    exact tendsto_const_nhds
  · exact (tendsto_quantileInner_pull hx hx' hc).div (tendsto_norm_pull hx) h0

private theorem tendsto_val_inf_of_dist {L : Type*} [Lattice L] [ValuedLattice L] {U V : ℕ → L} {U' V' : L}
    (hU : Tendsto (fun k => dist2 (U k) U') atTop (𝓝 0))
        (hV : Tendsto (fun k => dist2 (V k) V') atTop (𝓝 0)) :
    Tendsto (fun k => val (U k ⊓ V k)) atTop (𝓝 (val (U' ⊓ V'))) := by
  rw [tendsto_iff_dist_tendsto_zero]
  exact tendsto_zero_of_le_add (fun _ => dist_nonneg)
    (fun k => ((Real.dist_eq _ _).trans_le (abs_val_sub_le_dist2 _ _)).trans
        (dist_inf_inf_le_add3 _ _ _ _)) hU hV

theorem gaussian_step_intersections_limit : GaussianStepIntersections PartitionPath.ImportedChain (limitFiltration m) := by
  intro I x x' hx hx' hc p q r hp hq hr a b
  obtain ⟨c₁, c₂, c₃⟩ := quantile_gram_factorization hc
  rw [← gaussianPair_quadrant, gaussian_pair_eq_of_covariance_eq (hp.trans c₁.symm) (hq.trans c₂.symm)
      (hr.trans c₃.symm)]
  have corner : ∀ k a b, val ((m.F (x.pull k)).step a ⊓ (m.F (x'.pull k)).step b) =
      gaussianQuadrant (x.pull k).norm (quantileInner (CoordSlot.bitIndices k I) (x.pull k) (x'.pull k)
          / (x.pull k).norm)
        √(quantileInner (CoordSlot.bitIndices k I) (x'.pull k) (x'.pull k) -
          (quantileInner (CoordSlot.bitIndices k I) (x.pull k) (x'.pull k) / (x.pull k).norm) ^ 2) a b :=
              fun k a b => by
    have hk := comparable_pull k hx hx' hc
    obtain ⟨d₁, d₂, d₃⟩ := quantile_gram_factorization hk
    exact m.normal _ _ _ (imported_chain_pull hx k) (imported_chain_pull hx' k) hk _ _ _ d₁ d₂ d₃ a b
  have hq' := tendsto_normalized_quantile_inner hx hx' hc
  have hr' := ((tendsto_quantileInner_pull hx' hx' (comparable_self2 hc.2.1)).sub (hq'.pow 2)).sqrt
  have law : Filtration2.jointMeasure (limitFiltration m x) (limitFiltration m x') = gaussianPair x.norm (quantileInner I x x' / x.norm)
      √(quantileInner I x' x' - (quantileInner I x x' / x.norm) ^ 2) := by
    refine eq_of_quadrant_and_weak_limit (fun k => gaussianPair _ _ _) (fun a b => ?_)
      (fun f hf hfCond => tendsto_integral_gaussian_pair (tendsto_norm_pull hx) hq' hr' hf hfCond)
    simp only [Filtration2.jointMeasure_Ici_prod_Ici, gaussianPair_quadrant, ← corner]
    exact tendsto_val_inf_of_dist ((pull_path_approximation m hx).tendsto_dist a) ((pull_path_approximation m hx').tendsto_dist b)
  rw [← law, Filtration2.jointMeasure_Ici_prod_Ici]
  rfl

theorem limit_filtration_add_of_disjoint (I I' : Finset CoordSlot) (x x' : PartitionPath CoordSlot) (hx : x.ImportedChain) (hx' : x'.ImportedChain)
    (on : x.Adapted2 I)
    (hOnOther : x'.Adapted2 I') (hd : Disjoint I I') : limitFiltration m (x.add x') = limitFiltration m x ⊞₂ limitFiltration m x' := by
  refine tendsto_nhds_unique (tendsto_filtration_pull m (chainClosure_importedChain.add hx hx' on hOnOther hd)) ?_
  refine ((MetricCone.continuous_box.tendsto _).comp
      ((tendsto_filtration_pull m hx).prodMk_nhds (tendsto_filtration_pull m hx'))).congr
    fun k => ?_
  obtain ⟨c, o⟩ := pull_chain_and_adapted k hx on
  obtain ⟨c', o'⟩ := pull_chain_and_adapted k hx' hOnOther
  rw [Function.comp_apply, pull_add, m.add _ _ _ _ c c' o o' (disjoint_binary_index_sets k hd k)]

theorem disjoint_dimension_product_limit : DisjointDimensionProduct PartitionPath.ImportedChain (limitFiltration m) := by
  intro I I' hd ι κ _ _ S T hS hT
  obtain ⟨w, rfl, hw⟩ := exists_expr_of_generated hS
  obtain ⟨w', rfl, hw'⟩ := exists_expr_of_generated hT
  obtain ⟨v, hvSpec⟩ := LatticeExpr.exists_vectorTimesRow.{0} w w'
  have lim := tendsto_dim_of_limit m v
  simp only [hvSpec] at lim
  refine tendsto_nhds_unique lim (((tendsto_dim_of_limit m w).mul (tendsto_dim_of_limit m w')).congr fun k => ?_)
  have steps : ∀ {J : Finset CoordSlot} (x : PartitionPath CoordSlot) (a : ℝ), x.ImportedChain → x.Adapted2 J →
      (m.F (x.pull k)).step a ∈ supportedSteps PartitionPath.ImportedChain m.F (CoordSlot.bitIndices k J) := fun x a hx on =>
    ⟨x.pull k, a, imported_chain_pull hx k, (pull_chain_and_adapted k hx on).2, rfl⟩
  exact (m.prod _ _ (disjoint_binary_index_sets k hd k) _ _ (hw m.M _ _ steps) (hw' m.M _ _ steps)).symm

end AuxiliaryTheory.GramFactorization
