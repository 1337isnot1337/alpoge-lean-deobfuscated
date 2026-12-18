/- Reading edition
Under mass2 = 1 and HasStandardBasisColumns, proves Lipschitz, scaling, shift convexity,
2-column max, identity, and atomless-limit laws for integratedStepDimension. Derives
sum, glue, factorization, shift, and scaling laws for standard rational schemes.
-/

module

public import P.Auxiliary.I.IntegratedStepDimension
import P.Auxiliary.F.FilteredColumnSpanIntegrals

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
open MetricCone CompleteCATZeroSpace ColumnSpanTheory
set_option warn.classDefReducibility false
set_option linter.unusedSectionVars false
universe u

variable {K : Type} [Field K] {M : FiniteRankModel.{u} K} {ρ κ : Type} [Fintype ρ] [Fintype κ]

theorem integrated_column_dimension_eq_integral {N : Type} [SizedIndex N] [DecidableEq N] (F : PartitionPath N → M.F) (s : PathScheme N ρ κ) :
    integratedColumnDimension F s = integratedStepDimension s.v (fun i => F (s.x i)) s.β := by
  rw [integratedColumnDimension, dite_eq_left (Finite.of_fintype ρ), Subsingleton.elim (Fintype.ofFinite ρ) ‹_›]
  rfl

section
variable [DecidableEq ρ] {v : Matrix ρ κ ℤ} (hm : M.mass2 = 1) (hBasis : HasStandardBasisColumns v)
include hm hBasis
theorem integrable_centered_column_dim (y : κ → M.F) (β : κ → ℝ) : Integrable (normalizedStepDimension v y β) :=
  integrand_eq_dim_sub_rank hm hBasis y β ▸ Filtration2.integrable_val_step_sub _
theorem column_integral_eq_translate (y : κ → M.F) (β : κ → ℝ) : integratedStepDimension v y β = integratedStepDimension v (fun i => (y i).translate2 (β i)) 0 := by
  rw [integratedStepDimension_eq_columnSpanFiltration_firstMoment hm hBasis, integratedStepDimension_eq_columnSpanFiltration_firstMoment hm hBasis]
  congr 1
  ext1
  funext b
  simp only [columnSpanFiltration_step, Filtration2.step_translate, Pi.zero_apply, sub_zero]
private theorem column_integral_sub_le_sum_dist (y y' : κ → M.F) (β : κ → ℝ) : integratedStepDimension v y β - integratedStepDimension v y' β ≤ ∑ i, dist (y i) (y' i) := by
  have int : ∀ i, Integrable fun b => ValuedLattice.rel ((y i).step (b - β i)) ((y' i).step (b - β i)) := fun i =>
    Filtration2.integrable_rel_step ((y i).translate2 (β i)) ((y' i).translate2 (β i))
  calc integratedStepDimension v y β - integratedStepDimension v y' β = ∫ b, (normalizedStepDimension v y β b - normalizedStepDimension v y' β b) :=
        (integral_sub (integrable_centered_column_dim hm hBasis y β) (integrable_centered_column_dim hm hBasis y' β)).symm
    _ ≤ ∫ b, ∑ i, ValuedLattice.rel ((y i).step (b - β i)) ((y' i).step (b - β i)) :=
        integral_mono ((integrable_centered_column_dim hm hBasis y β).sub (integrable_centered_column_dim hm hBasis y' β))
          (integrable_finsetSum _ fun i _ => int i)
          fun b => (sub_sub_sub_cancel_right _ _ _).trans_le (dim_columnSpan_sub_le_sum_rel v _ _)
    _ ≤ ∑ i, dist (y i) (y' i) := by
        rw [integral_finsetSum _ fun i _ => int i]
        refine Finset.sum_le_sum fun i _ => ?_
        rw [← Filtration2.dist_translate_translate (y i) (y' i) (β i)]
        exact Filtration2.integral_rel_step_le_dist (L := M.Sub Unit) hm ((y i).translate2 (β i)) ((y' i).translate2 (β i))
theorem abs_column_integral_sub_le_sum_dist (y y' : κ → M.F) (β : κ → ℝ) : |integratedStepDimension v y β - integratedStepDimension v y' β| ≤ ∑ i, dist (y i) (y' i) :=
  abs_sub_le_iff.2 ⟨column_integral_sub_le_sum_dist hm hBasis y y' β, by simpa only [dist_comm] using column_integral_sub_le_sum_dist hm hBasis y' y β⟩
theorem column_integral_smul (ξ : ℝ≥0) (y : κ → M.F) (β : κ → ℝ) :
    integratedStepDimension v (fun i => ξ • y i) (fun i => ξ * β i) = ξ * integratedStepDimension v y β := by
  rw [integratedStepDimension_eq_columnSpanFiltration_firstMoment hm hBasis, integratedStepDimension_eq_columnSpanFiltration_firstMoment hm hBasis, columnSpanFiltration_smul, Filtration2.firstMoment_smul]
theorem convex_on_column_integral_shifts (y : κ → M.F) : ConvexOn ℝ Set.univ (integratedStepDimension v y) := by
  refine convexOn_iff_forall_pos.2 ⟨convex_univ, fun β _ β' _ s t hs ht hst => ?_⟩
  lift s to ℝ≥0 using hs.le
  lift t to ℝ≥0 using ht.le
  have le := Filtration2.firstMoment_mono
    (columnSpanFiltration_convex_step_le hBasis y β β' (NNReal.coe_pos.1 hs).ne' (NNReal.coe_pos.1 ht).ne' hst)
  rwa [Filtration2.firstMoment_box, Filtration2.firstMoment_smul, Filtration2.firstMoment_smul, ← integratedStepDimension_eq_columnSpanFiltration_firstMoment hm, ← integratedStepDimension_eq_columnSpanFiltration_firstMoment hm, ← integratedStepDimension_eq_columnSpanFiltration_firstMoment hm] at le
end

theorem two_column_integral_eq_integral_max (hm : M.mass2 = 1) (y y' : M.F) (ϑ : ℝ) :
    integratedStepDimension (fun (_ : Unit) (_ : Bool) => 1) (fun b => if b then y' else y) (fun b => if b then ϑ else 0) =
      ∫ p, max p.1 (p.2 + ϑ) ∂Filtration2.jointMeasure y y' := by
  have hBasis : HasStandardBasisColumns (fun (_ : Unit) (_ : Bool) => (1 : ℤ)) := fun _ => ⟨true, fun _ => rfl⟩
  have mapVector_one : ∀ U : M.Sub Unit, SubmoduleModel.Sub.mapVector (fun _ : Unit => ((1 : ℤ) : K)) U = U := fun U =>
    (congrArg U.map (by ext; simp)).trans (SubmoduleModel.Sub.map_one2 U)
  have hMeasMax : Measurable fun p : ℝ × ℝ => max p.1 (p.2 + ϑ) := by fun_prop
  rw [integratedStepDimension_eq_columnSpanFiltration_firstMoment hm hBasis, Filtration2.firstMoment, Filtration2.filtrationLaw_eq_of_tail _ (μ := (Filtration2.jointMeasure y y').map fun p => max p.1 (p.2 + ϑ)) fun b => ?_,
    integral_map hMeasMax.aemeasurable (by fun_prop)]
  have step : (columnSpanFiltration hBasis (fun b => if b then y' else y) fun b => if b then ϑ else 0).step b =
      y'.step (b - ϑ) ⊔ y.step b := by
    refine (columnSpanFiltration_step hBasis _ _ b).trans ?_
    simp only [columnSpan, mapVector_one, iSup_bool_eq, ite_true, Bool.false_eq_true, ite_false, sub_zero]
  have pre : (fun p : ℝ × ℝ => max p.1 (p.2 + ϑ)) ⁻¹' Set.Ici b =
      Set.Ici b ×ˢ Set.univ ∪ Set.univ ×ˢ Set.Ici (b - ϑ) := by
    ext p
    simp
  have union := measureReal_union_add_inter (μ := Filtration2.jointMeasure y y') (s := Set.Ici b ×ˢ Set.univ)
    (t := Set.univ ×ˢ Set.Ici (b - ϑ)) (MeasurableSet.univ.prod measurableSet_Ici)
  rw [Set.prod_inter_prod, Set.inter_univ, Set.univ_inter, Filtration2.jointMeasure_Ici_prod_Ici, Filtration2.jointMeasure_Ici_prod_univ,
    Filtration2.jointMeasure_univ_prod_Ici] at union
  rw [map_measureReal_apply hMeasMax measurableSet_Ici, pre, step, sup_comm]
  linarith [ValuedLattice.val_sup_add_val_inf2 (y.step b) (y'.step (b - ϑ))]
theorem identity_column_integral_eq_sum [DecidableEq ρ] (hm : M.mass2 = 1) (y : ρ → M.F) (β : ρ → ℝ) :
    integratedStepDimension (1 : Matrix ρ ρ ℤ) y β = ∑ j, ((y j).firstMoment + β j) := by
  have e : ∀ j, (y j).firstMoment + β j = ((y j).translate2 (β j)).firstMoment := fun j => by
    rw [Filtration2.firstMoment_translate, show mass2 (M.Sub Unit) = 1 from hm, mul_one]
  simp only [e]
  simp only [Filtration2.firstMoment_eq_integral]
  rw [← integral_finsetSum _ fun j _ => Filtration2.integrable_val_step_sub _]
  refine integral_congr_ae (.of_forall fun b => ?_)
  simp only [normalizedStepDimension, dim_columnSpan_one2, Finset.sum_sub_distrib, show mass2 (M.Sub Unit) = 1 from hm]
  congr 1
  split_ifs <;> simp

theorem tendsto_column_dim_of_integral_limits {I : Type*} (l : Filter I) {A : Type} (M : I → FiniteRankModel.{u} K) (hM : ∀ i, (M i).mass2 = 1)
    (y : ∀ i, A → (M i).F) (N : FiniteRankModel.{u} K) (hN : N.mass2 = 1) (z : A → N.F) (hNoAtom : ∀ a b, (z a).marginalMeasure {b} = 0)
    (h : ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (a : κ → Option A) (β : κ → ℝ),
      HasStandardBasisColumns v → Tendsto (fun i => integratedStepDimension v (fun k => (a k).elim 0 (y i)) β) l
        (𝓝 (integratedStepDimension v (fun k => (a k).elim 0 z) β)))
    (v : Matrix ρ κ ℤ) (a : κ → Option (A × ℝ)) :
    Tendsto (fun i => FiniteRankModel.relativeDimension (columnSpan v fun k => (a k).elim ⊤ (indexedStep (y i)))) l
      (𝓝 (FiniteRankModel.relativeDimension (columnSpan v fun k => (a k).elim ⊤ (indexedStep z)))) := by
  classical
  let β : κ → ℝ := fun k => (a k).elim 1 fun p => -p.2
  let a' : κ ⊕ ρ → Option A := Sum.elim (fun k => (a k).map Prod.fst) fun _ => none
  have read : ∀ {P : FiniteRankModel.{u} K} (x : A → P.F), FiniteRankModel.relativeDimension (columnSpan v fun k => (a k).elim ⊤ (indexedStep x)) =
      columnSpanProfile v (fun k => (a' (.inl k)).elim 0 x) β 0 := fun x => by
    rw [columnSpanProfile]
    congr 2
    funext k
    rcases hk : a k with _ | p <;> simp [β, a', hk, indexedStep, Filtration2.zero_step]
  simp only [read]
  refine tendsto_at_zero_of_interval_integrals (fun i => columnSpanProfile_antitone _ _ _) (columnSpanProfile_antitone _ _ _)
    (continuousAt_columnSpanProfile _ _ _ fun k => ?_) fun s t => ?_
  · rcases hk : a k with _ | p
    · refine (continuousAt_const (y := val (⊤ : N.Sub Unit))).congr ?_
      filter_upwards [gt_mem_nhds (show 0 - β k < 0 by simp [β, hk])] with c hc
      simp [a', hk, Filtration2.zero_step, hc.le]
    · exact Filtration2.continuousAt_val_step_of_no_atom _ (by simpa [a', hk] using hNoAtom _ _)
  · simp only [fun i => integral_columnSpanProfile (hM i) v (y := fun k => (a' k).elim 0 (y i)) (fun _ => rfl),
      integral_columnSpanProfile hN v (y := fun k => (a' k).elim 0 z) fun _ => rfl]
    exact ((h _ a' _ (fromCols_one_has_basis_columns v)).sub (h _ a' _ (fromCols_one_has_basis_columns v))).const_sub _

section Laws
variable {N : Type} [SizedIndex N] [DecidableEq N] {M : FiniteRankModel.{u} ℚ} (hm : M.mass2 = 1) (Q : PartitionPath N → Prop)
  (F : PartitionPath N → M.F)
include hm
omit hm [Fintype κ] [DecidableEq N] in
private theorem centered_column_dim_block_decomp {ρ' κ' : Type} [Fintype ρ'] (t : Matrix (ρ ⊕ ρ') (κ ⊕ κ') ℤ) (s : PathScheme N ρ κ)
    (s' : PathScheme N ρ' κ') (b : ℝ) : normalizedStepDimension t (fun i => F (Sum.elim s.x s'.x i)) (Sum.elim s.β s'.β) b =
      normalizedStepDimension s.v (fun i => F (s.x i)) s.β b + normalizedStepDimension s'.v (fun i => F (s'.x i)) s'.β b +
        (FiniteRankModel.relativeDimension (columnSpan t fun i => (F (Sum.elim s.x s'.x i)).step (b - Sum.elim s.β s'.β i)) -
          (FiniteRankModel.relativeDimension (columnSpan s.v fun i => (F (s.x i)).step (b - s.β i)) +
            FiniteRankModel.relativeDimension (columnSpan s'.v fun i => (F (s'.x i)).step (b - s'.β i)))) := by
  simp only [normalizedStepDimension, Fintype.card_sum, Nat.cast_add]
  split_ifs <;> ring
theorem integrated_column_dimension_sum {ρ' κ' : Type} [DecidableEq ρ] [Fintype ρ'] [DecidableEq ρ'] [Fintype κ'] (s : PathScheme N ρ κ)
    (s' : PathScheme N ρ' κ') (h : s.IsStandard Q) (h' : s'.IsStandard Q) :
    integratedColumnDimension F (s.directSum s') = integratedColumnDimension F s + integratedColumnDimension F s' := by
  rw [integrated_column_dimension_eq_integral, integrated_column_dimension_eq_integral, integrated_column_dimension_eq_integral, integratedStepDimension, integratedStepDimension, integratedStepDimension,
    ← integral_add (integrable_centered_column_dim hm h.2 _ _) (integrable_centered_column_dim hm h'.2 _ _)]
  refine integral_congr_ae (.of_forall fun b => (centered_column_dim_block_decomp F _ s s' b).trans ?_)
  rw [show (s.directSum s').v = Matrix.fromBlocks s.v 0 0 s'.v from rfl, dim_columnSpan_blockDiagonal]
  simp
theorem column_dimension_le_of_factorization {ρ' κ' : Type} [DecidableEq ρ] [Fintype ρ'] [DecidableEq ρ'] [Fintype κ'] (s : PathScheme N ρ κ)
    (s' : PathScheme N ρ' κ') (p : Matrix ρ' ρ ℤ) (p' : Matrix ρ ρ' ℤ) (q : Matrix κ κ' ℤ) (h : s.IsStandard Q)
    (h' : s'.IsStandard Q) (e : p * p' = 1) (e' : p' * p = 1) (hFactor : s'.v = p * s.v * q)
    (hq : ∀ i i', q i i' ≠ 0 → s.x i = s'.x i' ∧ s'.β i' ≤ s.β i) : integratedColumnDimension F s' ≤ integratedColumnDimension F s := by
  have card : (Fintype.card ρ' : ℝ) = Fintype.card ρ := by
    have := Matrix.trace_mul_comm p p'
    rw [e, e', Matrix.trace_one, Matrix.trace_one] at this
    exact_mod_cast this
  rw [integrated_column_dimension_eq_integral, integrated_column_dimension_eq_integral]
  refine integral_mono (integrable_centered_column_dim hm h'.2 _ _) (integrable_centered_column_dim hm h.2 _ _) fun b => ?_
  rw [normalizedStepDimension, normalizedStepDimension, card, hFactor, Matrix.mul_assoc, ← map_columnSpan]
  refine sub_le_sub_right ((dim_map_le _ _).trans (dim_mono (columnSpan_mul_le _ _ fun i i' hNe => ?_))) _
  rw [(hq i i' hNe).1]
  exact (F (s'.x i')).anti (sub_le_sub_left (hq i i' hNe).2 b)
theorem column_dimension_sum_le_glue {ρ' κ' : Type} [DecidableEq ρ] [Fintype ρ'] [DecidableEq ρ'] [Fintype κ'] (s : PathScheme N ρ κ)
    (w : Matrix ρ κ' ℤ) (s' : PathScheme N ρ' κ') (h : s.IsStandard Q) (h' : s'.IsStandard Q) (h'' : (s.glueWith w s').IsStandard Q) :
    integratedColumnDimension F (s.directSum s') ≤ integratedColumnDimension F (s.glueWith w s') := by
  rw [integrated_column_dimension_sum hm Q F s s' h h', integrated_column_dimension_eq_integral, integrated_column_dimension_eq_integral, integrated_column_dimension_eq_integral, integratedStepDimension, integratedStepDimension, integratedStepDimension,
    ← integral_add (integrable_centered_column_dim hm h.2 _ _) (integrable_centered_column_dim hm h'.2 _ _)]
  refine integral_mono ((integrable_centered_column_dim hm h.2 _ _).add (integrable_centered_column_dim hm h'.2 _ _))
    (integrable_centered_column_dim hm h''.2 _ _) fun b => le_of_le_of_eq ?_ (centered_column_dim_block_decomp F _ s s' b).symm
  exact le_add_of_nonneg_right (sub_nonneg.2 (add_dim_le_dim_columnSpan_triangular s.v w s'.v
    fun i => (F (Sum.elim s.x s'.x i)).step (b - Sum.elim s.β s'.β i)))
theorem column_dimension_add_constant_shift [DecidableEq ρ] (s : PathScheme N ρ κ) (c : ℝ) (h : s.IsStandard Q) :
    integratedColumnDimension F (s.withShifts fun i => s.β i + c) = integratedColumnDimension F s + Fintype.card ρ * c := by
  have hBasis : HasStandardBasisColumns s.v := h.2
  rw [integrated_column_dimension_eq_integral, integrated_column_dimension_eq_integral, integratedStepDimension_eq_columnSpanFiltration_firstMoment hm hBasis, mul_comm, ← lattice_unitDim_pi hm, ← Filtration2.firstMoment_translate, ← columnSpanFiltration_add_const]
  exact integratedStepDimension_eq_columnSpanFiltration_firstMoment hm hBasis _ _
theorem column_dimension_scale_column [DecidableEq κ] (s : PathScheme N ρ κ) (i : κ) (q : ℤ) (hq : q ≠ 0) :
    integratedColumnDimension F (s.scaleColumn i q 0) = integratedColumnDimension F s := by
  rw [integrated_column_dimension_eq_integral, integrated_column_dimension_eq_integral]
  refine integral_congr_ae (.of_forall fun b => ?_)
  simp only [normalizedStepDimension, columnSpan, PathScheme.scaleColumn, add_zero, ite_self]
  congr 2
  refine iSup_congr fun i' => ?_
  split_ifs
  · simpa only [Int.cast_mul] using mapVector_mul_of_ne_zero (Int.cast_ne_zero.2 hq) _ _
  · rfl
end Laws

end AuxiliaryTheory
