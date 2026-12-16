/- Reading edition
Derives Gaussian moment limit data for admissible paths from a limit relation, using
scaled path formulas and pairing laws, and compares Gaussian tail values under sign
reversal.
-/

module

public import P.Auxiliary.P.PartitionPathApproximationsAndRankLimitsPart2
public import P.Auxiliary.R.ReflectionEquivalenceUtilitiesPart2

@[expose] public section

open Finset Filter Topology MeasureTheory ProbabilityTheory
noncomputable section
namespace AuxiliaryTheory.PlanarValuation.PartitionPathLevels

variable {F F' : Flat} {I : Finset BinaryIndex} {x : PartitionPath BinaryIndex} {r : TaggedMatrixRank (PartitionPath BinaryIndex) (PartitionPath BinaryIndex)}

theorem scaled_path_zero (x : PartitionPath BinaryIndex) : shift3 x 0 = PartitionPath.zeroPath := if_pos le_rfl

theorem path_norm_sq_eq_quantile_inner (I : Finset BinaryIndex) (x : PartitionPath BinaryIndex) : quantileNorm I x ^ 2 = PartitionPath.quantileInner I x x :=
  Real.sq_sqrt (quantile_inner_self_nonneg I x)

theorem of_level_values (h : IsLimitRelation F r) (hx : IsAdmissible I x)
    (one : ∀ y ≥ (0 : ℝ), r.one2 ⟨PartitionPath.zeroPath, 0⟩ ⟨shift3 x y, 0⟩ = Real.exp (y ^ 2 * quantileNorm I x ^ 2 / 2))
    (two : ∀ y ≥ (0 : ℝ), ∀ β, r.onesRank (fun _ : Unit => ⟨PartitionPath.zeroPath, 0⟩)
      (fun o : Bool => if o then ⟨shift3 x y, β⟩ else ⟨PartitionPath.zeroPath, 0⟩) = gaussianExpMax (y * quantileNorm I x) β 0) :
    GaussianMomentLimits F I x := by
  refine ⟨fun y hy => ?_, fun y hy β => ?_⟩
  · rw [← one y hy]
    refine (h I (fun _ : Unit => ⟨PartitionPath.zeroPath, 0⟩) (fun _ : Unit => ⟨shift3 x y, 0⟩) 1
      (fun _ => adapted_chain_top_path I) fun _ => hx.shift3 y).congr fun j => ?_
    simp only [neg_zero, up_zero, ex_unit_matrix_eq_pair]
    exact pair_ex_eq_of_eqv one_pos top_path_approximation_trivial (eqv_refl _)
  · rw [← two y hy β]
    refine (h I (fun _ : Unit => ⟨PartitionPath.zeroPath, 0⟩)
      (fun o : Bool => if o then ⟨shift3 x y, β⟩ else ⟨PartitionPath.zeroPath, 0⟩) (fun _ _ => 1)
      (fun _ => adapted_chain_top_path I) fun o => by cases o; exacts [adapted_chain_top_path I, hx.shift3 y]).congr
      fun j => matrix_ex_eq_of_eqv one_pos
        (fun _ => by simpa [up_zero, Compatibility.IsBasis2] using top_path_approximation_trivial) (fun o => ?_) _
    cases o
    · simpa [up_zero, Compatibility.IsBasis2] using top_path_approximation_trivial
    · exact eqv_refl _

theorem scaled_path_pairing_laws (h0 : PartitionFiltrationModel r) (hx : IsAdmissible I x) :
    IsGaussianRealizable r (fun _ : Bool => shift3 x) (fun _ : Bool => shift3 x) fun _ _ => PartitionPath.quantileInner I x x :=
  h0.chain I (fun _ => x) (fun _ => hx.1) hx.comparable_self

theorem path_limits_of_matrix_laws (h : IsLimitRelation F r) (h0 : PartitionFiltrationModel r) (hx : IsAdmissible I x) : GaussianMomentLimits F I x :=
  have e := scaled_path_pairing_laws h0 hx
  have z : ∀ _ : Bool, shift3 x 0 = PartitionPath.zeroPath := fun _ => scaled_path_zero x
  of_level_values h hx (fun y hy => by rw [e.one_eq_exp z z true hy, path_norm_sq_eq_quantile_inner]; simp)
    fun y hy β => e.pairEval_col z z true hy β 0

theorem mirror_path_limits (hm : IsVerticalReflection F F') (h : IsLimitRelation F r) (h0 : PartitionFiltrationModel r) (hx : IsAdmissible I x) :
    GaussianMomentLimits F' I x :=
  have e := scaled_path_pairing_laws h0 hx
  have z : ∀ _ : Bool, shift3 x 0 = PartitionPath.zeroPath := fun _ => scaled_path_zero x
  of_level_values (h.reflect2 hm) hx
    (fun y hy => by rw [reflected_one_zero_tags, e.eval_row_base z z true hy, path_norm_sq_eq_quantile_inner]; simp)
    fun y hy β => Eq.trans (congrArg NNReal.toReal <| (r.dual_rank_apply _ _ _).trans <| by
      congr 1 <;> funext o <;> cases o <;> first | rfl | simp [Tag.neg2])
      (e.pairEval_row z z true hy β 0)

theorem tail_le_one_sub_tail_neg {σ : ℝ} (hσ : 0 < σ) (b : ℝ) : gaussianTail σ b ≤ 1 - gaussianTail σ (-b) := by
  haveI := nullSingletonClass_gaussianReal (μ := 0) one_ne_zero
  have hm : (gaussianReal 0 1).map (fun x => -x) = gaussianReal 0 1 := by
    simpa using gaussianReal_map_neg (μ := 0) (v := 1)
  have hS : MeasurableSet {z : ℝ | -b ≤ σ * z} :=
    measurableSet_le measurable_const (measurable_const.mul measurable_id)
  have h1 : (gaussianReal 0 1).real {-b / σ} = 0 := by simp [Measure.real]
  unfold gaussianTail
  conv_lhs => rw [← hm]
  rw [map_measureReal_apply (f := fun x : ℝ => -x) (by fun_prop)
    (measurableSet_le measurable_const (by fun_prop) : MeasurableSet {z : ℝ | b ≤ σ * z}),
    ← probReal_compl_eq_one_sub hS]
  refine (measureReal_mono (s₂ := {z | -b ≤ σ * z}ᶜ ∪ {-b / σ}) fun z hz => ?_).trans
    ((measureReal_union_le _ _).trans (by rw [h1, add_zero]))
  simp only [Set.mem_preimage, Set.mem_setOf_eq, Set.mem_union, Set.mem_compl_iff,
    Set.mem_singleton_iff, not_le, mul_neg] at hz ⊢
  rcases (show σ * z ≤ -b by linarith).lt_or_eq with h | h
  · exact Or.inl h
  · exact Or.inr ((eq_div_iff hσ.ne').2 (by rw [mul_comm]; exact h))

end AuxiliaryTheory.PlanarValuation.PartitionPathLevels
