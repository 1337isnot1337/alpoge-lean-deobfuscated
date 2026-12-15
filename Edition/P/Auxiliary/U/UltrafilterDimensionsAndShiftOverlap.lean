/- Reading edition
Uses scaled rational exponential estimates to identify growth rates of represented
submodule sequences with their ultralimit dimensions and compute their shift overlaps.
-/

module

public import P.Auxiliary.S.StageRepresentativeOrderComparisons
public import P.Auxiliary.B.BoundedTensorSublatticeClosure

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
open MetricCone CompleteCATZeroSpace

theorem rationalExp_neg_le_one (u : ℝ) {φ : ℝ} (hφ : 0 ≤ φ) : rationalExp u (-φ) ≤ 1 := by
  unfold rationalExp
  split_ifs with h
  · simp [le_antisymm (neg_nonneg.1 h) hφ]
  · exact inv_le_one_of_one_le₀ (by exact_mod_cast Int.one_le_ceil_iff.2 (Real.exp_pos _))
theorem UltrafilterScale.tendsto_div_scale_of_sizeLogCost_bound (σ : UltrafilterScale) (c : ℝ) : Tendsto (fun J => c / σ.u J) σ.𝒰 (𝓝 0) :=
  tendsto_const_nhds.div_atTop σ.tendstoAtTop
theorem UltrafilterScale.tendsto_div_of_bounded_diff (σ : UltrafilterScale) {f g : ℕ → ℝ} {a c : ℝ}
    (hg : Tendsto (fun J => g J / σ.u J) σ.𝒰 (𝓝 a))
    (h : ∀ᶠ J in (σ.𝒰 : Filter ℕ), |f J - g J| ≤ c) :
    Tendsto (fun J => f J / σ.u J) σ.𝒰 (𝓝 a) := by
  refine ConeMatrices.tendsto_div_of_mutual_bounds (fun ε hε => ?_) (fun ε hε => ?_) hg <;>
  filter_upwards [h, ConeMatrices.eventually_const_le_mul_scale σ c hε] with J h h' <;> linarith [abs_le.1 h]
theorem UltrafilterScale.tendsto_log_rationalExp_div (σ : UltrafilterScale) (ϑ : ℝ) :
    Tendsto (fun J => Real.log (rationalExp (σ.u J) ϑ) / σ.u J) σ.𝒰 (𝓝 ϑ) :=
  ConeMatrices.tendsto_log_rational_exp_div_scale σ ϑ
namespace StageRepresentative
open ArithmeticModel
variable {A : ArithmeticModel} {σ : UltrafilterScale}

theorem abs_rationalVolume_sub_le (d : DegreeTheory A) {S : A.M.Sub Unit} (hS : A.Generated S)
    {n : ℚ} (h₀ : 0 < n) (h₁ : n ≤ 1) :
    |d.rationalVolume (blockSum2 S (⊤ : A.M.Sub Unit)) (Matrix.fromCols 1 (n • (1 : Matrix Unit Unit ℚ))) -
      (1 - FiniteRankModel.size2 S) * Real.log n| ≤ 3 * sizeLogCost 3 := by
  have hn := h₀.ne'
  have hnR : (0 : ℝ) < n := by exact_mod_cast h₀
  have key := d.restrictedHeight_block_error_le (S₀ := (⊤ : A.M.Sub Unit)) (t := 1) generated_top (SubmoduleModel.Sub.map_one2 _) hS
    (inv_pos.2 h₀) fun _ _ => by simpa using (one_le_inv₀ hnR).2 (by exact_mod_cast h₁)
  rw [DegreeTheory.restrictedVolume, SubmoduleModel.Sub.comap_one, top_inf_eq, d.rationalVolume_one hS, d.rationalVolume_one generated_top] at key
  have hBlockSumMapEq : d.rationalVolume (blockSum2 S ⊤) (Matrix.fromCols 1 (n • (1 : Matrix Unit Unit ℚ))) =
      d.rationalVolume (blockSum2 ⊤ S) (n • Matrix.fromCols (1 : Matrix Unit Unit ℚ) (n⁻¹ • 1)) :=
    height_reindex_eq d (Equiv.sumComm Unit Unit) (generated_direct_sum generated_top hS) (fun _ => and_comm)
      (by rintro _ (_ | _) <;> simp [hn])
  have hBlockSumMapTop :
      (blockSum2 (⊤ : A.M.Sub Unit) S).map (Matrix.fromCols (1 : Matrix Unit Unit ℚ) (n⁻¹ • 1)) = ⊤ :=
    top_le_iff.1 fun y _ => ⟨Sum.elim y 0, SubmoduleModel.Sub.mem_prod2.2 ⟨trivial, S.1.zero_mem⟩, by
      funext k; cases k; simp [arithmeticAction_apply, Fintype.sum_sum_type]⟩
  rw [hBlockSumMapEq, d.rationalVolume_smul (generated_direct_sum generated_top hS) _ hn, hBlockSumMapTop, FiniteRankModel.dim_top, A.mass, abs_of_pos hnR]
  simp only [Fintype.card_unit, Nat.cast_one, mul_one, Nat.reduceAdd, Real.log_inv,
    Rat.cast_inv] at key ⊢
  convert key using 2
  ring
theorem sub_mono {S S' : ℕ → A.M.Sub Unit} (h : ∀ J, A.Generated (S J)) (h' : ∀ J, A.Generated (S' J))
    (le : ∀ J, S J ≤ S' J) : (sub2 S h : StageRepresentative A σ) ≤ sub2 S' h' :=
  mk_le_mk_iff.2 ⟨fun _ => 1, boundedStructure_of_abs_le_one fun J k i => by cases k; cases i; simp,
    .of_forall fun J x hx => ⟨by rw [arithmeticAction_one_apply]; exact SubmoduleModel.Sub.le_iff_pointwise.1 (le J) hx, by simp [arithmeticAction_one_apply]⟩⟩
theorem sub_le_top {S : ℕ → A.M.Sub Unit} (h : ∀ J, A.Generated (S J)) : (sub2 S h : StageRepresentative A σ) ≤ o :=
  sub_mono h (fun _ => generated_top) fun _ => le_top
theorem tendsto_eval_dim (S : ℕ → A.M.Sub Unit) :
    Tendsto (fun J => FiniteRankModel.size2 (S J)) σ.𝒰 (𝓝 (exists_ultrafilter_limit σ.𝒰 fun J => FiniteRankModel.size2 (S J))) := by
  refine tendsto_ultrafilterLimit_of_bounded σ.𝒰 (C := 1) (.of_forall fun J => abs_le.2 ⟨?_, ?_⟩)
  · exact neg_one_lt_zero.le.trans ENNReal.toReal_nonneg
  · exact (FiniteRankModel.dim_strictMono.monotone le_top).trans (by rw [FiniteRankModel.dim_top, A.mass, mul_one]; simp)
variable {d : DegreeTheory A} (R : (rankStructure d σ).Real)

theorem U_sub_le_pow {S : ℕ → A.M.Sub Unit} (h : ∀ J, A.Generated (S J)) :
    R.U (sub2 S h) ≤ R.C.o.pow Unit := by
  rw [Closed2.pow_unit]
  exact (R.mono (sub_le_top h)).trans R.origin2.le
theorem shiftOverlap_U_sub {S : ℕ → A.M.Sub Unit} (h : ∀ J, A.Generated (S J)) {φ : ℝ} (hφ : 0 ≤ φ) :
    R.C.shiftOverlap (R.U (sub2 S h)) φ = φ * exists_ultrafilter_limit σ.𝒰 fun J => FiniteRankModel.size2 (S J) := by
  have v := tendsto_nhds_unique (tendsto_height_mk R φ (S := S) (t := fun _ => 1) (w := h)
    (r := unit_rank_bound σ) (n := unit_identity_norm_bound σ)) (σ.tendsto_div_of_bounded_diff
      (((tendsto_const_nhds.sub (tendsto_eval_dim S)).mul (σ.tendsto_log_rationalExp_div (-φ))).congr fun J =>
        (mul_div_assoc _ _ _).symm)
      (.of_forall fun J => abs_rationalVolume_sub_le d (h J) (scaleFactor_pos _ _) (rationalExp_neg_le_one _ hφ)))
  rw [Closed2.shiftOverlap, ← R.C.rel_sup_left, Closed2.rel_toReal_eq_volume_sub (R.C.supShiftedOriginMem φ _ (R.mem _))
    (Closed2.shift_mem_lattice φ (R.C.base_mem_closed Unit)) le_sup_right, Closed2.volume_shift φ (R.C.base_mem_closed Unit),
    R.C.toMeasuredLattice.height_origin Unit]
  erw [v]
  simp only [Fintype.card_unit, Nat.cast_one]
  ring
theorem growthRate_U_sub {S : ℕ → A.M.Sub Unit} (h : ∀ J, A.Generated (S J)) :
    R.C.growthRate (R.U (sub2 S h)) = exists_ultrafilter_limit σ.𝒰 fun J => FiniteRankModel.size2 (S J) :=
  (shiftOverlap_U_sub R h zero_le_one).trans (one_mul _)
theorem isIntegralSaturated_U_sub {S : ℕ → A.M.Sub Unit} (h : ∀ J, A.Generated (S J)) : R.C.isIntegralSaturated (R.U (sub2 S h)) :=
  (Closed2.saturated_iff_growth_eq_mul (R.mem _) (U_sub_le_pow R h)).2 fun φ hφ => by rw [shiftOverlap_U_sub R h hφ, growthRate_U_sub R h]
theorem U_sub_inf_eq_of_tendsto {S S' : ℕ → A.M.Sub Unit} (h : ∀ J, A.Generated (S J)) (h' : ∀ J, A.Generated (S' J))
    (e : Tendsto (fun J => ValuedLattice.rel (S J) (S' J)) σ.𝒰 (𝓝 0)) :
    R.U (sub2 (fun J => S J ⊓ S' J) fun J => generated_inf (h J) (h' J)) = R.U (sub2 S h) := by
  refine (isIntegralSaturated_U_sub R _).eq_of_bound (isIntegralSaturated_U_sub R h) (R.mono (sub_mono _ h fun J => inf_le_left))
    (le_of_eq ?_)
  rw [growthRate_U_sub R h, growthRate_U_sub R]
  exact sub_eq_zero.1 (tendsto_nhds_unique ((tendsto_eval_dim S).sub (tendsto_eval_dim fun J => S J ⊓ S' J)) e)
end StageRepresentative
end AuxiliaryTheory
