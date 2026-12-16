/- Reading edition
Expresses the scheme value as an exponentially weighted integral of column span dimensions
and shows its rescaled logarithm converges to the integrated column dimension as the scale
shrinks.
-/

module

public import P.Auxiliary.A.AdmissiblePathFiltrationsPart2
import P.Auxiliary.O.OrderedRankRealizationExistsPart2
import P.Auxiliary.R.RealizationRelativeRankTransferPart2
import P.Auxiliary.S.SmallParameterLogarithmicLimitPart2

@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace AuxiliaryTheory.PlanarValuation
open MeasureTheory
variable {r : TaggedMatrixRank (PartitionPath BinaryIndex) (PartitionPath BinaryIndex)} {σ κ : Type} [Fintype σ] [DecidableEq σ] [Fintype κ]

theorem integrable_and_scheme_eq_integral (h : PartitionFiltrationModel r) {ρ : RankRealization r} (m : StepRealization ρ) {I : Finset BinaryIndex}
    (A : CoordinateExtension r I) (s : PathScheme BinaryIndex σ κ) (hs : s.IsStandard (IsAdmissible I)) {a : ℝ} (ha : 0 < a) :
    IntegrableOn
      (fun β => Real.exp (a * β) * FiniteRankModel.size2 (columnSpan s.v fun i => (m.F (s.x i)).step (β - s.β i)))
      Set.univ ∧
    schemeValue r s a = ∫ β, a * Real.exp (a * β) *
      FiniteRankModel.size2 (columnSpan s.v fun i => (m.F (s.x i)).step (β - s.β i)) := by
  obtain ⟨ρ'⟩ := OrderedMatrixRank.nonempty_associated_structure A.r
  have hx : ∀ i, IsAdmissible I (s.x i) := hs.1
  obtain ⟨hi, hAux⟩ := PathDensity.integrable_and_rank_eq_ray_cut_integral ρ' (s.v.map (↑)) s.β h hx ha
  simp only [PathDensity.dim_filtration_span_eq_rayCutRank m ρ' s.v hx]
  refine ⟨integrableOn_univ.2 ?_, ?_⟩
  · simpa [← mul_assoc, ha.ne'] using hi.const_mul a⁻¹
  · rw [schemeValue, ← A.agree (fun _ : σ => (⟨PartitionPath.zeroPath, 0⟩ : Tag (PartitionPath BinaryIndex)))
      (fun i => ⟨shift3 (s.x i) a, a * s.β i⟩) _ (fun _ => adapted_chain_top_path I) fun i => (hx i).shift3 a]
    exact hAux

theorem tendsto_log_scheme_integrated_dim (h : PartitionFiltrationModel r) {ρ : RankRealization r} (m : StepRealization ρ) {I : Finset BinaryIndex}
    (A : CoordinateExtension r I) (s : PathScheme BinaryIndex σ κ) (hs : s.IsStandard (IsAdmissible I)) :
    Tendsto (fun L : ℕ => (Fintype.card σ : ℝ) *
        (L * (Real.log (schemeValue r s (1 / L)) - Real.log (Fintype.card σ))))
      atTop (𝓝 (integratedColumnDimension m.F s)) := by
  set f := fun β => FiniteRankModel.size2 (columnSpan s.v fun i => (m.F (s.x i)).step (β - s.β i)) with hf
  have anti : Antitone f := fun b b' hb => FiniteRankModel.dim_mono <| iSup_mono fun i =>
    SubmoduleModel.Sub.vectorImage_mono _ ((m.F _).anti (by linarith))
  have top : FiniteRankModel.size2 (⊤ : m.W.N.Sub σ) = Fintype.card σ := by rw [FiniteRankModel.dim_top, h.mass2 m, mul_one]
  have shift (x : m.W.N.F) (t : ℝ) :
      IntegrableOn (fun β => m.W.N.mass2 - FiniteRankModel.size2 (x.step (β - t))) (Set.Iio 0) := by
    have := ((PathDensity.integrableOn_filtration_deficit x (-t)).integrable_indicator
      measurableSet_Iio).comp_sub_right t
    refine (integrable_indicator_iff measurableSet_Iio).1
      (this.congr (Eventually.of_forall fun β => ?_))
    simp only [Set.indicator, Set.mem_Iio, sub_lt_iff_lt_add, neg_add_cancel]
    split_ifs <;> rfl
  choose e he using hs.2
  have low : IntegrableOn (fun β => (Fintype.card σ : ℝ) - f β) (Set.Iio 0) := by
    refine Integrable.mono'
      (integrable_finsetSum univ fun j _ => shift (m.F (s.x (e j))) (s.β (e j)))
      (measurable_const.sub anti.measurable).aestronglyMeasurable (Eventually.of_forall fun β => ?_)
    rw [Real.norm_of_nonneg (sub_nonneg.2 (top ▸ FiniteRankModel.dim_mono le_top)), ← top]
    exact PathDensity.columnSpan_deficit_le_sum s.v _ e he
  convert PathDensity.tendsto_log_exp_transform anti.measurable (fun β => FiniteRankModel.dim_nonneg _)
    (fun β => top ▸ FiniteRankModel.dim_mono le_top) (fun a ha => (integrable_and_scheme_eq_integral h m A s hs ha).imp_left
      integrableOn_univ.1) low using 2
  simp only [integratedColumnDimension, Finite.of_fintype, dite_true, hf]
  congr!

end AuxiliaryTheory.PlanarValuation
