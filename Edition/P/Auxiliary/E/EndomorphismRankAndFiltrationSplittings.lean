/- Reading edition
Defines endomorphism image rank, proves completeness and convergence for summable ranks, and
constructs dimension-preserving maps from units. Builds finitely additive, multiplicative
projections on measurable cells and extends cell splitting from generators to power filtrations.
-/

module

public import P.Auxiliary.R.RankPreservingGroupActions
public import P.Auxiliary.M.MeasureSpaceLatticeRepresentations
import P.Auxiliary.M.MeasurableCellProjections
import P.Auxiliary.F.FiltrationPowersAndCellSplitting

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
universe u

namespace FiniteRankModel
variable {R : Type} [CommRing R] {M : FiniteRankModel.{u} R} {ι : Type} [Fintype ι]
open MetricCone
theorem exists_idempotent_of_opposite {x x' : M.F} (h : Filtration2.IsOpposite x x') (a : ℝ) (ha : x.marginalMeasure {a} = 0) :
    ∃ e : M.toSubmoduleModel.endomorphismAlgebra, e * e = e ∧ SubmoduleModel.Sub.mapEnd e ⊤ = x.step a ∧ SubmoduleModel.Sub.mapEnd (1 - e) ⊤ = x'.step (-a) :=
  SubmoduleModel.exists_projector_of_isCompl (h.isCompl_step_of_no_atom ha)
theorem isCellSplit_iff_step_split {x x' : M.F} (h : Filtration2.IsOpposite x x') (_hm : x.firstMoment = 0) (S : M.Sub Unit) : Filtration2.IsCellSplit x x' S ↔
    ∀ a, x.marginalMeasure {a} = 0 → S = (S ⊓ x.step a) ⊔ (S ⊓ x'.step (-a)) := h.isCellSplit_iff S
def endoRank (f : M.toSubmoduleModel.endomorphismAlgebra) : ℝ := relativeDimension (SubmoduleModel.Sub.mapEnd f (⊤ : M.Sub Unit))
theorem rank_nonneg (f : M.toSubmoduleModel.endomorphismAlgebra) : 0 ≤ endoRank f := ENNReal.toReal_nonneg
theorem rank_eq_zero_iff2 {f : M.toSubmoduleModel.endomorphismAlgebra} : endoRank f = 0 ↔ f = 0 :=
  ⟨fun h => EndomorphismTheory.endoMap_top_eq_bot_iff.1 (CompleteValuedLattice.eq_bot_of_val_nonpos (L := M.Sub Unit) h.le),
    fun h => by rw [endoRank, EndomorphismTheory.endoMap_top_eq_bot_iff.2 h, dim_bot]⟩
theorem rank_add_le (f g : M.toSubmoduleModel.endomorphismAlgebra) : endoRank (f + g) ≤ endoRank f + endoRank g :=
  (dim_mono (SubmoduleModel.Sub.mapEnd_add_le f g ⊤)).trans (EndomorphismTheory.dim_sup_le_add _ _)
theorem rank_neg (f : M.toSubmoduleModel.endomorphismAlgebra) : endoRank (-f) = endoRank f := by rw [endoRank, EndomorphismTheory.endoMap_neg, endoRank]
theorem rank_mul_le_both (f g : M.toSubmoduleModel.endomorphismAlgebra) : endoRank (f * g) ≤ endoRank f ∧ endoRank (f * g) ≤ endoRank g :=
  ⟨dim_mono (EndomorphismTheory.endoMap_mul_top_le f g), by rw [endoRank, SubmoduleModel.Sub.mapEnd_mul]; exact EndomorphismTheory.dim_endoMap_le f _⟩
theorem rank_add_orthogonal_idempotents {e e' : M.toSubmoduleModel.endomorphismAlgebra} (he : e * e = e) (hePrime : e' * e' = e') (h : e * e' = 0)
    (h' : e' * e = 0) : endoRank (e + e') = endoRank e + endoRank e' := by
  obtain ⟨sup, inf⟩ := EndomorphismTheory.orthogonal_idempotent_images (ι := Unit) he hePrime h h'
  rw [endoRank, endoRank, endoRank, ← dim_sup_add_dim_inf, ← sup, inf, dim_bot, add_zero]
theorem dist_images_le_rank_sub (f g : M.toSubmoduleModel.endomorphismAlgebra) (S : M.Sub ι) :
    ValuedLattice.dist2 (S.mapEnd f : M.Sub ι) (S.mapEnd g) ≤ 2 * Fintype.card ι * endoRank (f - g) := by
  have h₁ : _ ≤ _ * endoRank (f - g) := EndomorphismTheory.rel_map_le_card_mul_rank_sub f g S
  have h₂ : _ ≤ _ * endoRank (g - f) := EndomorphismTheory.rel_map_le_card_mul_rank_sub g f S
  rw [← neg_sub, rank_neg] at h₂
  rw [ValuedLattice.valDist_eq_rel_add_rel]
  linarith
theorem exists_rank_limit_of_cauchy (f : ℕ → M.toSubmoduleModel.endomorphismAlgebra)
    (h : ∀ ε > 0, ∃ N, ∀ m ≥ N, ∀ n ≥ N, relativeDimension (SubmoduleModel.Sub.mapEnd (f m - f n) (⊤ : M.Sub Unit)) < ε) :
    ∃ g : M.toSubmoduleModel.endomorphismAlgebra, Tendsto (fun n => relativeDimension (SubmoduleModel.Sub.mapEnd (f n - g) (⊤ : M.Sub Unit))) atTop (𝓝 0) :=
  EndomorphismTheory.exists_limit_of_cauchy f h
private def rankSeminorm (M : FiniteRankModel.{u} R) : AddGroupSeminorm M.toSubmoduleModel.endomorphismAlgebra where
  toFun := endoRank
  map_zero' := rank_eq_zero_iff2.2 rfl
  add_le' := rank_add_le
  neg' := rank_neg
theorem exists_rank_sum_of_summable {J : Type*} (f : J → M.toSubmoduleModel.endomorphismAlgebra) (h : Summable fun j => endoRank (f j)) :
    ∃ g : M.toSubmoduleModel.endomorphismAlgebra, Tendsto (fun s : Finset J => endoRank (∑ j ∈ s, f j - g)) atTop (𝓝 0) := by
  let := (rankSeminorm M).toSeminormedAddCommGroup
  have : CompleteSpace M.toSubmoduleModel.endomorphismAlgebra := Metric.complete_of_cauchySeq_tendsto fun a ha => by
    simp only [Metric.cauchySeq_iff, dist_eq_norm] at ha
    exact (exists_rank_limit_of_cauchy a ha).imp fun g hg => tendsto_iff_norm_sub_tendsto_zero.2 hg
  obtain ⟨g, hg⟩ := Summable.of_norm (f := f) h
  exact ⟨g, tendsto_iff_norm_sub_tendsto_zero.1 hg⟩
theorem exists_hom_of_unit (f : M.toSubmoduleModel.endomorphismAlgebraˣ) :
    ∃ φ : M.toSubmoduleModel.Hom M.toSubmoduleModel, PreservesDim φ ∧ ∀ ι [Fintype ι] A, φ.app ι A = A.mapEnd f.1 := by
  obtain ⟨φ, hφ⟩ := SubmoduleModel.exists_hom_of_unit f
  have inj : Function.Injective f.1.1 :=
    Function.LeftInverse.injective fun w => LinearMap.congr_fun (congrArg Subtype.val f.inv_mul) w
  exact ⟨φ, fun ι _ A => by rw [hφ, EndomorphismTheory.dim_endo_map_of_injective inj], hφ⟩
theorem exists_cell_projections {Ω : Type*} [MeasurableSpace Ω] (C : MeasureLattice Ω (M.Sub Unit)) :
    ∃ e : Set Ω → M.toSubmoduleModel.endomorphismAlgebra, e Set.univ = 1 ∧
      (∀ E F, MeasurableSet E → MeasurableSet F → e (E ∩ F) = e E * e F) ∧
      (∀ E F, MeasurableSet E → MeasurableSet F → Disjoint E F → e (E ∪ F) = e E + e F) ∧
      (∀ E, MeasurableSet E → SubmoduleModel.Sub.mapEnd (e E) ⊤ = C.cell E) ∧
      ∀ S, C.IsCellSplit S ↔ ∀ E, MeasurableSet E → SubmoduleModel.Sub.mapEnd (e E) S ≤ S := by
  obtain ⟨e, he⟩ := EndomorphismTheory.exists_cell_projections2 C
  exact ⟨e, EndomorphismTheory.cell_projection_univ he, fun _ _ => EndomorphismTheory.cell_projection_inter he, fun _ _ => EndomorphismTheory.cell_projection_union_of_disjoint he, fun E hE => (he E hE).2.1,
    EndomorphismTheory.cell_split_iff_projection_invariant he⟩
theorem compatible_of_generated {x x' : M.F} (h : Filtration2.IsOpposite x x') {𝒰 : Set (M.Sub Unit)} (h𝒰 : ∀ U ∈ 𝒰, Filtration2.IsCellSplit x x' U)
    {S : M.Sub ι} (hS : SubmoduleModel.Generated 𝒰 ι S) : Filtration2.IsCellSplit (powFiltration ι x) (powFiltration ι x') S := EndomorphismTheory.compatible_of_generated h h𝒰 hS
theorem filtration_pow_unit (x : M.F) : powFiltration Unit x = x := EndomorphismTheory.filtration_pow_unit x
end FiniteRankModel

end AuxiliaryTheory
