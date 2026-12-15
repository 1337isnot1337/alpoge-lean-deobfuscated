/- Reading edition
Defines a growth rate of endomorphisms as the dimension of their image and proves
subadditivity, idempotent additivity and completeness, then builds projection-valued
measures that characterize cell-split subspaces for opposite filtrations.
-/

module

public import P.Auxiliary.G.GroupActionsOnFiltrationSpaces
public import P.Auxiliary.M.MeasureLatticeLevelSetFiltrations
import P.Auxiliary.C.CellIdempotentsFromMeasurableSets
import P.Auxiliary.P.PowerFiltrationScaling

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
universe u

namespace FiniteRankModel
variable {R : Type} [CommRing R] {M : FiniteRankModel.{u} R} {ι : Type} [Fintype ι]
open MetricCone
theorem exists_idempotent_of_opposite {x x' : M.F} (h : Filtration2.IsOpposite x x') (a : ℝ) (ha : x.extendedGroupLaw {a} = 0) :
    ∃ e : M.toSubmoduleModel.endomorphismAlgebra, e * e = e ∧ SubmoduleModel.Sub.mapEnd e ⊤ = x.step a ∧
      SubmoduleModel.Sub.mapEnd (1 - e) ⊤ = x'.step (-a) :=
  SubmoduleModel.exists_projector_of_isCompl (h.isCompl_step_of_no_atom ha)
theorem compatible_iff_inner_add_eq_zero {x x' : M.F} (h : Filtration2.IsOpposite x x') (_hm : x.mean2 = 0) (S : M.Sub Unit) :
    Filtration2.IsCellSplit x x' S ↔
    ∀ a, x.extendedGroupLaw {a} = 0 → S = (S ⊓ x.step a) ⊔ (S ⊓ x'.step (-a)) :=
  h.isCellSplit_iff S
def growthRate (f : M.toSubmoduleModel.endomorphismAlgebra) : ℝ := size2 (SubmoduleModel.Sub.mapEnd f (⊤ : M.Sub Unit))
theorem growth_rate_nonneg2 (f : M.toSubmoduleModel.endomorphismAlgebra) : 0 ≤ growthRate f := ENNReal.toReal_nonneg
theorem rank_eq_zero_iff2 {f : M.toSubmoduleModel.endomorphismAlgebra} : growthRate f = 0 ↔ f = 0 := by
  rw [growthRate, ← EndomorphismTheory.endoMap_top_eq_bot_iff]
  exact ⟨fun h => of_not_not fun hNeBot =>
    (dim_strictMono (bot_lt_iff_ne_bot.2 hNeBot)).ne (dim_bot.trans h.symm), fun h => by rw [h, dim_bot]⟩
theorem rank_add_le (f g : M.toSubmoduleModel.endomorphismAlgebra) : growthRate (f + g) ≤ growthRate f + growthRate g :=
  (dim_strictMono.monotone (SubmoduleModel.Sub.mapEnd_add_le f g ⊤)).trans (EndomorphismTheory.dim_sup_le_add _ _)
theorem rank_neg (f : M.toSubmoduleModel.endomorphismAlgebra) : growthRate (-f) = growthRate f :=
  congrArg size2 (EndomorphismTheory.endoMap_neg f ⊤)
theorem rank_mul_le_both (f g : M.toSubmoduleModel.endomorphismAlgebra) : growthRate (f * g) ≤ growthRate f ∧ growthRate (f * g) ≤ growthRate g := by
  refine ⟨dim_strictMono.monotone (EndomorphismTheory.endoMap_mul_top_le f g), ?_⟩
  rw [growthRate, growthRate, SubmoduleModel.Sub.mapEnd_mul]
  exact EndomorphismTheory.dim_endoMap_le f _
theorem rank_add_orthogonal_idempotents {e e' : M.toSubmoduleModel.endomorphismAlgebra} (he : e * e = e) (hOneLeE4 : e' * e' = e') (h : e * e' = 0)
    (h' : e' * e = 0) : growthRate (e + e') = growthRate e + growthRate e' := by
  obtain ⟨hs, hi⟩ := EndomorphismTheory.orthogonal_idempotent_images (ι := Unit) he hOneLeE4 h h'
  have hm := dim_sup_add_dim_inf (SubmoduleModel.Sub.mapEnd e (⊤ : M.Sub Unit)) (SubmoduleModel.Sub.mapEnd e' ⊤)
  rw [hi, dim_bot, add_zero] at hm
  rw [growthRate, hs, hm, growthRate, growthRate]
theorem dist_images_le_rank_sub (f g : M.toSubmoduleModel.endomorphismAlgebra) (S : M.Sub ι) :
    ValuedLattice.dist2 (S.mapEnd f : M.Sub ι) (S.mapEnd g) ≤ 2 * Fintype.card ι * growthRate (f - g) := by
  have h₂ := EndomorphismTheory.rel_map_le_dim_sub_add g f S
  rw [← neg_sub, ← growthRate, rank_neg, growthRate] at h₂
  rw [ValuedLattice.valDist_eq_rel_add_rel, growthRate]
  linarith [EndomorphismTheory.rel_map_le_dim_sub_add f g S]
theorem exists_rank_limit_of_cauchy (f : ℕ → M.toSubmoduleModel.endomorphismAlgebra)
    (h : ∀ ε > 0, ∃ N, ∀ m ≥ N, ∀ n ≥ N, size2 (SubmoduleModel.Sub.mapEnd (f m - f n) (⊤ : M.Sub Unit)) < ε) :
    ∃ g : M.toSubmoduleModel.endomorphismAlgebra,
      Tendsto (fun n => size2 (SubmoduleModel.Sub.mapEnd (f n - g) (⊤ : M.Sub Unit))) atTop (𝓝 0) :=
  EndomorphismTheory.exists_limit_of_cauchy f h
theorem exists_rank_sum_of_summable {J : Type*} (f : J → M.toSubmoduleModel.endomorphismAlgebra) (h : Summable fun j => growthRate (f j)) :
    ∃ g : M.toSubmoduleModel.endomorphismAlgebra, Tendsto (fun s : Finset J => growthRate (∑ j ∈ s, f j - g)) atTop (𝓝 0) := by
  let _ : SeminormedAddCommGroup M.toSubmoduleModel.endomorphismAlgebra := AddGroupSeminorm.toSeminormedAddCommGroup
    { toFun := growthRate, map_zero' := rank_eq_zero_iff2.2 rfl, add_le' := rank_add_le, neg' := rank_neg }
  have : CompleteSpace M.toSubmoduleModel.endomorphismAlgebra := Metric.complete_of_cauchySeq_tendsto fun u hu =>
    (exists_rank_limit_of_cauchy u fun ε hε => (Metric.cauchySeq_iff.1 hu ε hε).imp fun _ hN m hm n hn =>
      (dist_eq_norm (u m) (u n)).symm.trans_lt (hN m hm n hn)).imp fun _ hg =>
      tendsto_iff_norm_sub_tendsto_zero.2 hg
  obtain ⟨g, hg⟩ := Summable.of_norm (f := f) h
  exact ⟨g, tendsto_iff_norm_sub_tendsto_zero.1 hg⟩
theorem exists_hom_of_unit (f : M.toSubmoduleModel.endomorphismAlgebraˣ) :
    ∃ φ : M.toSubmoduleModel.Hom M.toSubmoduleModel, PreservesDim φ ∧ ∀ ι [Fintype ι] A, φ.app ι A = A.mapEnd f.1 := by
  obtain ⟨φ, hφ⟩ := SubmoduleModel.exists_hom_of_unit f
  have hl : Function.LeftInverse f⁻¹.1.1 f.1.1 := fun w => congrArg (·.1 w) f.inv_mul
  exact ⟨φ, fun ι _ A => by rw [hφ]; exact EndomorphismTheory.dim_endo_map_of_injective hl.injective A, hφ⟩
theorem exists_cell_projections {Ω : Type*} [MeasurableSpace Ω] (C : MeasureLattice Ω (M.Sub Unit)) :
    ∃ e : Set Ω → M.toSubmoduleModel.endomorphismAlgebra, e Set.univ = 1 ∧
      (∀ E F, MeasurableSet E → MeasurableSet F → e (E ∩ F) = e E * e F) ∧
      (∀ E F, MeasurableSet E → MeasurableSet F → Disjoint E F → e (E ∪ F) = e E + e F) ∧
      (∀ E, MeasurableSet E → SubmoduleModel.Sub.mapEnd (e E) ⊤ = C.cell E) ∧
      ∀ S, C.IsCellSplit S ↔ ∀ E, MeasurableSet E → SubmoduleModel.Sub.mapEnd (e E) S ≤ S := by
  obtain ⟨e, he⟩ := EndomorphismTheory.exists_cell_projections2 C
  exact ⟨e, EndomorphismTheory.cell_projection_univ he, fun _ _ hE hF => EndomorphismTheory.cell_projection_inter he hE hF,
    fun _ _ hE hF hd => EndomorphismTheory.cell_projection_union_of_disjoint he hE hF hd, fun E hE => (he E hE).2.1,
    EndomorphismTheory.cell_split_iff_projection_invariant he⟩
theorem compatible_of_generated {x x' : M.F} (h : Filtration2.IsOpposite x x') {𝒰 : Set (M.Sub Unit)}
    (h𝒰 : ∀ U ∈ 𝒰, Filtration2.IsCellSplit x x' U)
    {S : M.Sub ι} (hS : SubmoduleModel.Generated 𝒰 ι S) : Filtration2.IsCellSplit (powFiltration ι x) (powFiltration ι x') S :=
  EndomorphismTheory.compatible_of_generated h h𝒰 hS
theorem filtration_pow_unit (x : M.F) : powFiltration Unit x = x := EndomorphismTheory.filtration_pow_unit x
end FiniteRankModel

end AuxiliaryTheory
