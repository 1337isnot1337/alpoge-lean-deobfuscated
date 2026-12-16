/- Reading edition
Finite filtration powers scale joint measures and distributions by cardinality and
preserve box sums and opposite pairs. For opposite pairs, endomorphism invariance
characterizes cell splitting and transports it via matrix maps, comaps, and generation.
-/

module

public import P.Auxiliary.E.EndomorphismGraphsAndRankCompleteness
public import P.Auxiliary.R.RankPreservingGroupActions
import P.Auxiliary.F.FiltrationBoxSumAndFirstMoments

@[expose] public section

open MeasureTheory
open scoped NNReal
noncomputable section
namespace AuxiliaryTheory.EndomorphismTheory
universe u
open SubmoduleModel SubmoduleModel.Sub FiniteRankModel MetricCone

variable {R : Type} [CommRing R] {M : FiniteRankModel.{u} R} {ι κ : Type} [Fintype ι] [Fintype κ]

theorem joint_measure_pow_filtration (x y : M.F) : Filtration2.jointMeasure (powFiltration ι x) (powFiltration ι y) = (Fintype.card ι : ℝ≥0) • Filtration2.jointMeasure x y :=
  Filtration2.jointMeasure_unique _ _ fun a b => by
    rw [measureReal_nnreal_smul_apply, Filtration2.jointMeasure_Ici_prod_Ici, powFiltration_step, powFiltration_step, ← pow_inf, val_eq_dim, val_eq_dim, dim_pow,
      NNReal.coe_natCast]

theorem law_pow_filtration (x : M.F) : (powFiltration ι x).marginalMeasure = (Fintype.card ι : ℝ≥0) • x.marginalMeasure := by
  rw [Filtration2.marginalMeasure, joint_measure_pow_filtration, Measure.map_smul _ (by fun_prop), Filtration2.marginalMeasure]

theorem powFiltration_add (x y : M.F) : powFiltration ι (x ⊞₂ y) = powFiltration ι x ⊞₂ powFiltration ι y := by
  have law : (powFiltration ι (x ⊞₂ y)).marginalMeasure = (powFiltration ι x ⊞₂ powFiltration ι y).marginalMeasure := by
    rw [law_pow_filtration, Filtration2.distribution_box, Filtration2.distribution_box, joint_measure_pow_filtration, Measure.map_smul _ (by fun_prop)]
  ext1
  funext c
  refine (ValuedLattice.eq_of_le_of_val_le ?_ (by rw [← Filtration2.distribution_Ici, ← Filtration2.distribution_Ici, law])).symm
  refine Filtration2.sum_step_le (fun a b => ?_) c
  rw [powFiltration_step, powFiltration_step, powFiltration_step, ← pow_inf]
  exact pow_mono (Filtration2.inf_step_le_box_step_add x y a b)

theorem pow_filtration_zero : powFiltration ι (0 : M.F) = 0 := by
  ext1
  funext a
  rw [powFiltration_step, Filtration2.zero_step, Filtration2.zero_step]
  split_ifs
  exacts [pow_top, pow_bot]

theorem pow_filtration_is_opposite {x x' : M.F} (h : Filtration2.IsOpposite x x') : Filtration2.IsOpposite (powFiltration ι x) (powFiltration ι x') := by
  rw [Filtration2.IsOpposite, ← powFiltration_add, h, pow_filtration_zero]

theorem filtration_pow_unit (x : M.F) : powFiltration Unit x = x := Filtration2.ext (funext fun a => pow_unit (x.step a))

theorem exists_endomorphisms_cell_split_iff {x x' : M.F} (h : Filtration2.IsOpposite x x') : ∃ E : Set M.toSubmoduleModel.endomorphismAlgebra,
    ∀ (ι : Type) [Fintype ι] (S : M.Sub ι), Filtration2.IsCellSplit (powFiltration ι x) (powFiltration ι x') S ↔ ∀ e ∈ E, S.mapEnd e ≤ S := by
  choose e he h₁ h₂ using fun a (ha : x.marginalMeasure {a} = 0) => exists_projector_of_isCompl (h.isCompl_step_of_no_atom ha)
  have cut : ∀ (ι : Type) [Fintype ι] (S : M.Sub ι) a ha,
      S.mapEnd (e a ha) ≤ S ↔ S = S ⊓ (powFiltration ι x).step a ⊔ S ⊓ (powFiltration ι x').step (-a) := fun ι _ S a ha => by
    rw [mapEnd_le_iff_split (he a ha), endo_map_top_eq_pow, endo_map_top_eq_pow (1 - e a ha), h₁, h₂, powFiltration_step, powFiltration_step]
  refine ⟨{f | ∃ a ha, e a ha = f}, fun ι _ S => ((pow_filtration_is_opposite h).isCellSplit_iff S).trans ⟨?_, fun hS a ha => ?_⟩⟩
  · rintro hS _ ⟨a, ha, rfl⟩
    exact (cut ι S a ha).2 (hS a (by rw [law_pow_filtration, Measure.smul_apply, ha, _root_.smul_zero]))
  · obtain _ | _ := isEmpty_or_nonempty ι
    · exact Subtype.ext (Subsingleton.elim _ _)
    · rw [law_pow_filtration, Measure.smul_apply, smul_eq_zero] at ha
      have atom := ha.resolve_left (Nat.cast_ne_zero.2 Fintype.card_ne_zero)
      exact (cut ι S a atom).1 (hS _ ⟨a, atom, rfl⟩)

theorem cell_split_pow_map {x x' : M.F} (h : Filtration2.IsOpposite x x') (t : Matrix κ ι R) {S : M.Sub ι}
    (hS : Filtration2.IsCellSplit (powFiltration ι x) (powFiltration ι x') S) : Filtration2.IsCellSplit (powFiltration κ x) (powFiltration κ x') (S.map t) := by
  obtain ⟨E, hE⟩ := exists_endomorphisms_cell_split_iff h
  refine (hE κ _).2 fun e he => ?_
  rw [mapEnd_map]
  exact Sub.map_mono2 t ((hE ι S).1 hS e he)

theorem cell_split_pow_comap {x x' : M.F} (h : Filtration2.IsOpposite x x') (t : Matrix κ ι R) {S : M.Sub κ}
    (hS : Filtration2.IsCellSplit (powFiltration κ x) (powFiltration κ x') S) : Filtration2.IsCellSplit (powFiltration ι x) (powFiltration ι x') (S.comap2 t) := by
  obtain ⟨E, hE⟩ := exists_endomorphisms_cell_split_iff h
  refine (hE ι _).2 fun e he => ?_
  rw [← map_le_iff_le_comap2, ← mapEnd_map]
  exact (map_end_mono e (map_comap_le2 t S)).trans ((hE κ S).1 hS e he)

theorem compatible_of_generated {x x' : M.F} (h : Filtration2.IsOpposite x x') {𝒰 : Set (M.Sub Unit)} (h𝒰 : ∀ U ∈ 𝒰, Filtration2.IsCellSplit x x' U)
    {S : M.Sub ι} (hS : Generated 𝒰 ι S) : Filtration2.IsCellSplit (powFiltration ι x) (powFiltration ι x') S := by
  induction hS with
  | gen hU => rw [filtration_pow_unit, filtration_pow_unit]; exact h𝒰 _ hU
  | bot => exact (pow_filtration_is_opposite h).compatible_elements_closed.1
  | inf _ _ a b => exact (pow_filtration_is_opposite h).compatible_elements_closed.2.2.2.1 a b
  | sup _ _ a b => exact (pow_filtration_is_opposite h).compatible_elements_closed.2.2.1 a b
  | map t _ a => exact cell_split_pow_map h t a
  | comap t _ a => exact cell_split_pow_comap h t a

end AuxiliaryTheory.EndomorphismTheory
