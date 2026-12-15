/- Reading edition
Shows that the power filtration over a finite index type scales the joint measure, law,
and first moment by the cardinality, respects box sums and zero, and transports split
subspaces through matrices.
-/

module

public import P.Auxiliary.E.EndomorphismImagesAndDimension
public import P.Auxiliary.G.GroupActionsOnFiltrationSpaces
import P.Auxiliary.F.FiltrationAdditionAndFirstMoments

@[expose] public section

open MeasureTheory
open scoped NNReal
noncomputable section
namespace AuxiliaryTheory.EndomorphismTheory
universe u
open SubmoduleModel SubmoduleModel.Sub FiniteRankModel MetricCone

variable {R : Type} [CommRing R] {M : FiniteRankModel.{u} R} {ι κ : Type} [Fintype ι] [Fintype κ]

theorem joint_measure_pow_filtration (x y : M.F) :
    Filtration2.jointMeasure (powFiltration ι x) (powFiltration ι y) = (Fintype.card ι : ℝ≥0) • Filtration2.jointMeasure x y := by
  refine Filtration2.jointMeasure_unique _ _ fun a b => ?_
  rw [powFiltration_step, powFiltration_step, ← pow_inf, val_eq_dim, dim_pow, ← val_eq_dim, ← Filtration2.jointMeasure_Ici_prod_Ici]
  simp

theorem law_pow_filtration (x : M.F) : (powFiltration ι x).extendedGroupLaw = (Fintype.card ι : ℝ≥0) • x.extendedGroupLaw := by
  simp only [Filtration2.extendedGroupLaw, joint_measure_pow_filtration]
  exact Measure.map_smul _ measurable_fst.aemeasurable

private theorem firstMoment_powFiltration2 (x : M.F) : (powFiltration ι x).mean2 = Fintype.card ι * x.mean2 := by
  simp only [Filtration2.mean2, law_pow_filtration, integral_smul_nnreal_measure, NNReal.smul_def, smul_eq_mul,
    NNReal.coe_natCast]

theorem powFiltration_add (x y : M.F) : powFiltration ι (x ⊞₂ y) = powFiltration ι x ⊞₂ powFiltration ι y := by
  refine (Filtration2.box_eq_of_step_and_firstMoment_le (fun a b => ?_) ?_).symm
  · rw [powFiltration_step, powFiltration_step, powFiltration_step, ← pow_inf]
    exact pow_mono (Filtration2.inf_step_le_box_step_add x y a b)
  · rw [firstMoment_powFiltration2, firstMoment_powFiltration2, firstMoment_powFiltration2, Filtration2.degree_box, mul_add]

theorem pow_filtration_zero : powFiltration ι (0 : M.F) = 0 := by
  refine Filtration2.ext_of_dense dense_univ fun a _ => ?_
  rw [powFiltration_step, Filtration2.zero_step, Filtration2.zero_step]
  split_ifs <;> simp

theorem pow_filtration_is_opposite {x x' : M.F} (h : Filtration2.IsOpposite x x') : Filtration2.IsOpposite (powFiltration ι x) (powFiltration ι x') := by
  unfold Filtration2.IsOpposite at *
  rw [← powFiltration_add, h, pow_filtration_zero]

theorem filtration_pow_unit (x : M.F) : powFiltration Unit x = x :=
  Filtration2.ext_of_dense dense_univ fun a _ => by rw [powFiltration_step, pow_unit]

theorem exists_idempotents_cell_split_iff {x x' : M.F} (h : Filtration2.IsOpposite x x') : ∃ E : Set M.toSubmoduleModel.endomorphismAlgebra,
    ∀ (ι : Type) [Fintype ι] (S : M.Sub ι),
      Filtration2.IsCellSplit (powFiltration ι x) (powFiltration ι x') S ↔ ∀ e ∈ E, S.mapEnd e ≤ S := by
  refine ⟨{e | ∃ a, x.extendedGroupLaw {a} = 0 ∧ e * e = e ∧ mapEnd e ⊤ = x.step a ∧
    mapEnd (1 - e) ⊤ = x'.step (-a)}, fun ι _ S => ?_⟩
  rw [(pow_filtration_is_opposite h).isCellSplit_iff]
  simp only [law_pow_filtration, powFiltration_step]
  constructor
  · rintro hS e ⟨a, ha, he, h1, h2⟩
    rw [mapEnd_le_iff_split he, endo_map_top_eq_pow, endo_map_top_eq_pow (1 - e), h1, h2]
    exact hS a (by simp [ha])
  · intro hS a ha
    by_cases h0 : x.extendedGroupLaw {a} = 0
    · obtain ⟨e, he, h1, h2⟩ := exists_projector_of_isCompl (h.isCompl_step_of_no_atom h0)
      have := (mapEnd_le_iff_split he S).1 (hS e ⟨a, h0, he, h1, h2⟩)
      rwa [endo_map_top_eq_pow, endo_map_top_eq_pow (1 - e), h1, h2] at this
    · have : IsEmpty ι := by simpa [h0, Fintype.card_eq_zero_iff] using ha
      refine Sub.ext fun y => ?_
      rw [show y = 0 from funext isEmptyElim]
      exact iff_of_true (zero_mem _) (zero_mem _)

theorem cell_split_pow_map {x x' : M.F} (h : Filtration2.IsOpposite x x') (t : Matrix κ ι R) {S : M.Sub ι}
    (hS : Filtration2.IsCellSplit (powFiltration ι x) (powFiltration ι x') S) :
    Filtration2.IsCellSplit (powFiltration κ x) (powFiltration κ x') (S.map t) := by
  obtain ⟨E, hE⟩ := exists_idempotents_cell_split_iff h
  refine (hE κ _).2 fun e he => ?_
  rw [mapEnd_map]
  exact map_mono2 t ((hE ι S).1 hS e he)

theorem cell_split_pow_comap {x x' : M.F} (h : Filtration2.IsOpposite x x') (t : Matrix κ ι R) {S : M.Sub κ}
    (hS : Filtration2.IsCellSplit (powFiltration κ x) (powFiltration κ x') S) :
    Filtration2.IsCellSplit (powFiltration ι x) (powFiltration ι x') (S.comap2 t) := by
  obtain ⟨E, hE⟩ := exists_idempotents_cell_split_iff h
  refine (hE ι _).2 fun e he => ?_
  have hS' := (hE κ S).1 hS e he
  rw [le_iff_pointwise]
  intro y hy
  obtain ⟨z, hz, rfl⟩ := mem_mapEnd.1 hy
  rw [mem_comap2] at hz ⊢
  have hc : act2 _ t (fun i => e.1 (z i)) = fun k => e.1 (act2 _ t z k) := by
    funext k
    simp [arithmeticAction_apply, map_sum, map_smul]
  rw [hc]
  exact le_iff_pointwise.1 hS' (mem_mapEnd.2 ⟨_, hz, rfl⟩)

theorem compatible_of_generated {x x' : M.F} (h : Filtration2.IsOpposite x x') {𝒰 : Set (M.Sub Unit)}
    (h𝒰 : ∀ U ∈ 𝒰, Filtration2.IsCellSplit x x' U)
    {S : M.Sub ι} (hS : Generated 𝒰 ι S) : Filtration2.IsCellSplit (powFiltration ι x) (powFiltration ι x') S := by
  induction hS with
  | @gen U hU => rw [filtration_pow_unit, filtration_pow_unit]; exact h𝒰 U hU
  | bot ι => exact (pow_filtration_is_opposite h).compatible_elements_closed.1
  | inf _ _ ha hb => exact (pow_filtration_is_opposite h).compatible_elements_closed.2.2.2.1 ha hb
  | sup _ _ ha hb => exact (pow_filtration_is_opposite h).compatible_elements_closed.2.2.1 ha hb
  | map t _ ha => exact cell_split_pow_map h t ha
  | comap t _ hb => exact cell_split_pow_comap h t hb

end AuxiliaryTheory.EndomorphismTheory
