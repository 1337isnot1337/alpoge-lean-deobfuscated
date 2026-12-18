/- Reading edition
Evaluates weylOrUnipotent, clears g(1,0) for g in SL2(K) via its first-column ratio,
and realizes distinct column ratios in SL2(K). Shows unitAction preserves zero,
opposite filtrations, and indicators and cell splittings of stabilized submodules.
-/

module

public import P.PrimeCoordinates.S.SL2ActionOnGradedFiltrations
public import P.PrimeCoordinates.G.GradedBlocksAndTailStabilizers

@[expose] public section

noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates
open MetricCone Matrix
variable {K : Type} [Field K] {M : FiniteRankModel.{0} K}

theorem projective_rep_infty_val : (weylOrUnipotent (K := K) OnePoint.infty).1 = !![0, -1; 1, 0] := rfl

theorem projective_rep_coe_val (a : K) : (weylOrUnipotent (a : OnePoint K)).1 = !![1, 0; a, 1] := rfl

theorem projective_rep_infty_eq_product : weylOrUnipotent (K := K) OnePoint.infty = weylElement lowerUnipotent upperUnipotent 1 := by
  refine Subtype.ext ?_
  simp only [projective_rep_infty_val, weylElement, Matrix.SpecialLinearGroup.coe_mul]
  simp [lowerUnipotent, upperUnipotent]

theorem inv_projective_rep_mul_entry_eq_zero (g : SpecialLinearGroup (Fin 2) K) : ((weylOrUnipotent
    (projectiveRatio (g 0 0) (g 1 0)))⁻¹ * g) 1 0 = 0 := by
  unfold projectiveRatio
  split_ifs with h <;>
    simp [projective_rep_infty_val, projective_rep_coe_val, adjugate_fin_two, Matrix.mul_apply, Fin.sum_univ_two, h]

theorem exists_sl2_of_distinct_column_ratios {s s' : OnePoint K} (h : s ≠ s') :
    ∃ g : SpecialLinearGroup (Fin 2) K, projectiveRatio (g 0 0) (g 1 0) = s ∧ projectiveRatio (g 0 1) (g 1 1) = s' := by
  induction s using OnePoint.rec with
  | infty =>
    induction s' using OnePoint.rec with
    | infty => exact absurd rfl h
    | coe b => exact ⟨⟨!![0, -1; 1, -b], by simp [det_fin_two]⟩, by simp [projectiveRatio], by simp [projectiveRatio]⟩
  | coe a =>
    induction s' using OnePoint.rec with
    | infty => exact ⟨lowerUnipotent a, by simp [projectiveRatio, lowerUnipotent], by simp [projectiveRatio, lowerUnipotent]⟩
    | coe b =>
      have hab : b - a ≠ 0 := sub_ne_zero.2 fun e => h (by rw [e])
      refine ⟨⟨!![1, (b - a)⁻¹; a, (b - a)⁻¹ * b], ?_⟩, by simp [projectiveRatio], ?_⟩
      · rw [det_fin_two_of]
        field_simp
      · simp [projectiveRatio, hab, mul_right_comm _ b]

theorem unit_action_zero (u : M.toSubmoduleModel.endomorphismAlgebraˣ) : unitAction u (0 : M.F) = 0 := unitAction_eq_of_stab fun a => by
  rw [Filtration2.zero_step]
  split_ifs
  exacts [Stab.top _, Stab.bot _]

theorem unit_action_indicator_of_stab {u : M.toSubmoduleModel.endomorphismAlgebraˣ} {T : M.Sub Unit} (h :
    Stab u.1 T) : unitAction u (Filtration2.indicator2 T) = Filtration2.indicator2 T :=
  unitAction_eq_of_stab fun a => by
    rw [Filtration2.step_indicator]
    split_ifs
    exacts [Stab.top _, h, Stab.bot _]

theorem is_opposite_unit_action (u : M.toSubmoduleModel.endomorphismAlgebraˣ) {x x' : M.F} (h :
    Filtration2.IsOpposite x x') : Filtration2.IsOpposite (unitAction u x) (unitAction u x') := by
  rw [Filtration2.IsOpposite, ← unitAction_box, h, unit_action_zero]

theorem is_cell_split_unit_action_of_stab {u : M.toSubmoduleModel.endomorphismAlgebraˣ} {x x' : M.F} {T : M.Sub Unit} (hT : Stab u.1 T)
    (h : Filtration2.IsCellSplit x x' T) : Filtration2.IsCellSplit (unitAction u x) (unitAction u x') T := by
  rwa [Filtration2.IsCellSplit, ← unit_action_indicator_of_stab hT, unitAction_gram, unitAction_gram]
end AuxiliaryTheory.PrimeCoordinates
