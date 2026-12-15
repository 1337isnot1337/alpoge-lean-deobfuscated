/- Reading edition
Uses independent line samples, renaming estimates and stabilizer projection to transfer
approximate comparisons in both directions with error 6d + 2√(20ltπ).
-/

import P.Arithmetic.P.PreliminaryComparisonPrinciplesPart2
import P.PrimeCoordinates.M.ModularReductionLevelLiftPart2

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.E.PreliminaryApproximation
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.PrimeCoordinates.EquivariantPartitions MetricCone TowerApproximation

namespace ProjectedCutComparison

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResidueClosureModel p} {j : ℕ} {l θ R : ℝ≥0} {t π : ℝ}
  {x q y y₄ : LevelFunction W (j + 1)} {x' y' : LevelFunction W j}

omit [NeZero p] in
theorem threePointCut_linePoint_six (θ : ℝ≥0) (y : LevelFunction W (j + 1)) (y' : LevelFunction W j) (E₁ E₂ : SampleDomain → ZMod (p ^ (j + 1))) :
    shiftedThreePointCut θ y y' (linearCombo E₁ E₂ 6) E₂ = cutThreePointAtSix θ fun v => y (linearCombo E₁ E₂ (sampleDegrees v)) ⊞₂ y'.up (j + 1) E₂ := by
  unfold shiftedThreePointCut
  congr 1
  funext v
  congr 2
  funext ω
  simp only [linearCombo]
  push_cast
  ring

theorem eqv_up_succ {z : LevelFunction W j} (hz : Eqv z) : Eqv (z.up (j + 1)) := hz.comp (balanced_reduce (Nat.le_succ j))

theorem line_box_fixedByStabilizer (hy : Eqv y) (hy' : Eqv y') {E₁ E₂ : SampleDomain → ZMod (p ^ (j + 1))} (hE : Uniform2 (pair2 E₁ E₂)) (v : ℤ) :
    Invariant2 (pair2 E₁ E₂) (y (linearCombo E₁ E₂ v) ⊞₂ y'.up (j + 1) E₂) :=
  fixed_box ((hy.perm_apply_eq_of_fixes_torsion (nondegenerate_pair_iff.1 (nondegenerate_line_point_pair hE v)).1).mono (line_point_factors_through (fst_factors_through_pair _ _) (snd_factors_through_pair _ _) v))
    (((eqv_up_succ hy').perm_apply_eq_of_fixes_torsion (nondegenerate_pair_iff.1 hE).2.1).mono (snd_factors_through_pair _ _))

variable [W.IsDense]

theorem independent_line_boxes_regroup (hd : ThreePointSplit l θ R t x x' q) (hy : Eqv y) (hy' : Eqv y')
    {A₁ A₂ E₁ E₂ : SampleDomain → ZMod (p ^ (j + 1))} (hA : Uniform2 (pair2 A₁ A₂)) (hE : Uniform2 (pair2 E₁ E₂))
    (hi : Indep (pair2 A₁ A₂) (pair2 E₁ E₂)) (v : ℤ) :
    (l • x (linearCombo A₁ A₂ v) ⊞₂ l • x'.up (j + 1) A₂) ⊞₂ (y (linearCombo E₁ E₂ v) ⊞₂ y'.up (j + 1) E₂) =
      (l • x'.up (j + 1) A₂ ⊞₂ y'.up (j + 1) E₂) ⊞₂ (l • x (linearCombo A₁ A₂ v) ⊞₂ y (linearCombo E₁ E₂ v)) := by
  obtain ⟨hNondegenerate9, hAFirst, iL⟩ := nondegenerate_pair_iff.1 (nondegenerate_line_point_pair hA v)
  have hx' := RowInterpolation.symmetric_up2 (Nat.le_succ j) hd.symmetric2.2.1
  refine box_interchange_of_indep iL (indep_line_point_pair hi v) ((hd.symmetric2.1.outputNode _ hNondegenerate9).smul _) (fixed_smul (hd.symmetric2.1.eqv.perm_apply_eq_of_fixes_torsion hNondegenerate9) _)
    ((hx'.outputNode _ hAFirst).smul _) (fixed_smul (hx'.eqv.perm_apply_eq_of_fixes_torsion hAFirst) _)
    ((hy.perm_apply_eq_of_fixes_torsion (nondegenerate_pair_iff.1 (nondegenerate_line_point_pair hE v)).1).mono (line_point_factors_through (fst_factors_through_pair _ _) (snd_factors_through_pair _ _) v))
    (((eqv_up_succ hy').perm_apply_eq_of_fixes_torsion (nondegenerate_pair_iff.1 hE).2.1).mono (snd_factors_through_pair _ _))

theorem projected_cut_dist_le (hp : 7 ≤ p) (hd : ThreePointSplit l θ R t x x' q) (hy : Eqv y) (hy' : Eqv y') (ht : 0 ≤ t)
    (hπ : ∀ E E₂, Uniform2 (pair2 E E₂) → norm2 (fixedProj (shiftedThreePointCut θ y y' E E₂)) ≤ π)
    {A₁ A₂ E₁ E₂ : SampleDomain → ZMod (p ^ (j + 1))} (hA : Uniform2 (pair2 A₁ A₂)) (hE : Uniform2 (pair2 E₁ E₂))
    (hi : Indep (pair2 A₁ A₂) (pair2 E₁ E₂)) (σ : RenamingGroup) {δ : ℝ}
    (hσ : ∀ v : Fin 3,
      dist (σ • ((l • x'.up (j + 1) A₂ ⊞₂ y'.up (j + 1) E₂) ⊞₂ (l • x (linearCombo A₁ A₂ (sampleDegrees v)) ⊞₂ y (linearCombo E₁ E₂ (sampleDegrees v)))))
        ((l • x'.up (j + 1) A₂ ⊞₂ y'.up (j + 1) E₂) ⊞₂ (l • x (linearCombo A₁ A₂ (sampleDegrees v)) ⊞₂ y (linearCombo E₁ E₂ (sampleDegrees v)))) ≤ δ) :
    dist (σ • ((q (linearCombo A₁ A₂ 6) ⊞₂ R • x'.up (j + 1) A₂) ⊞₂ shiftedThreePointCut θ y y' (linearCombo E₁ E₂ 6) E₂))
      ((q (linearCombo A₁ A₂ 6) ⊞₂ R • x'.up (j + 1) A₂) ⊞₂ shiftedThreePointCut θ y y' (linearCombo E₁ E₂ 6) E₂) ≤
        3 * δ + 2 * √(20 * l * t * π) := by
  have hx' := RowInterpolation.symmetric_up2 (Nat.le_succ j) hd.symmetric2.2.1
  have split := hd.split A₁ A₂ (pair2 E₁ E₂) (fun v => y (linearCombo E₁ E₂ (sampleDegrees v)) ⊞₂ y'.up (j + 1) E₂) hA hi
    fun v => line_box_fixedByStabilizer hy hy' hE _
  have hπ' := hπ _ _ (nondegenerate_line_point_pair hE 6)
  rw [threePointCut_linePoint_six] at hπ' ⊢
  set u := (q (linearCombo A₁ A₂ 6) ⊞₂ R • x'.up (j + 1) A₂) ⊞₂
    cutThreePointAtSix θ fun v => y (linearCombo E₁ E₂ (sampleDegrees v)) ⊞₂ y'.up (j + 1) E₂
  set w := cutThreePointAtSix θ fun v => (l • x (linearCombo A₁ A₂ (sampleDegrees v)) ⊞₂ l • x'.up (j + 1) A₂) ⊞₂ (y (linearCombo E₁ E₂ (sampleDegrees v)) ⊞₂ y'.up (j + 1) E₂)
  have hDistLe : dist w u ≤ √(20 * l * t * π) := by
    refine Real.le_sqrt_of_sq_le (split.trans ?_)
    have : (0 : ℝ) ≤ 20 * l * t := by positivity
    exact mul_le_mul_of_nonneg_left hπ' this
  have hLocPair : Loc (pair2 (pair2 A₁ A₂) (pair2 E₁ E₂)) := hA.1.pair2 hE.1
  have fl : ∀ v : Fin 3, Invariant2 (pair2 (pair2 A₁ A₂) (pair2 E₁ E₂))
      ((l • x (linearCombo A₁ A₂ (sampleDegrees v)) ⊞₂ l • x'.up (j + 1) A₂) ⊞₂ (y (linearCombo E₁ E₂ (sampleDegrees v)) ⊞₂ y'.up (j + 1) E₂)) := fun v => by
    obtain ⟨hNondegenerate9, hAFirst, -⟩ := nondegenerate_pair_iff.1 (nondegenerate_line_point_pair hA (sampleDegrees v))
    refine fixed_box (fixed_box ?_ ?_) ((line_box_fixedByStabilizer hy hy' hE _).mono (snd_factors_through_pair _ _))
    · exact ((fixed_smul (hd.symmetric2.1.eqv.perm_apply_eq_of_fixes_torsion hNondegenerate9) _).mono (line_point_factors_through (fst_factors_through_pair _ _) (snd_factors_through_pair _ _) _)).mono
        (fst_factors_through_pair _ _)
    · exact ((fixed_smul (hx'.eqv.perm_apply_eq_of_fixes_torsion hAFirst) _).mono (snd_factors_through_pair _ _)).mono (fst_factors_through_pair _ _)
  have move : dist (σ • w) w ≤ 3 * δ := by
    refine (dist_smul_cut_three_point_le_sum hp hLocPair fl θ σ).trans ((Finset.sum_le_card_nsmul _ _ δ fun v _ => ?_).trans_eq (by simp))
    rw [independent_line_boxes_regroup hd hy hy' hA hE hi]
    exact hσ v
  have hTri := dist_triangle4 (σ • u) (σ • w) w u
  rw [_root_.dist_smul, dist_comm u w] at hTri
  linarith

theorem stabilizerProj_combined_cut (hp : 7 ≤ p) (hd : ThreePointSplit l θ R t x x' q) (hy : Eqv y) (hy' : Eqv y') (hr : isProjectedCut θ y y' y₄)
    {A₁ A₂ E₁ E₂ : SampleDomain → ZMod (p ^ (j + 1))} (hA : Uniform2 (pair2 A₁ A₂)) (hE : Uniform2 (pair2 E₁ E₂))
    (hi : Indep (pair2 A₁ A₂) (pair2 E₁ E₂)) :
    stabilizerProj (pair2 (linearCombo A₁ A₂ 6) (linearCombo E₁ E₂ 6)) ((q (linearCombo A₁ A₂ 6) ⊞₂ R • x'.up (j + 1) A₂) ⊞₂ shiftedThreePointCut θ y y' (linearCombo E₁ E₂ 6) E₂) =
      q (linearCombo A₁ A₂ 6) ⊞₂ y₄ (linearCombo E₁ E₂ 6) := by
  obtain ⟨hNondegenerate9, hAFirst, iL⟩ := nondegenerate_pair_iff.1 (nondegenerate_line_point_pair hA 6)
  have hx' := RowInterpolation.symmetric_up2 (Nat.le_succ j) hd.symmetric2.2.1
  rw [hr.2 _ _ (nondegenerate_line_point_pair hE 6)]
  refine proj_pair_box_of_indep iL (indep_line_point_pair hi 6) (line_point_factors_through (fst_factors_through_pair _ _) (snd_factors_through_pair _ _) 6) (hd.symmetric2.2.2.outputNode _ hNondegenerate9)
    (hd.symmetric2.2.2.eqv.perm_apply_eq_of_fixes_torsion hNondegenerate9) ((hx'.outputNode _ hAFirst).smul _) (fixed_smul (hx'.eqv.perm_apply_eq_of_fixes_torsion hAFirst) _) ?_
  rw [threePointCut_linePoint_six]
  exact fixed_cut_three_point hp hE.1 (fun v => line_box_fixedByStabilizer hy hy' hE _) θ

theorem projected_cut_approx_rename (hp : 7 ≤ p) (hd : ThreePointSplit l θ R t x x' q) (hy : Eqv y) (hy' : Eqv y')
    (hr : isProjectedCut θ y y' y₄) (ht : 0 ≤ t) (hπ : ∀ E E₂, Uniform2 (pair2 E E₂) → norm2 (fixedProj (shiftedThreePointCut θ y y' E E₂)) ≤ π)
    {A₁ A₂ E₁ E₂ : SampleDomain → ZMod (p ^ (j + 1))} (hA : Uniform2 (pair2 A₁ A₂)) (hE : Uniform2 (pair2 E₁ E₂))
    (hi : Indep (pair2 A₁ A₂) (pair2 E₁ E₂)) (σ : RenamingGroup) {δ : ℝ}
    (keep : determinedBy (rename2 σ (pair2 (linearCombo A₁ A₂ 6) (linearCombo E₁ E₂ 6))) (pair2 (linearCombo A₁ A₂ 6) (linearCombo E₁ E₂ 6)))
    (hPairDeterminedByRename : determinedBy (pair2 (linearCombo A₁ A₂ 6) (linearCombo E₁ E₂ 6)) (rename2 σ (pair2 (linearCombo A₁ A₂ 6) (linearCombo E₁ E₂ 6))))
    (hσ : ∀ v : Fin 3,
      dist (σ • ((l • x'.up (j + 1) A₂ ⊞₂ y'.up (j + 1) E₂) ⊞₂ (l • x (linearCombo A₁ A₂ (sampleDegrees v)) ⊞₂ y (linearCombo E₁ E₂ (sampleDegrees v)))))
        ((l • x'.up (j + 1) A₂ ⊞₂ y'.up (j + 1) E₂) ⊞₂ (l • x (linearCombo A₁ A₂ (sampleDegrees v)) ⊞₂ y (linearCombo E₁ E₂ (sampleDegrees v)))) ≤ δ) :
    dist (σ • (q (linearCombo A₁ A₂ 6) ⊞₂ y₄ (linearCombo E₁ E₂ 6))) (q (linearCombo A₁ A₂ 6) ⊞₂ y₄ (linearCombo E₁ E₂ 6)) ≤
      3 * δ + 2 * √(20 * l * t * π) := by
  rw [← stabilizerProj_combined_cut hp hd hy hy' hr hA hE hi]
  exact (dist_smul_proj_le_of_same_fibers keep hPairDeterminedByRename _).trans (projected_cut_dist_le hp hd hy hy' ht hπ hA hE hi σ hσ)

end ProjectedCutComparison

open ProjectedCutComparison in
theorem control_fourth_term : ProjectedCutComparison := by
  intro p _ _ W _ j l θ R t d π x y q y₄ x' y' hp hd hy hy' hr ht hπ
  obtain ⟨E, hE, -⟩ := exists_nondegenerate_indep (ZMod (p ^ (j + 1)) × ZMod (p ^ (j + 1))) (⟨∅, fun _ _ _ => rfl⟩ : Loc fun _ : SampleDomain => ())
  set E₁ : SampleDomain → ZMod (p ^ (j + 1)) := fun ω => (E ω).1
  set E₂ : SampleDomain → ZMod (p ^ (j + 1)) := fun ω => (E ω).2
  replace hE : Uniform2 (pair2 E₁ E₂) := hE
  obtain ⟨A, hA, hi⟩ := exists_nondegenerate_indep (ZMod (p ^ (j + 1)) × ZMod (p ^ (j + 1))) hE.1
  set A₁ : SampleDomain → ZMod (p ^ (j + 1)) := fun ω => (A ω).1
  set A₂ : SampleDomain → ZMod (p ^ (j + 1)) := fun ω => (A ω).2
  replace hA : Uniform2 (pair2 A₁ A₂) := hA
  replace hi : Indep (pair2 A₁ A₂) (pair2 E₁ E₂) := hi
  have hx := hd.symmetric2.1
  have hx' := RowInterpolation.symmetric_up2 (Nat.le_succ j) hd.symmetric2.2.1
  have hq := hd.symmetric2.2.2
  have hAFirst := (nondegenerate_pair_iff.1 hA).2.1
  have hNondegE := (nondegenerate_pair_iff.1 hE).2.1
  have hNondegenerate9 : ∀ s, Uniform2 (linearCombo A₁ A₂ s) := fun s => (nondegenerate_pair_iff.1 (nondegenerate_line_point_pair hA s)).1
  have hNondegComboE : ∀ s, Uniform2 (linearCombo E₁ E₂ s) := fun s => (nondegenerate_pair_iff.1 (nondegenerate_line_point_pair hE s)).1
  have fL : ∀ s, determinedBy (linearCombo A₁ A₂ s) (pair2 A₁ A₂) := line_point_factors_through (fst_factors_through_pair _ _) (snd_factors_through_pair _ _)
  have fL' : ∀ s, determinedBy (linearCombo E₁ E₂ s) (pair2 E₁ E₂) := line_point_factors_through (fst_factors_through_pair _ _) (snd_factors_through_pair _ _)
  have hNondegPair : ∀ s, Uniform2 (pair2 (linearCombo A₁ A₂ s) (linearCombo E₁ E₂ s)) := fun s => nondegenerate_pair_linear_forms (hNondegenerate9 s) (hNondegComboE s) (hi.mono (fL s) (fL' s))
  have hNondegComboPair : ∀ s, Uniform2 (pair2 (linearCombo E₁ E₂ s) (linearCombo A₁ A₂ s)) := fun s =>
    nondegenerate_pair_linear_forms (hNondegComboE s) (hNondegenerate9 s) (hi.symm.mono (fL' s) (fL s))
  have hNondegDecomp : Uniform2 (pair2 (reduce2 p j ∘ A₂) (reduce2 p j ∘ E₂)) := RowInterpolation.nondegenerate_pair_reduce (Nat.le_succ j) (Nat.le_succ j)
    (nondegenerate_pair_linear_forms hAFirst hNondegE (hi.mono (snd_factors_through_pair _ _) (snd_factors_through_pair _ _)))
  have u₂' : Uniform2 (pair2 (reduce2 p j ∘ E₂) (reduce2 p j ∘ A₂)) := RowInterpolation.nondegenerate_pair_reduce (Nat.le_succ j) (Nat.le_succ j)
    (nondegenerate_pair_linear_forms hNondegE hAFirst (hi.symm.mono (snd_factors_through_pair _ _) (snd_factors_through_pair _ _)))
  have hUpAE : ∀ z : LevelFunction W j, z.up (j + 1) (fun ω => A₂ ω + E₂ ω) = z fun ω => (reduce2 p j ∘ A₂) ω + (reduce2 p j ∘ E₂) ω :=
    fun z => congrArg z (RowInterpolation.reduce_comp_add (Nat.le_succ j) _ _)
  have hUpEA : ∀ z : LevelFunction W j, z.up (j + 1) (fun ω => E₂ ω + A₂ ω) = z fun ω => (reduce2 p j ∘ E₂) ω + (reduce2 p j ∘ A₂) ω :=
    fun z => congrArg z (RowInterpolation.reduce_comp_add (Nat.le_succ j) _ _)
  refine ⟨fun h₁ h₂ => ?_, fun h₁ h₂ => ?_⟩
  ·
    obtain ⟨σ, σ₁, σ₂, hRename⟩ := exists_rename_add_independent_pair hA hi (fst_factors_through_pair E₁ E₂) (snd_factors_through_pair E₁ E₂)
    have hRenameComboA : ∀ s, rename2 σ (linearCombo A₁ A₂ s) = fun ω => linearCombo A₁ A₂ s ω + linearCombo E₁ E₂ s ω := fun s => by
      rw [rename_line_point, σ₁, σ₂, line_point_add]
    have hRenameComboE : ∀ s, rename2 σ (linearCombo E₁ E₂ s) = linearCombo E₁ E₂ s := fun s => rename_eq_of_factors_through hRename (fL' s)
    have hRenameE : rename2 σ E₂ = E₂ := rename_eq_of_factors_through hRename (snd_factors_through_pair _ _)
    have part : rename2 σ (pair2 (linearCombo A₁ A₂ 6) (linearCombo E₁ E₂ 6)) =
        pair2 (fun ω => linearCombo A₁ A₂ 6 ω + linearCombo E₁ E₂ 6 ω) (linearCombo E₁ E₂ 6) := by
      funext ω
      exact Prod.ext (congrFun (hRenameComboA 6) ω) (congrFun (hRenameComboE 6) ω)
    have keep : determinedBy (rename2 σ (pair2 (linearCombo A₁ A₂ 6) (linearCombo E₁ E₂ 6))) (pair2 (linearCombo A₁ A₂ 6) (linearCombo E₁ E₂ 6)) := by
      rw [part]
      intro ω ω' e
      simp only [pair2, Prod.mk.injEq] at e ⊢
      exact ⟨by rw [e.1, e.2], e.2⟩
    have hPairDeterminedByRename : determinedBy (pair2 (linearCombo A₁ A₂ 6) (linearCombo E₁ E₂ 6)) (rename2 σ (pair2 (linearCombo A₁ A₂ 6) (linearCombo E₁ E₂ 6))) := by
      rw [part]
      intro ω ω' e
      simp only [pair2, Prod.mk.injEq] at e ⊢
      exact ⟨add_right_cancel (e.1.trans (by rw [e.2])), e.2⟩
    have hσ : ∀ v : Fin 3,
        dist (σ • ((l • x'.up (j + 1) A₂ ⊞₂ y'.up (j + 1) E₂) ⊞₂ (l • x (linearCombo A₁ A₂ (sampleDegrees v)) ⊞₂ y (linearCombo E₁ E₂ (sampleDegrees v)))))
          ((l • x'.up (j + 1) A₂ ⊞₂ y'.up (j + 1) E₂) ⊞₂ (l • x (linearCombo A₁ A₂ (sampleDegrees v)) ⊞₂ y (linearCombo E₁ E₂ (sampleDegrees v)))) ≤ 2 * d := by
      intro v
      rw [smul_box2, smul_box2, smul_box2, smul_comm σ l, smul_comm σ l, (eqv_up_succ hd.symmetric2.2.1.eqv) σ _ hAFirst, hx.eqv σ _ (hNondegenerate9 _),
        hRenameComboA, σ₂, (eqv_up_succ hy').perm_apply_eq_of_fixes_torsion hNondegE σ hRenameE, hy.perm_apply_eq_of_fixes_torsion (hNondegComboE _) σ (hRenameComboE _), hUpAE]
      exact (dist_box_eq_of_compatible _ _ _ _).trans ((add_le_add (h₂ _ _ hNondegDecomp) (h₁ _ _ (hNondegPair _))).trans_eq (by ring))
    have main := projected_cut_approx_rename hp hd hy hy' hr ht hπ hA hE hi σ keep hPairDeterminedByRename hσ
    rw [smul_box2, hq.eqv σ _ (hNondegenerate9 6), hRenameComboA, hr.1.perm_apply_eq_of_fixes_torsion (hNondegComboE 6) σ (hRenameComboE 6)] at main
    exact approx_le_of_one_uniform_pair hq.eqv hr.1 (hNondegPair 6) (main.trans_eq (by ring))
  ·
    obtain ⟨σ, σ₁, σ₂, σA⟩ := exists_rename_add_independent_pair hE hi.symm (fst_factors_through_pair A₁ A₂) (snd_factors_through_pair A₁ A₂)
    have hRenameComboE : ∀ s, rename2 σ (linearCombo E₁ E₂ s) = fun ω => linearCombo E₁ E₂ s ω + linearCombo A₁ A₂ s ω := fun s => by
      rw [rename_line_point, σ₁, σ₂, line_point_add]
    have hRenameComboA : ∀ s, rename2 σ (linearCombo A₁ A₂ s) = linearCombo A₁ A₂ s := fun s => rename_eq_of_factors_through σA (fL s)
    have hRenameA : rename2 σ A₂ = A₂ := rename_eq_of_factors_through σA (snd_factors_through_pair _ _)
    have part : rename2 σ (pair2 (linearCombo A₁ A₂ 6) (linearCombo E₁ E₂ 6)) =
        pair2 (linearCombo A₁ A₂ 6) (fun ω => linearCombo E₁ E₂ 6 ω + linearCombo A₁ A₂ 6 ω) := by
      funext ω
      exact Prod.ext (congrFun (hRenameComboA 6) ω) (congrFun (hRenameComboE 6) ω)
    have keep : determinedBy (rename2 σ (pair2 (linearCombo A₁ A₂ 6) (linearCombo E₁ E₂ 6))) (pair2 (linearCombo A₁ A₂ 6) (linearCombo E₁ E₂ 6)) := by
      rw [part]
      intro ω ω' e
      simp only [pair2, Prod.mk.injEq] at e ⊢
      exact ⟨e.1, by rw [e.1, e.2]⟩
    have hPairDeterminedByRename : determinedBy (pair2 (linearCombo A₁ A₂ 6) (linearCombo E₁ E₂ 6)) (rename2 σ (pair2 (linearCombo A₁ A₂ 6) (linearCombo E₁ E₂ 6))) := by
      rw [part]
      intro ω ω' e
      simp only [pair2, Prod.mk.injEq] at e ⊢
      exact ⟨e.1, add_right_cancel (e.2.trans (by rw [e.1]))⟩
    have hσ : ∀ v : Fin 3,
        dist (σ • ((l • x'.up (j + 1) A₂ ⊞₂ y'.up (j + 1) E₂) ⊞₂ (l • x (linearCombo A₁ A₂ (sampleDegrees v)) ⊞₂ y (linearCombo E₁ E₂ (sampleDegrees v)))))
          ((l • x'.up (j + 1) A₂ ⊞₂ y'.up (j + 1) E₂) ⊞₂ (l • x (linearCombo A₁ A₂ (sampleDegrees v)) ⊞₂ y (linearCombo E₁ E₂ (sampleDegrees v)))) ≤ 2 * d := by
      intro v
      rw [smul_box2, smul_box2, smul_box2, smul_comm σ l, smul_comm σ l, (eqv_up_succ hd.symmetric2.2.1.eqv).perm_apply_eq_of_fixes_torsion hAFirst σ hRenameA,
        hx.eqv.perm_apply_eq_of_fixes_torsion (hNondegenerate9 _) σ (hRenameComboA _), (eqv_up_succ hy') σ _ hNondegE, hy σ _ (hNondegComboE _), σ₂, hRenameComboE, hUpEA]
      refine (dist_box_eq_of_compatible _ _ _ _).trans ((add_le_add ?_ ?_).trans_eq (two_mul d).symm)
      · rw [box_comm (l • _), box_comm (l • _)]
        exact h₂ _ _ u₂'
      · rw [box_comm (l • _), box_comm (l • _)]
        exact h₁ _ _ (hNondegComboPair _)
    have main := projected_cut_approx_rename hp hd hy hy' hr ht hπ hA hE hi σ keep hPairDeterminedByRename hσ
    rw [smul_box2, hq.eqv.perm_apply_eq_of_fixes_torsion (hNondegenerate9 6) σ (hRenameComboA 6), hr.1 σ _ (hNondegComboE 6), hRenameComboE, box_comm (q _), box_comm (q _)] at main
    exact approx_le_of_one_uniform_pair hr.1 hq.eqv (hNondegComboPair 6) (main.trans_eq (by ring))


end ArithmeticCore.E.PreliminaryApproximation
