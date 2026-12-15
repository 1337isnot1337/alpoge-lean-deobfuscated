/- Reading edition
Establishes projected cut comparisons in both directions, bounds squared distances between
levels, and derives order bounds for the pre transform from digit decompositions.
-/

import P.Arithmetic.P.PreliminaryShiftAndLevelProperties
import P.PrimeCoordinates.P.PrimePowerReductionAndLevelLifts

section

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

theorem eqv_up_succ {z : LevelFunction W j} (hz : Eqv z) : Eqv (z.up (j + 1)) :=
  hz.comp (balanced_reduce (Nat.le_succ j))

theorem line_box_fixedByStabilizer (hy : Eqv y) (hy' : Eqv y') {E₁ E₂ : SampleDomain → ZMod (p ^ (j + 1))}
    (hE : Uniform2 (pair2 E₁ E₂)) (v : ℤ) :
    Invariant2 (pair2 E₁ E₂) (y (linearCombo E₁ E₂ v) ⊞₂ y'.up (j + 1) E₂) :=
  fixed_box ((hy.perm_apply_eq_of_fixes_torsion (nondegenerate_pair_iff.1 (nondegenerate_line_point_pair hE v)).1).mono
      (line_point_factors_through (fst_factors_through_pair _ _) (snd_factors_through_pair _ _) v))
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

theorem projected_cut_dist_le (hp : 7 ≤ p) (hd : ThreePointSplit l θ R t x x' q) (hy : Eqv y) (hy' : Eqv y')
    (ht : 0 ≤ t)
    (hπ : ∀ E E₂, Uniform2 (pair2 E E₂) → norm2 (fixedProj (shiftedThreePointCut θ y y' E E₂)) ≤ π)
    {A₁ A₂ E₁ E₂ : SampleDomain → ZMod (p ^ (j + 1))} (hA : Uniform2 (pair2 A₁ A₂)) (hE : Uniform2 (pair2 E₁ E₂))
    (hi : Indep (pair2 A₁ A₂) (pair2 E₁ E₂)) (σ : RenamingGroup) {δ : ℝ}
    (hσ : ∀ v : Fin 3,
      dist (σ • ((l • x'.up (j + 1) A₂ ⊞₂ y'.up (j + 1) E₂) ⊞₂
          (l • x (linearCombo A₁ A₂ (sampleDegrees v)) ⊞₂ y (linearCombo E₁ E₂ (sampleDegrees v)))))
        ((l • x'.up (j + 1) A₂ ⊞₂ y'.up (j + 1) E₂) ⊞₂
            (l • x (linearCombo A₁ A₂ (sampleDegrees v)) ⊞₂ y (linearCombo E₁ E₂ (sampleDegrees v)))) ≤ δ) :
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
  set w := cutThreePointAtSix θ fun v => (l • x (linearCombo A₁ A₂ (sampleDegrees v)) ⊞₂ l • x'.up (j + 1) A₂) ⊞₂
      (y (linearCombo E₁ E₂ (sampleDegrees v)) ⊞₂ y'.up (j + 1) E₂)
  have hDistLe : dist w u ≤ √(20 * l * t * π) := by
    refine Real.le_sqrt_of_sq_le (split.trans ?_)
    have : (0 : ℝ) ≤ 20 * l * t := by positivity
    exact mul_le_mul_of_nonneg_left hπ' this
  have hLocPair : Loc (pair2 (pair2 A₁ A₂) (pair2 E₁ E₂)) := hA.1.pair2 hE.1
  have fl : ∀ v : Fin 3, Invariant2 (pair2 (pair2 A₁ A₂) (pair2 E₁ E₂))
      ((l • x (linearCombo A₁ A₂ (sampleDegrees v)) ⊞₂ l • x'.up (j + 1) A₂) ⊞₂
          (y (linearCombo E₁ E₂ (sampleDegrees v)) ⊞₂ y'.up (j + 1) E₂)) := fun v => by
    obtain ⟨hNondegenerate9, hAFirst, -⟩ := nondegenerate_pair_iff.1 (nondegenerate_line_point_pair hA (sampleDegrees v))
    refine fixed_box (fixed_box ?_ ?_) ((line_box_fixedByStabilizer hy hy' hE _).mono (snd_factors_through_pair _ _))
    · exact ((fixed_smul (hd.symmetric2.1.eqv.perm_apply_eq_of_fixes_torsion hNondegenerate9) _).mono
          (line_point_factors_through (fst_factors_through_pair _ _) (snd_factors_through_pair _ _) _)).mono
        (fst_factors_through_pair _ _)
    · exact ((fixed_smul (hx'.eqv.perm_apply_eq_of_fixes_torsion hAFirst) _).mono (snd_factors_through_pair _ _)).mono (fst_factors_through_pair _ _)
  have move : dist (σ • w) w ≤ 3 * δ := by
    refine (dist_smul_cut_three_point_le_sum hp hLocPair fl θ σ).trans
        ((Finset.sum_le_card_nsmul _ _ δ fun v _ => ?_).trans_eq (by simp))
    rw [independent_line_boxes_regroup hd hy hy' hA hE hi]
    exact hσ v
  have hTri := dist_triangle4 (σ • u) (σ • w) w u
  rw [_root_.dist_smul, dist_comm u w] at hTri
  linarith

theorem stabilizerProj_combined_cut (hp : 7 ≤ p) (hd : ThreePointSplit l θ R t x x' q) (hy : Eqv y) (hy' : Eqv y')
    (hr : isProjectedCut θ y y' y₄)
    {A₁ A₂ E₁ E₂ : SampleDomain → ZMod (p ^ (j + 1))} (hA : Uniform2 (pair2 A₁ A₂)) (hE : Uniform2 (pair2 E₁ E₂))
    (hi : Indep (pair2 A₁ A₂) (pair2 E₁ E₂)) :
    stabilizerProj (pair2 (linearCombo A₁ A₂ 6) (linearCombo E₁ E₂ 6))
            ((q (linearCombo A₁ A₂ 6) ⊞₂ R • x'.up (j + 1) A₂) ⊞₂ shiftedThreePointCut θ y y' (linearCombo E₁ E₂ 6) E₂) =
      q (linearCombo A₁ A₂ 6) ⊞₂ y₄ (linearCombo E₁ E₂ 6) := by
  obtain ⟨hNondegenerate9, hAFirst, iL⟩ := nondegenerate_pair_iff.1 (nondegenerate_line_point_pair hA 6)
  have hx' := RowInterpolation.symmetric_up2 (Nat.le_succ j) hd.symmetric2.2.1
  rw [hr.2 _ _ (nondegenerate_line_point_pair hE 6)]
  refine proj_pair_box_of_indep iL (indep_line_point_pair hi 6) (line_point_factors_through (fst_factors_through_pair _ _) (snd_factors_through_pair _ _) 6)
      (hd.symmetric2.2.2.outputNode _ hNondegenerate9)
    (hd.symmetric2.2.2.eqv.perm_apply_eq_of_fixes_torsion hNondegenerate9) ((hx'.outputNode _ hAFirst).smul _) (fixed_smul (hx'.eqv.perm_apply_eq_of_fixes_torsion hAFirst) _) ?_
  rw [threePointCut_linePoint_six]
  exact fixed_cut_three_point hp hE.1 (fun v => line_box_fixedByStabilizer hy hy' hE _) θ

theorem projected_cut_approx_rename (hp : 7 ≤ p) (hd : ThreePointSplit l θ R t x x' q) (hy : Eqv y) (hy' : Eqv y')
    (hr : isProjectedCut θ y y' y₄) (ht : 0 ≤ t)
    (hπ : ∀ E E₂, Uniform2 (pair2 E E₂) → norm2 (fixedProj (shiftedThreePointCut θ y y' E E₂)) ≤ π)
    {A₁ A₂ E₁ E₂ : SampleDomain → ZMod (p ^ (j + 1))} (hA : Uniform2 (pair2 A₁ A₂)) (hE : Uniform2 (pair2 E₁ E₂))
    (hi : Indep (pair2 A₁ A₂) (pair2 E₁ E₂)) (σ : RenamingGroup) {δ : ℝ}
    (keep : determinedBy (rename2 σ (pair2 (linearCombo A₁ A₂ 6) (linearCombo E₁ E₂ 6))) (pair2 (linearCombo A₁ A₂ 6) (linearCombo E₁ E₂ 6)))
    (hPairDeterminedByRename : determinedBy (pair2 (linearCombo A₁ A₂ 6) (linearCombo E₁ E₂ 6)) (rename2 σ (pair2 (linearCombo A₁ A₂ 6) (linearCombo E₁ E₂ 6))))
    (hσ : ∀ v : Fin 3,
      dist (σ • ((l • x'.up (j + 1) A₂ ⊞₂ y'.up (j + 1) E₂) ⊞₂
          (l • x (linearCombo A₁ A₂ (sampleDegrees v)) ⊞₂ y (linearCombo E₁ E₂ (sampleDegrees v)))))
        ((l • x'.up (j + 1) A₂ ⊞₂ y'.up (j + 1) E₂) ⊞₂
            (l • x (linearCombo A₁ A₂ (sampleDegrees v)) ⊞₂ y (linearCombo E₁ E₂ (sampleDegrees v)))) ≤ δ) :
    dist (σ • (q (linearCombo A₁ A₂ 6) ⊞₂ y₄ (linearCombo E₁ E₂ 6))) (q (linearCombo A₁ A₂ 6) ⊞₂ y₄ (linearCombo E₁ E₂ 6)) ≤
      3 * δ + 2 * √(20 * l * t * π) := by
  rw [← stabilizerProj_combined_cut hp hd hy hy' hr hA hE hi]
  exact (dist_smul_proj_le_of_same_fibers keep hPairDeterminedByRename _).trans (projected_cut_dist_le hp hd hy hy' ht hπ hA hE hi σ hσ)

end ProjectedCutComparison

open ProjectedCutComparison in
theorem control_fourth_term : ProjectedCutComparison := by
  intro p _ _ W _ j l θ R t d π x y q y₄ x' y' hp hd hy hy' hr ht hπ
  obtain ⟨E, hE, -⟩ := exists_nondegenerate_indep (ZMod (p ^ (j + 1)) × ZMod (p ^ (j + 1)))
      (⟨∅, fun _ _ _ => rfl⟩ : Loc fun _ : SampleDomain => ())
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
  have hLinePairNondeg : ∀ s, Uniform2 (pair2 (linearCombo A₁ A₂ s) (linearCombo E₁ E₂ s)) :=
      fun s => nondegenerate_pair_linear_forms (hNondegenerate9 s) (hNondegComboE s) (hi.mono (fL s) (fL' s))
  have hNondegComboPair : ∀ s, Uniform2 (pair2 (linearCombo E₁ E₂ s) (linearCombo A₁ A₂ s)) := fun s =>
    nondegenerate_pair_linear_forms (hNondegComboE s) (hNondegenerate9 s) (hi.symm.mono (fL' s) (fL s))
  have secondVolume : Uniform2 (pair2 (reduce2 p j ∘ A₂) (reduce2 p j ∘ E₂)) :=
      RowInterpolation.nondegenerate_pair_reduce (Nat.le_succ j) (Nat.le_succ j)
    (nondegenerate_pair_linear_forms hAFirst hNondegE (hi.mono (snd_factors_through_pair _ _) (snd_factors_through_pair _ _)))
  have u₂' : Uniform2 (pair2 (reduce2 p j ∘ E₂) (reduce2 p j ∘ A₂)) :=
      RowInterpolation.nondegenerate_pair_reduce (Nat.le_succ j) (Nat.le_succ j)
    (nondegenerate_pair_linear_forms hNondegE hAFirst (hi.symm.mono (snd_factors_through_pair _ _) (snd_factors_through_pair _ _)))
  have hUpAE : ∀ z : LevelFunction W j, z.up (j + 1) (fun ω => A₂ ω + E₂ ω) = z fun ω =>
      (reduce2 p j ∘ A₂) ω + (reduce2 p j ∘ E₂) ω :=
    fun z => congrArg z (RowInterpolation.reduce_comp_add (Nat.le_succ j) _ _)
  have hUpEA : ∀ z : LevelFunction W j, z.up (j + 1) (fun ω => E₂ ω + A₂ ω) = z fun ω =>
      (reduce2 p j ∘ E₂) ω + (reduce2 p j ∘ A₂) ω :=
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
    have keep : determinedBy (rename2 σ (pair2 (linearCombo A₁ A₂ 6) (linearCombo E₁ E₂ 6)))
        (pair2 (linearCombo A₁ A₂ 6) (linearCombo E₁ E₂ 6)) := by
      rw [part]
      intro ω ω' e
      simp only [pair2, Prod.mk.injEq] at e ⊢
      exact ⟨by rw [e.1, e.2], e.2⟩
    have hPairDeterminedByRename : determinedBy (pair2 (linearCombo A₁ A₂ 6) (linearCombo E₁ E₂ 6))
        (rename2 σ (pair2 (linearCombo A₁ A₂ 6) (linearCombo E₁ E₂ 6))) := by
      rw [part]
      intro ω ω' e
      simp only [pair2, Prod.mk.injEq] at e ⊢
      exact ⟨add_right_cancel (e.1.trans (by rw [e.2])), e.2⟩
    have hσ : ∀ v : Fin 3,
        dist (σ • ((l • x'.up (j + 1) A₂ ⊞₂ y'.up (j + 1) E₂) ⊞₂
            (l • x (linearCombo A₁ A₂ (sampleDegrees v)) ⊞₂ y (linearCombo E₁ E₂ (sampleDegrees v)))))
          ((l • x'.up (j + 1) A₂ ⊞₂ y'.up (j + 1) E₂) ⊞₂
              (l • x (linearCombo A₁ A₂ (sampleDegrees v)) ⊞₂ y (linearCombo E₁ E₂ (sampleDegrees v)))) ≤ 2 * d := by
      intro v
      rw [smul_box2, smul_box2, smul_box2, smul_comm σ l, smul_comm σ l, (eqv_up_succ hd.symmetric2.2.1.eqv) σ _ hAFirst,
          hx.eqv σ _ (hNondegenerate9 _),
        hRenameComboA, σ₂, (eqv_up_succ hy').perm_apply_eq_of_fixes_torsion hNondegE σ hRenameE, hy.perm_apply_eq_of_fixes_torsion (hNondegComboE _) σ (hRenameComboE _), hUpAE]
      exact (dist_box_eq_of_compatible _ _ _ _).trans ((add_le_add (h₂ _ _ secondVolume) (h₁ _ _ (hLinePairNondeg _))).trans_eq (by ring))
    have main := projected_cut_approx_rename hp hd hy hy' hr ht hπ hA hE hi σ keep hPairDeterminedByRename hσ
    rw [smul_box2, hq.eqv σ _ (hNondegenerate9 6), hRenameComboA, hr.1.perm_apply_eq_of_fixes_torsion (hNondegComboE 6) σ (hRenameComboE 6)] at main
    exact approx_le_of_one_uniform_pair hq.eqv hr.1 (hLinePairNondeg 6) (main.trans_eq (by ring))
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
    have keep : determinedBy (rename2 σ (pair2 (linearCombo A₁ A₂ 6) (linearCombo E₁ E₂ 6)))
        (pair2 (linearCombo A₁ A₂ 6) (linearCombo E₁ E₂ 6)) := by
      rw [part]
      intro ω ω' e
      simp only [pair2, Prod.mk.injEq] at e ⊢
      exact ⟨e.1, by rw [e.1, e.2]⟩
    have hPairDeterminedByRename : determinedBy (pair2 (linearCombo A₁ A₂ 6) (linearCombo E₁ E₂ 6))
        (rename2 σ (pair2 (linearCombo A₁ A₂ 6) (linearCombo E₁ E₂ 6))) := by
      rw [part]
      intro ω ω' e
      simp only [pair2, Prod.mk.injEq] at e ⊢
      exact ⟨e.1, add_right_cancel (e.2.trans (by rw [e.1]))⟩
    have hσ : ∀ v : Fin 3,
        dist (σ • ((l • x'.up (j + 1) A₂ ⊞₂ y'.up (j + 1) E₂) ⊞₂
            (l • x (linearCombo A₁ A₂ (sampleDegrees v)) ⊞₂ y (linearCombo E₁ E₂ (sampleDegrees v)))))
          ((l • x'.up (j + 1) A₂ ⊞₂ y'.up (j + 1) E₂) ⊞₂
              (l • x (linearCombo A₁ A₂ (sampleDegrees v)) ⊞₂ y (linearCombo E₁ E₂ (sampleDegrees v)))) ≤ 2 * d := by
      intro v
      rw [smul_box2, smul_box2, smul_box2, smul_comm σ l, smul_comm σ l, (eqv_up_succ hd.symmetric2.2.1.eqv).perm_apply_eq_of_fixes_torsion hAFirst σ hRenameA,
        hx.eqv.perm_apply_eq_of_fixes_torsion (hNondegenerate9 _) σ (hRenameComboA _), (eqv_up_succ hy') σ _ hNondegE, hy σ _ (hNondegComboE _), σ₂, hRenameComboE, hUpEA]
      refine (dist_box_eq_of_compatible _ _ _ _).trans ((add_le_add ?_ ?_).trans_eq (two_mul d).symm)
      · rw [box_comm (l • _), box_comm (l • _)]
        exact h₂ _ _ u₂'
      · rw [box_comm (l • _), box_comm (l • _)]
        exact h₁ _ _ (hNondegComboPair _)
    have main := projected_cut_approx_rename hp hd hy hy' hr ht hπ hA hE hi σ keep hPairDeterminedByRename hσ
    rw [smul_box2, hq.eqv.perm_apply_eq_of_fixes_torsion (hNondegenerate9 6) σ (hRenameComboA 6), hr.1 σ _ (hNondegComboE 6), hRenameComboE, box_comm (q _),
        box_comm (q _)] at main
    exact approx_le_of_one_uniform_pair hr.1 hq.eqv (hNondegComboPair 6) (main.trans_eq (by ring))

end ArithmeticCore.E.PreliminaryApproximation

end

end

section

open scoped NNReal
noncomputable section
namespace ArithmeticCore.E.PreliminaryApproximation
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.PrimeCoordinates.EquivariantPartitions MetricCone

namespace VarianceDistanceBound

theorem reduction_dist_sq_le_step_error_sum {K : Type} [Field K] {W : EquivariantModel K} {u v : W.M.F} {d : ℝ}
    (h : norm2 v ^ 2 - d * norm2 v ≤ pairing2 v u) : dist u v ^ 2 ≤
        norm2 u ^ 2 - norm2 v ^ 2 + 2 * d * norm2 v := by
  rw [pairing2, dist_comm] at h
  linarith

end VarianceDistanceBound

open VarianceDistanceBound in
theorem compare_scales : VarianceDistanceBound := by
  intro p _ _ W _ j l d η η' ν D L L' y h h' hw hw' hy hlo hUpper hν E hE
  set a := norm2 (L.G j E)
  set b := norm2 (L'.G j E)
  have ha : a ^ 2 = j * dyadicScale η := (L.good j).norm_sq_eq_weighted_step_sum h hE
  have hb : b ^ 2 = j * dyadicScale η' := (L'.good j).norm_sq_eq_weighted_step_sum h' hE
  have ha0 : 0 ≤ a := dist_nonneg
  have hBNonneg : 0 ≤ b := dist_nonneg
  have hALeOne : a ≤ 1 := by nlinarith
  have hb1 : b ≤ 1 := by nlinarith
  have hl : (0 : ℝ) ≤ l := l.2
  have hn := norm_le_of_approx_le hy (DigitPartitions.symmetric_smul (L.good j).symmetric2 l) hUpper hE
  rw [normOf_smul] at hn
  have hp0 : norm2 (fixedProj (y E)) ≤ ν := hν E hE
  have hNormYNonneg : 0 ≤ norm2 (y E) := dist_nonneg
  have hp1 : 0 ≤ norm2 (fixedProj (y E)) := dist_nonneg
  have hip := gram_lower_of_approx_shift (DigitPartitions.symmetric_smul (L'.good j).symmetric2 l)
      (((L'.good j).le_partition h').smul l) hE.1
    (f := id) hE (hy.perm_apply_eq_of_fixes_torsion hE) (approx_le_iff_shift_invariant.1 hlo E hE)
  have hd : dist (y E) (l • L'.G j E) ^ 2 ≤ norm2 (y E) ^ 2 - (l * b) ^ 2 + 2 * d * (l * b) := by
    simpa only [Function.id_comp, normOf_smul] using reduction_dist_sq_le_step_error_sum hip
  obtain ⟨E', hOtherNondeg, ind⟩ := exists_nondegenerate_indep (ZMod (p ^ j)) hE.1
  have hDNonneg : 0 ≤ d := dist_nonneg.trans (hlo E' E (nondegenerate_pair_iff.2 ⟨hOtherNondeg, hE, ind⟩))
  have hsq : norm2 (y E) ^ 2 ≤ (l * a + ν + d) ^ 2 := pow_le_pow_left₀ hNormYNonneg (by linarith) 2
  have hScaledGapANonneg : 0 ≤ l * (d + ν) * (1 - a) := mul_nonneg (mul_nonneg hl (by linarith)) (by linarith)
  have hScaledGapBNonneg : 0 ≤ l * d * (1 - b) := mul_nonneg (mul_nonneg hl hDNonneg) (by linarith)
  have hLNuNonneg : 0 ≤ l * ν := mul_nonneg hl (by linarith)
  rw [mul_sub, ← ha, ← hb]
  nlinarith

end ArithmeticCore.E.PreliminaryApproximation

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.E.PreliminaryApproximation
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.PrimeCoordinates.EquivariantPartitions AuxiliaryTheory.PrimeCoordinates.DigitPartitionGeometry MetricCone

variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} {j : ℕ}

private theorem first_digit_pair_tail_independent {L L' : SampleDomain → ZMod (p ^ (j + 1))} (hL : Uniform2 (pair2 L L')) :
    Uniform2 (pair2 (slotCompression p 0 ∘ L) (slotCompression p 0 ∘ L')) ∧ Uniform2 (pair2 (down3 p j ∘ L) (down3 p j ∘ L')) ∧
      Indep (pair2 (slotCompression p 0 ∘ L) (slotCompression p 0 ∘ L')) (pair2 (down3 p j ∘ L) (down3 p j ∘ L')) :=
  nondegenerate_pair_iff.1 ((nondegenerate_comp_bijective hL ((digit_zero_down_bijective j).prodMap (digit_zero_down_bijective j))).comp
    (uniform_fibers_equiv (Equiv.prodProdProdComm _ _ _ _)))

private theorem first_digit_boxes_regroup [W.IsDense] (c : ℝ≥0) {L L' : SampleDomain → ZMod (p ^ (j + 1))}
    (hL : Uniform2 (pair2 L L'))
    {x y : W.M.F} (hx : Invariant2 (down3 p j ∘ L) x) (hy : Invariant2 (down3 p j ∘ L') y) :
    (c • partitionValue W (slotCompression p 0 ∘ L) ⊞₂ x) ⊞₂ (c • partitionValue W (slotCompression p 0 ∘ L') ⊞₂ y) =
      c • partitionValue W (pair2 (slotCompression p 0 ∘ L) (slotCompression p 0 ∘ L')) ⊞₂ (x ⊞₂ y) ∧
    c • partitionValue W (pair2 (slotCompression p 0 ∘ L) (slotCompression p 0 ∘ L')) ⊞₂ (x ⊞₂ y) =
      (c • partitionValue W (pair2 (slotCompression p 0 ∘ L) (slotCompression p 0 ∘ L')) ⊞₂ x) ⊞₂ y := by
  obtain ⟨low, -, ind⟩ := first_digit_pair_tail_independent hL
  obtain ⟨e, e', hIndep⟩ := nondegenerate_pair_iff.1 low
  have hx := hx.mono (fst_factors_through_pair _ (down3 p j ∘ L'))
  have hy := hy.mono (snd_factors_through_pair (down3 p j ∘ L) _)
  have hSmulEq : c • partitionValue W (pair2 (slotCompression p 0 ∘ L) (slotCompression p 0 ∘ L')) =
      c • partitionValue W (slotCompression p 0 ∘ L) ⊞₂ c • partitionValue W (slotCompression p 0 ∘ L') := by
    rw [(partitionElement_pair_of_indep hIndep).1, smul_box]
  refine ⟨?_, (dist_box_and_assoc_of_indep ind ((polar_partitionElement low.1).smul c) (fixed_smul (partitionElement_fixedByStabilizer low.1) c) hx hy).2⟩
  rw [hSmulEq]
  exact (indep_product_formulas ind ((polar_partitionElement e.1).smul c) ((polar_partitionElement e'.1).smul c) (hSmulEq ▸ (polar_partitionElement low.1).smul c)
    (fixed_smul ((partitionElement_fixedByStabilizer e.1).mono (fst_factors_through_pair _ _)) c)
        (fixed_smul ((partitionElement_fixedByStabilizer e'.1).mono (snd_factors_through_pair _ _)) c) hx hy).2.2

private theorem exists_line_tail_carry (s : ℤ) : ∃ κ : ZMod p × ZMod p → ZMod (p ^ j), ∀ x y : ZMod (p ^ (j + 1)),
    down3 p j (x + (s : ZMod (p ^ (j + 1))) * y) =
            down3 p j x + (s : ZMod (p ^ j)) * down3 p j y + κ (slotCompression p 0 x, slotCompression p 0 y) := by
  obtain ⟨κ₁, h₁⟩ := exists_down_add_carry (p := p) j
  obtain ⟨κ₂, h₂⟩ := exists_down_mul_carry (p := p) j (s : ZMod (p ^ (j + 1)))
  refine ⟨fun a => κ₁ a.1 (slotCompression p 0 (s : ZMod (p ^ (j + 1))) * a.2) + κ₂ a.2, fun x y => ?_⟩
  rw [h₁, h₂, digit_zero_mul, reduce_eq_castHom (Nat.le_succ j), map_intCast]
  ring

private theorem first_digit_partition_line_invariant (A₁ A₂ : SampleDomain → ZMod (p ^ (j + 1))) (s : ℤ) :
    partitionValue W (pair2 (slotCompression p 0 ∘ linearCombo A₁ A₂ s) (slotCompression p 0 ∘ A₂)) =
        partitionValue W (pair2 (slotCompression p 0 ∘ A₁) (slotCompression p 0 ∘ A₂)) := by
  refine partitionElement_eq_of_refines (fun _ _ e => ?_) fun _ _ e => ?_ <;>
    simp only [pair2, linearCombo, Prod.mk.injEq, Function.comp, digit_zero_add, digit_zero_mul] at e ⊢
  · exact ⟨by rw [e.1, e.2], e.2⟩
  · exact ⟨by simpa [e.2] using e.1, e.2⟩

theorem pre_addition : PreLineDecomposition := by
  intro p _ _ W _ j c x x' hx hxF hx' A₁ A₂ hA s
  have hL := nondegenerate_line_point_pair hA s
  obtain ⟨-, hHighNondeg, -⟩ := first_digit_pair_tail_independent hL
  obtain ⟨hNondegenerate9, secondVolume, -⟩ := nondegenerate_pair_iff.1 hHighNondeg
  obtain ⟨low, high, ind⟩ := first_digit_pair_tail_independent hA
  obtain ⟨-, hAFirst, -⟩ := nondegenerate_pair_iff.1 high
  obtain ⟨s₁, s₂⟩ := first_digit_boxes_regroup c hL (hx.eqv.perm_apply_eq_of_fixes_torsion hNondegenerate9) (hx'.eqv.perm_apply_eq_of_fixes_torsion secondVolume)
  obtain ⟨κ, hκ⟩ := exists_line_tail_carry (p := p) (j := j) s
  set basePair := pair2 (slotCompression p 0 ∘ A₁) (slotCompression p 0 ∘ A₂)
  set H := linearCombo (down3 p j ∘ A₁) (down3 p j ∘ A₂) s
  have uH : Uniform2 H := (nondegenerate_pair_iff.1 (nondegenerate_line_point_pair high s)).1
  have hHDetermined : determinedBy H (pair2 (down3 p j ∘ A₁) (down3 p j ∘ A₂)) :=
      line_point_factors_through (fst_factors_through_pair _ _) (snd_factors_through_pair _ _) s
  have hDownEq : down3 p j ∘ linearCombo A₁ A₂ s = fun ω => H ω + κ (basePair ω) := funext fun ω => hκ (A₁ ω) (A₂ ω)
  have carry : c • partitionValue W basePair ⊞₂ x (fun ω => H ω + κ (basePair ω)) = c • partitionValue W basePair ⊞₂ x H := by
    rw [box_comm, shift_eq_of_le_partition hx.eqv hxF uH (ind.symm.mono hHDetermined fun _ _ e => e) κ, box_comm]
  show (c • partitionValue W (slotCompression p 0 ∘ linearCombo A₁ A₂ s) ⊞₂ x (down3 p j ∘ linearCombo A₁ A₂ s)) ⊞₂
      (c • partitionValue W (slotCompression p 0 ∘ A₂) ⊞₂ x' (down3 p j ∘ A₂)) = _
  rw [s₁, s₂, first_digit_partition_line_invariant, hDownEq, carry]
  exact (dist_box_and_assoc_of_indep ind ((polar_partitionElement low.1).smul c) (fixed_smul (partitionElement_fixedByStabilizer low.1) c)
      ((hx.eqv.perm_apply_eq_of_fixes_torsion uH).mono hHDetermined)
    ((hx'.eqv.perm_apply_eq_of_fixes_torsion hAFirst).mono (snd_factors_through_pair _ _))).2.symm

end ArithmeticCore.E.PreliminaryApproximation

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.E.PreliminaryApproximation
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.PrimeCoordinates.EquivariantPartitions MetricCone AuxiliaryTheory.PrimeCoordinates.DigitPartitionGeometry

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResidueClosureModel p} [W.IsDense] {j : ℕ}

private theorem linePoint_one {m : ℕ} (E₁ E₂ : SampleDomain → ZMod m) : linearCombo E₁ E₂ 1 = fun ω => E₁ ω + E₂ ω :=
  funext fun _ => by simp [linearCombo]

private theorem linePoint_zero2 {m : ℕ} (E₁ E₂ : SampleDomain → ZMod m) : linearCombo E₁ E₂ 0 = E₁ :=
  funext fun _ => by simp [linearCombo]

private theorem slot_compression_down_nondegenerate_indep2 {L : SampleDomain → ZMod (p ^ (j + 1))} (hL : Uniform2 L) :
    Uniform2 (slotCompression p 0 ∘ L) ∧ Uniform2 (down3 p j ∘ L) ∧ Indep (slotCompression p 0 ∘ L) (down3 p j ∘ L) :=
  nondegenerate_pair_iff.1 (nondegenerate_comp_bijective hL (digit_zero_down_bijective j))

private theorem symmetric_pre {c : ℝ≥0} {x : LevelFunction W j} (hx : EquivariantPolarFamily x) : EquivariantPolarFamily (pre c x) := by
  refine ⟨fun g L hL => ?_, fun L hL => ?_⟩ <;> obtain ⟨e, L₁, ind⟩ := slot_compression_down_nondegenerate_indep2 hL
  · simp only [pre]
    rw [smul_box2, smul_comm, smul_partitionElement g e.1, hx.eqv g _ L₁]
    rfl
  · exact (invariantPart_and_polar_box_of_indep ind ((polar_partitionElement e.1).smul c) ((stabilizer_fixed_closed_subcone _).1.smul c _ (partitionElement_fixedByStabilizer e.1))
        (hx.eqv.perm_apply_eq_of_fixes_torsion L₁)).2
      (hx.outputNode _ L₁)

omit [W.IsDense] in
private theorem symmetric_smul_partition (c : ℝ≥0) : EquivariantPolarFamily fun E : SampleDomain → ZMod (p ^ j) => c • partitionValue W E :=
  ⟨fun g E hE => by rw [smul_comm, smul_partitionElement g hE.1], fun _ hE => (polar_partitionElement hE.1).smul c⟩

omit [W.IsDense] in
private theorem pre_smul_partition (c : ℝ≥0) {L : SampleDomain → ZMod (p ^ (j + 1))} (hL : Uniform2 L) :
    pre c (fun E : SampleDomain → ZMod (p ^ j) => c • partitionValue W E) L = c • partitionValue W L := by
  have split : partitionValue W L = partitionValue W (slotCompression p 0 ∘ L) ⊞₂ partitionValue W (down3 p j ∘ L) :=
    (partitionElement_eq_of_refines (fun _ _ e => (digit_zero_down_bijective j).1 e)
        (determined_comp (fun y => (slotCompression p 0 y, down3 p j y)) L)).trans
      (partitionElement_pair_of_indep (slot_compression_down_nondegenerate_indep2 hL).2.2).1
  simp only [pre]
  rw [split, smul_box]

private theorem pre_mono (hMainApp : PreLineDecomposition) {c : ℝ≥0} {x x' : LevelFunction W j} (hx : EquivariantPolarFamily x)
    (hF : Le x fun E => c • partitionValue W E)
    (hx' : EquivariantPolarFamily x') (h : Le x x') : Le (pre c x) (pre c x') := by
  intro L L' hL
  have one := hMainApp hx hF hx' L L' hL 1
  have zero := hMainApp hx hF hx' L L' hL 0
  rw [linePoint_one, linePoint_one, h _ _ (nondegenerate_pair_comp_balanced hL (balanced_down j) (balanced_down j))] at one
  rw [linePoint_zero2, linePoint_zero2] at zero
  rw [one, zero]

theorem pre_bounds_of_addition (hPreLineDecomposition : PreLineDecomposition) : PreTransformBounds := by
  intro p _ _ W _ j c x hx hF
  refine ⟨symmetric_pre hx, fun L L' hL => ?_, fun x' hx' h => pre_mono hPreLineDecomposition hx hF hx' h⟩
  have := pre_mono hPreLineDecomposition hx hF (symmetric_smul_partition c) hF L L' hL
  rwa [pre_smul_partition c (nondegenerate_pair_iff.1 hL).2.1] at this

end ArithmeticCore.E.PreliminaryApproximation

end

end
