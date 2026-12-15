/- Reading edition
Uses stabilizer invariance of the samples and equivariance of the three-point cut to
construct a level function representing its stabilizer projection for p ≥ 7.
-/

import P.Arithmetic.P.PreliminaryComparisonPrinciplesPart2

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.E.PreliminaryApproximation
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.PrimeCoordinates.EquivariantPartitions MetricCone

namespace ProjectedCutExistence

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResidueClosureModel p} [W.IsDense] {j : ℕ}

omit [W.IsDense] in
theorem fixed_by_stabilizer_linear_combo_add_up {y : LevelFunction W (j + 1)} {y' : LevelFunction W j} (hy : Eqv y) (hy' : Eqv y')
    {E E₂ : SampleDomain → ZMod (p ^ (j + 1))} (hE : Uniform2 (pair2 E E₂)) (v : Fin 3) :
    Invariant2 (pair2 E E₂) (y (linearCombo E E₂ ((sampleDegrees v : ℤ) - 6)) ⊞₂ y'.up (j + 1) E₂) :=
  fixed_box ((hy.perm_apply_eq_of_fixes_torsion (nondegenerate_pair_iff.1 (nondegenerate_line_point_pair hE _)).1).mono (line_point_factors_through (Locality.fst_factors_through_pair _ _) (Locality.snd_factors_through_pair _ _) _))
    (((hy'.comp (balanced_reduce (Nat.le_succ j))).perm_apply_eq_of_fixes_torsion (nondegenerate_pair_iff.1 hE).2.1).mono
      (Locality.snd_factors_through_pair _ _))

theorem smul_threePointCut2 (hp : 7 ≤ p) (θ : ℝ≥0) {y : LevelFunction W (j + 1)} {y' : LevelFunction W j} (hy : Eqv y) (hy' : Eqv y')
    {E E₂ : SampleDomain → ZMod (p ^ (j + 1))} (hE : Uniform2 (pair2 E E₂)) (g : RenamingGroup) :
    g • shiftedThreePointCut θ y y' E E₂ = shiftedThreePointCut θ y y' (rename2 g E) (rename2 g E₂) := by
  unfold shiftedThreePointCut
  rw [smul_cut_three_point hp hE.1 (fixed_by_stabilizer_linear_combo_add_up hy hy' hE) θ g]
  congr 1
  funext v
  rw [smul_box2, hy g _ (nondegenerate_pair_iff.1 (nondegenerate_line_point_pair hE _)).1, rename_line_point,
    (hy'.comp (balanced_reduce (Nat.le_succ j))) g _ (nondegenerate_pair_iff.1 hE).2.1]

end ProjectedCutExistence

open ProjectedCutExistence in
theorem choose_fourth_term : ProjectedCutExistence := by
  intro p _ _ W _ j θ y y' hp hy hy'
  obtain ⟨A, hA, -⟩ := exists_nondegenerate_indep (ZMod (p ^ (j + 1)) × ZMod (p ^ (j + 1)))
    (Z := fun _ : SampleDomain => (0 : ZMod 1)) ⟨∅, fun _ _ _ => rfl⟩
  set A₁ : SampleDomain → ZMod (p ^ (j + 1)) := fun ω => (A ω).1
  set A₂ : SampleDomain → ZMod (p ^ (j + 1)) := fun ω => (A ω).2
  replace hA : Uniform2 (pair2 A₁ A₂) := hA
  have u₁ := (nondegenerate_pair_iff.1 hA).1
  obtain ⟨eqv, -⟩ := orbit_extension_eqv_and_base u₁ (fixed_proj A₁ (shiftedThreePointCut θ y y' A₁ A₂))
  refine ⟨_, eqv, fun E E₂ hE => ?_⟩
  obtain ⟨g, hg⟩ := conj' hA.1 hE.1 fun c => (hA.2 c).trans (hE.2 c).symm
  have g₁ : rename2 g A₁ = E := congrArg (fun Z ω => (Z ω).1) hg
  have g₂ : rename2 g A₂ = E₂ := congrArg (fun Z ω => (Z ω).2) hg
  rw [← g₁, orbit_extension_apply_smul (fixed_proj _ _), smul_stabilizer_proj, smul_threePointCut2 hp θ hy hy' hA, g₂]

end ArithmeticCore.E.PreliminaryApproximation
