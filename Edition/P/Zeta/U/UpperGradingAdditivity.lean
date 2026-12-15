/- Reading edition
Expresses the upper part of the grading as a bounded image of an Lp ratio function, then
derives additivity, vanishing at zero, and explicit formulas for single and nonnegative
finitely supported exponents.
-/

module
public import P.Zeta.B.BinomialShellPointDefinitions
public import P.CoordinateModels.C.CoordinateGradingsAndEquivariance

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.ProjectiveLineShells.GradingUp

open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.CoordinateModels MetricCone

variable {p m : ℕ} [Fact p.Prime] {Ω : FiniteRankModel.{0} (PrimeFieldClosure p)} {κ : ℝ} (X : TorusOrbits m Ω κ)

theorem ratio_scalar_descends_add3 (k k' : ℕ →₀ ℤ) : AuxiliaryTheory.CoordinateModels.ratio_scalar_descends (k + k') = AuxiliaryTheory.CoordinateModels.ratio_scalar_descends k + AuxiliaryTheory.CoordinateModels.ratio_scalar_descends k' := by
  funext x
  unfold AuxiliaryTheory.CoordinateModels.ratio_scalar_descends
  rw [Finsupp.sum_add_index' (fun _ => by simp) (fun _ c₁ c₂ => by push_cast; ring)]
  rfl

theorem grading_up_eq (k : ℕ →₀ ℤ) : (X.leftComponent k).up = X.C.level2 ((X.ratio_admissible k).mem.toLp (AuxiliaryTheory.CoordinateModels.ratio_scalar_descends k)) := rfl

theorem grading_up_add (k k' : ℕ →₀ ℤ) : (X.leftComponent (k + k')).up = (X.leftComponent k).up ⊞₂ (X.leftComponent k').up := by
  rw [grading_up_eq, grading_up_eq, grading_up_eq, ← X.C.filtration_add, ← MemLp.toLp_add]
  congr 1
  exact MemLp.toLp_congr _ _ (Filter.Eventually.of_forall fun x => congrFun (ratio_scalar_descends_add3 k k') x)

theorem grading_up_zero : (X.leftComponent 0).up = 0 := by
  have h0 : AuxiliaryTheory.CoordinateModels.ratio_scalar_descends (0 : ℕ →₀ ℤ) = 0 := by
    funext x
    unfold AuxiliaryTheory.CoordinateModels.ratio_scalar_descends
    exact Finsupp.sum_zero_index
  have hm : MemLp (0 : (ℕ → ℝ) → ℝ) 2 X.C.ν := h0 ▸ (X.ratio_admissible 0).mem
  rw [grading_up_eq, MemLp.toLp_congr _ hm (Filter.Eventually.of_forall fun x => congrFun h0 x), MemLp.toLp_zero,
    X.C.apply_zero]

theorem grading_up_single (l n : ℕ) :
    (X.leftComponent (Finsupp.single l (n : ℤ))).up = (n : ℝ≥0) • X.ζ (toFamily2 (basisVector l : LevelVector p m)) := by
  have hSingleRatioEq : AuxiliaryTheory.CoordinateModels.ratio_scalar_descends (Finsupp.single l (n : ℤ)) =
      ((n : ℝ≥0) : ℝ) • AuxiliaryTheory.CoordinateModels.ratio_scalar_descends (Finsupp.single l 1) := by
    funext x
    unfold AuxiliaryTheory.CoordinateModels.ratio_scalar_descends
    simp [Finsupp.sum_single_index]
  rw [grading_up_eq, MemLp.toLp_congr _ ((X.ratio_admissible (Finsupp.single l 1)).mem.const_smul ((n : ℝ≥0) : ℝ))
    (Filter.Eventually.of_forall fun x => congrFun hSingleRatioEq x),
    MemLp.toLp_const_smul _ (X.ratio_admissible (Finsupp.single l 1)).mem, X.C.filtration_smul, ← grading_up_eq,
    show X.leftComponent (Finsupp.single l 1) = X.coordGrading l from rfl, X.coordGrading_up]

theorem grading_up_of_nonneg {k : ℕ →₀ ℤ} (hk : ∀ l, 0 ≤ k l) :
    (X.leftComponent k).up = coneSum k.support fun l => ((k l).toNat : ℝ≥0) • X.ζ (toFamily2 (basisVector l : LevelVector p m)) := by
  have hL : ∀ L : List ℕ, (X.leftComponent (L.map fun l => Finsupp.single l (k l)).sum).up =
      (L.map fun l => ((k l).toNat : ℝ≥0) • X.ζ (toFamily2 (basisVector l : LevelVector p m))).foldr (· ⊞₂ ·) 0 := by
    intro L
    induction L with
    | nil =>
      simp only [List.map_nil, List.sum_nil, List.foldr_nil]
      exact grading_up_zero X
    | cons l L ih =>
      simp only [List.map_cons, List.sum_cons, List.foldr_cons]
      rw [grading_up_add, ih]
      congr 1
      have hs : Finsupp.single l (k l) = Finsupp.single l (((k l).toNat : ℕ) : ℤ) := by
        rw [Int.toNat_of_nonneg (hk l)]
      rw [hs, grading_up_single]
  have hk' : k = (k.support.toList.map fun l => Finsupp.single l (k l)).sum := by
    rw [Finset.sum_map_toList]
    exact (Finsupp.sum_single k).symm
  unfold coneSum
  conv_lhs => rw [hk']
  exact hL _

end ZetaTheory.ProjectiveLineShells.GradingUp
