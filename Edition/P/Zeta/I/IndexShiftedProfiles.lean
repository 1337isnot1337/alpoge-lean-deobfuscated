/- Reading edition
Adds the reversed index profile to a weighted profile, keeping truncation and turning a
gap bound into ordering, to derive a property of reversed cone sums for dominated
profiles.
-/

module

public import P.Zeta.T.TranslationSectionSpecification
public import P.Zeta.L.ListSumsOfRestrictedTables
public import P.Zeta.T.TriangularChangeOfDigitCoordinates
public import P.Zeta.P.PascalShiftTriangularFactorization

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace ZetaTheory.ProjectiveLineShells.ReversedGram.ReversedCone.SplittingResults
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.CoordinateModels MetricCone AuxiliaryTheory.LocalModels Matrix ZetaTheory.WittFrameConstruction ZetaTheory.ProjectiveLineShells ZetaTheory.ProjectiveLineShells.SectionConstruction2

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResidueClosureModel p} [W.IsDense] {D : WeightedSupportSystem W} (S : Scheme2 D)
  {U : Set ℝ} {lam : ℝ≥0} {m r : ℕ} (ι : ℕ ↪ ℕ) {Ω : FiniteRankModel.{0} (PrimeFieldClosure p)} {X : TorusOrbits m Ω (logInner p (indicatorWeight U) (indicatorWeight U))}
  {φ : Ω.toSubmoduleModel.Hom W.M.toSubmoduleModel} (hφ : FiniteRankModel.PreservesDim φ)

namespace IndexShift

theorem nondegenerate_appended : Uniform2 (fun ω α => basisCoordForms (p := p) (m := m) ι r α ω) := by
  have h := coord_forms_nondegenerate (p := p) (m := m) (ι := ι) (1 : LinearGroup p m) (r + 1)
  simpa [basisCoordForms, PrimeCoordinates.survives] using h

theorem nsmul_window_eq_window_profile_family (k : Fin (r + 1) → ℕ) (n : ℕ) (U : Set ℝ) :
    (fun i => k i • ZeroEstimates.Cone.prefixProfile n (indicatorWeight U)) =
      windowProfileFamily2 (fun i j => if j < n then (k i : ℝ≥0) else 0) U := by
  funext i j μ
  simp only [windowProfileFamily2, ZeroEstimates.Cone.prefixProfile, Pi.smul_apply]
  split_ifs <;> simp [nsmul_eq_mul]

theorem decreasing_truncated_constant_coeffs (k : Fin (r + 1) → ℕ) (n : ℕ) :
    IsTruncatedAntitone n (fun i j => if j < n then (k i : ℝ≥0) else 0) := by
  refine ⟨fun i a b hab => ?_, fun i j hj => by simp [not_lt.2 hj]⟩
  by_cases hb : b < n
  · have ha : a < n := lt_of_le_of_lt hab hb
    simp [ha, hb]
  · simp [hb]

theorem scaled_profile_decreasing (k : Fin (r + 1) → ℕ) (n : ℕ) (hU : MeasurableSet U) (hUI : U ⊆ admissibleWindow p) :
    IsDecreasingTable n (fun i => k i • ZeroEstimates.Cone.prefixProfile n (indicatorWeight U)) := by
  rw [nsmul_window_eq_window_profile_family k n U]
  exact RenamingEquivariance.isDecreasingTable_restrict (decreasing_truncated_constant_coeffs _ _) hU hUI

theorem weighted_profile_add_reversed_index (y : Fin (r + 1) → ℕ → ℝ≥0) (n : ℕ) (U : Set ℝ) :
    windowProfileFamily2 y U + descendingProfileFamily r n (indicatorWeight U) ∘ Fin.rev = windowProfileFamily2 (fun i j => y i j + if j < n then ((i : ℕ) : ℝ≥0) else 0) U := by
  funext i j μ
  have e : r - ((Fin.rev i : Fin (r + 1)) : ℕ) = (i : ℕ) := by
    rw [Fin.val_rev]
    have := i.isLt
    omega
  simp only [windowProfileFamily2, descendingProfileFamily, Pi.add_apply, Function.comp_apply, Pi.smul_apply, ZeroEstimates.Cone.prefixProfile, e]
  split_ifs <;> simp [add_smul, nsmul_eq_mul, smul_eq_mul, add_mul]

theorem truncated_add_index {y : Fin (r + 1) → ℕ → ℝ≥0} {n : ℕ} (hy : IsTruncatedAntitone n y) :
    IsTruncatedAntitone n (fun i j => y i j + if j < n then ((i : ℕ) : ℝ≥0) else 0) := by
  refine ⟨fun i a b hab => add_le_add (hy.1 i hab) ?_, fun i j hj => by simp [hy.2 i j hj, not_lt.2 hj]⟩
  by_cases hb : b < n
  · simp [lt_of_le_of_lt hab hb, hb]
  · simp [hb]

theorem ordered_of_gap_bound {y : Fin (r + 1) → ℕ → ℝ≥0} {n : ℕ} (hy : IsTruncatedAntitone n y) (hgy : isGapBounded p (indicatorWeight U) (windowProfileFamily2 y U)) :
    isRowIncreasing p (windowProfileFamily2 (fun i j => y i j + if j < n then ((i : ℕ) : ℝ≥0) else 0) U) := by
  intro i j μ hμ
  have h := hgy i j μ hμ
  simp only [windowProfileFamily2, Pi.smul_apply, smul_eq_mul] at h ⊢
  by_cases hj : j < n
  · simp only [hj, if_true, Fin.val_succ, Fin.coe_castSucc, Nat.cast_add, Nat.cast_one]
    calc (y i.castSucc j + ((i : ℕ) : ℝ≥0)) * indicatorWeight U μ
          = y i.castSucc j * indicatorWeight U μ + ((i : ℕ) : ℝ≥0) * indicatorWeight U μ := by ring
      _ ≤ (y i.succ j * indicatorWeight U μ + indicatorWeight U μ) + ((i : ℕ) : ℝ≥0) * indicatorWeight U μ := by gcongr
      _ = (y i.succ j + (((i : ℕ) : ℝ≥0) + 1)) * indicatorWeight U μ := by ring
  · have h1 := hy.2 i.castSucc j (not_lt.1 hj)
    have h2 := hy.2 i.succ j (not_lt.1 hj)
    simp [hj, h1, h2]

end IndexShift

theorem reversed_cone_dominated_property (hU : IsOpen U) (hUI : U ⊆ admissibleWindow p) {y : Fin (r + 1) → ℕ → ℝ≥0} (hy : IsTruncatedAntitone (m + 1) y)
    (hfy : isModuliDominated p (windowProfileFamily2 y U)) (hgy : isGapBounded p (indicatorWeight U) (windowProfileFamily2 y U)) :
    infinityShellPoint S (m + 1) (windowProfileFamily2 y U) (fun ω α => basisCoordForms (m := m) ι r α ω) ⊞₂
        finiteShellPoint S (m + 1) (descendingProfileFamily r (m + 1) (indicatorWeight U)) (fun ω α => basisCoordForms (m := m) ι r α ω) 0 =
      finiteShellPoint S (m + 1) (windowProfileFamily2 y U) (fun ω α => basisCoordForms (m := m) ι r α ω) 1 ⊞₂
        finiteShellPoint S (m + 1) (descendingProfileFamily r (m + 1) (indicatorWeight U)) (fun ω α => basisCoordForms (m := m) ι r α ω) 0 := by
  classical
  set Z : SampleDomain → Fin (r + 1) → ZMod (p ^ (m + 1)) := fun ω α => basisCoordForms (m := m) ι r α ω with blockMatrix
  have hZNondegenerate : Uniform2 Z := IndexShift.nondegenerate_appended ι
  have hUMeasurable : MeasurableSet U := hU.measurableSet
  have hYFamily : IsDecreasingTable (m + 1) (windowProfileFamily2 y U) := RenamingEquivariance.isDecreasingTable_restrict hy hUMeasurable hUI
  have hUT : IsDecreasingTable (m + 1) (descendingProfileFamily r (m + 1) (indicatorWeight U)) :=
    IndexShift.scaled_profile_decreasing (fun i : Fin (r + 1) => r - (i : ℕ)) (m + 1) hUMeasurable hUI
  have hfU : isModuliDominated p (descendingProfileFamily r (m + 1) (indicatorWeight U)) := by
    intro i j μ _
    simp only [descendingProfileFamily, Pi.smul_apply, Fin.val_succ, Fin.coe_castSucc]
    exact nsmul_le_nsmul_left zero_le (Nat.sub_le_sub_left (Nat.le_succ _) r)
  have hUTRev : IsDecreasingTable (m + 1) (descendingProfileFamily r (m + 1) (indicatorWeight U) ∘ Fin.rev) := fun i => hUT (Fin.rev i)
  have hyRev : IsDecreasingTable (m + 1) (windowProfileFamily2 y U ∘ Fin.rev) := fun i => hYFamily (Fin.rev i)
  have hYSetRelation := IndexShift.weighted_profile_add_reversed_index y (m + 1) U
  have hTransformedSet := RenamingEquivariance.isDecreasingTable_restrict (IndexShift.truncated_add_index hy) hUMeasurable hUI
  have hPCondition : isRowIncreasing p _ := IndexShift.ordered_of_gap_bound hy hgy
  obtain ⟨C, T₁, T₂, hC, h1, h2, hT₁, hLeftDiag, hT₂, hRightDiag⟩ :=
    PascalShiftFactorization.pascalShift_triangular_factorization (R := ZMod (p ^ (m + 1))) r 0 1 (by rw [zero_sub]; exact isUnit_one.neg)
  have hCZNondegenerate : Uniform2 fun ω => C *ᵥ Z ω := Rational2.nondegenerate_mul_vec_of_is_unit_det hZNondegenerate hC
  have hRevEq : (fun ω => Z ω ∘ Fin.rev) = fun ω => T₂ *ᵥ (C *ᵥ Z ω) := by
    funext ω
    rw [Matrix.mulVec_mulVec, ← h2, pascalShiftMatrix_zero]
    funext i
    simp [Matrix.mulVec, dotProduct, Matrix.submatrix, Matrix.one_apply]
  have hBinomialOneEq : (fun ω => binomialMatrix ((1 : ℤ) : ZMod (p ^ (m + 1))) (Z ω)) = fun ω => T₁ *ᵥ (C *ᵥ Z ω) := by
    funext ω
    rw [Matrix.mulVec_mulVec, ← h1]
    simp [binomialMatrix]
  have hBinomialZeroEq : (fun ω => binomialMatrix ((0 : ℤ) : ZMod (p ^ (m + 1))) (Z ω)) = Z := by
    funext ω
    simp [binomialMatrix, pascalShiftMatrix_zero]
  have hL : infinityShellPoint S (m + 1) (windowProfileFamily2 y U) Z ⊞₂ finiteShellPoint S (m + 1) (descendingProfileFamily r (m + 1) (indicatorWeight U)) Z 0 =
      ZeroEstimates.Cone.coneSum2 S (m + 1) (windowProfileFamily2 (fun i j => y i j + if j < m + 1 then ((i : ℕ) : ℝ≥0) else 0) U)
        (fun ω => C *ᵥ Z ω) := by
    unfold infinityShellPoint finiteShellPoint
    rw [hBinomialZeroEq, Rational2.cone_sum_rev_eq (S := S) hyRev hZNondegenerate, Rational2.cone_sum_rev_eq (S := S) hUT hZNondegenerate,
      show (windowProfileFamily2 y U ∘ Fin.rev) ∘ Fin.rev = windowProfileFamily2 y U by funext i; simp,
      ← ZeroEstimates.Cone.cone_add_eq_join (S := S) hYFamily hUTRev (Rational2.nondegenerate_comp_rev hZNondegenerate), hYSetRelation, hRevEq]
    exact cone_invariant_upper_triangular (S := S) hTransformedSet hPCondition hT₂ hRightDiag hCZNondegenerate
  have hR : finiteShellPoint S (m + 1) (windowProfileFamily2 y U) Z 1 ⊞₂ finiteShellPoint S (m + 1) (descendingProfileFamily r (m + 1) (indicatorWeight U)) Z 0 =
      ZeroEstimates.Cone.coneSum2 S (m + 1) (windowProfileFamily2 (fun i j => y i j + if j < m + 1 then ((i : ℕ) : ℝ≥0) else 0) U)
        (fun ω => C *ᵥ Z ω) := by
    unfold finiteShellPoint
    rw [hBinomialZeroEq, Rational2.cone_sum_rev_eq (S := S) hUT hZNondegenerate, hRevEq,
      cone_invariant_upper_triangular (S := S) hUTRev (Rational2.rev_increasing_of_dominated hfU) hT₂ hRightDiag hCZNondegenerate, hBinomialOneEq,
      cone_invariant_lower_triangular (S := S) hYFamily hfy hT₁ hLeftDiag hCZNondegenerate, ← ZeroEstimates.Cone.cone_add_eq_join (S := S) hYFamily hUTRev hCZNondegenerate, hYSetRelation]
  rw [hL, hR]

end ZetaTheory.ProjectiveLineShells.ReversedGram.ReversedCone.SplittingResults
