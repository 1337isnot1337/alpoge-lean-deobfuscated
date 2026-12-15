/- Reading edition
Shows that the relative tangent cone sum cancels the translated cone sum within the graded
filtration determined by the negative constant and index weight representations.
-/

module
public import P.Zeta.G.GradingEventualProperties
public import P.Zeta.S.ShellPointTriangularInvariance
public import P.Zeta.W.WittOrbitLineSpecifications
public import P.Zeta.C.CumulativeTorusProducts
public import P.Zeta.G.GradedConeIdentification
public import P.Zeta.P.PositiveShiftCancellingLift

@[expose] public section

open MeasureTheory Filter
open scoped NNReal BigOperators
noncomputable section
namespace ZetaTheory.ProjectiveLineShells.TranslationTorus
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.CoordinateModels MetricCone Matrix ZetaTheory.WittFrameConstruction ZetaTheory.ProjectiveLineShells

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResidueClosureModel p} [W.IsDense] {D : WeightedSupportSystem W} (S : Scheme2 D)
  {U : Set ℝ} {lam : ℝ≥0} {m r : ℕ} (ι : ℕ ↪ ℕ) {Ω : FiniteRankModel.{0} (PrimeFieldClosure p)} {X : TorusOrbits m Ω (logInner p (indicatorWeight U) (indicatorWeight U))}
  {φ : Ω.toSubmoduleModel.Hom W.M.toSubmoduleModel} (hφ : FiniteRankModel.PreservesDim φ)

theorem relative_tangent_cancels_translated (hU : IsOpen U) (hUI : U ⊆ admissibleWindow p) (ok : withinBounds p (indicatorWeight U) lam) (hX : ∀ N, isTame N → FiniteRankModel.mapFiltration φ (hφ Unit) (X.ζ N) = S.extendedRep (indicatorWeight U) lam ι N)
    {c : Fin (r + 1) → ℕ → ℝ≥0} (hc : IsTruncatedAntitone (m + 1) c) :
    Filtration2.CancelsOnSteps (finiteShellPoint S (m + 1) (constantProfileFamily r (m + 1) (indicatorWeight U)) (fun ω α => coordForm ι (basisVector (α : ℕ) : LevelVector p m) ω) 0)
        (FiniteRankModel.mapFiltration φ (hφ Unit) (X.leftComponent (-((r : ℤ) • ∑ l : Fin (r + 1), Finsupp.single (l : ℕ) (1 : ℤ)))).up)
        (finiteShellPoint S (m + 1) (windowProfileFamily2 c U) (fun ω α => coordForm ι (basisVector (α : ℕ) : LevelVector p m) ω) 1) ∧
      Filtration2.CancelsOnSteps (finiteShellPoint S (m + 1) (constantProfileFamily r (m + 1) (indicatorWeight U)) (fun ω α => coordForm ι (basisVector (α : ℕ) : LevelVector p m) ω) 0)
        (FiniteRankModel.mapFiltration φ (hφ Unit) (X.leftComponent (-((r : ℤ) • ∑ l : Fin (r + 1), Finsupp.single (l : ℕ) (1 : ℤ)))).up)
        ((X.leftComponent (-∑ l : Fin (r + 1), Finsupp.single (l : ℕ) (l : ℤ))).map hφ).up := by
  have hk : (∑ l : Fin (r + 1), Finsupp.single (l : ℕ) (((fun _ : Fin (r + 1) => r) l : ℕ) : ℤ)) =
      (r : ℤ) • ∑ l : Fin (r + 1), Finsupp.single (l : ℕ) (1 : ℤ) := by
    rw [Finset.smul_sum]
    simp [Finsupp.smul_single]
  have hSumEq : finiteShellPoint S (m + 1) (constantProfileFamily r (m + 1) (indicatorWeight U)) (fun ω α => coordForm ι (basisVector (α : ℕ) : LevelVector p m) ω) 0 =
      FiniteRankModel.mapFiltration φ (hφ Unit) (X.leftComponent ((r : ℤ) • ∑ l : Fin (r + 1), Finsupp.single (l : ℕ) (1 : ℤ))).up := by
    rw [← hk]
    exact cone_sum_eq_graded_up S ι hφ hU hUI ok hX (fun _ => r)
  have hneg : FiniteRankModel.mapFiltration φ (hφ Unit) (X.leftComponent (-((r : ℤ) • ∑ l : Fin (r + 1), Finsupp.single (l : ℕ) (1 : ℤ)))).up =
      FiniteRankModel.mapFiltration φ (hφ Unit) (X.leftComponent ((r : ℤ) • ∑ l : Fin (r + 1), Finsupp.single (l : ℕ) (1 : ℤ))).down2 := by
    rw [X.gradingOf_neg]
    rfl
  rw [hSumEq, hneg]
  refine ⟨?_, ?_⟩
  · obtain ⟨y, hy, hyΦ⟩ := PositiveShiftLift.exists_cancelling_lift S ι hφ hU hUI ok hX hc
    rw [← hyΦ]
    exact (PrimeCoordinates.mapFiltration_cancelsOnSteps_iff φ (hφ Unit)).2 hy
  · exact (PrimeCoordinates.mapFiltration_cancelsOnSteps_iff φ (hφ Unit)).2 (X.gradingOf_cancels _ _).1

end ZetaTheory.ProjectiveLineShells.TranslationTorus
