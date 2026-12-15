/- Reading edition
Shows that the relative tangent cone sum is opposite, in the filtration sense, to the
image of the representation graded by the negative constant index weight.
-/

module
public import P.Zeta.T.TorusTwistApproximation
public import P.Zeta.G.GradedConeIdentification

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZetaTheory.ProjectiveLineShells.ReversedGram.RepGram
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.CoordinateModels MetricCone Matrix ZetaTheory.WittFrameConstruction ZetaTheory.ProjectiveLineShells

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResidueClosureModel p} [W.IsDense] {D : WeightedSupportSystem W} (S : Scheme2 D)
  {U : Set ℝ} {lam : ℝ≥0} {m r : ℕ} (ι : ℕ ↪ ℕ) {Ω : FiniteRankModel.{0} (PrimeFieldClosure p)} {X : TorusOrbits m Ω (logInner p (indicatorWeight U) (indicatorWeight U))}
  {φ : Ω.toSubmoduleModel.Hom W.M.toSubmoduleModel} (hφ : FiniteRankModel.PreservesDim φ)

theorem relative_tangent_opposite_rep (hU : IsOpen U) (hUI : U ⊆ admissibleWindow p) (ok : withinBounds p (indicatorWeight U) lam)
    (hX : ∀ N, isTame N → FiniteRankModel.mapFiltration φ (hφ Unit) (X.ζ N) = S.extendedRep (indicatorWeight U) lam ι N) :
    Filtration2.IsOpposite (finiteShellPoint S (m + 1) (constantProfileFamily r (m + 1) (indicatorWeight U)) (fun ω α => basisCoordForms ι r α ω) 0)
      (FiniteRankModel.mapFiltration φ (hφ Unit) (X.leftComponent (-((r : ℤ) • onesWeightVector r))).up) := by
  have hk : (∑ l : Fin (r + 1), Finsupp.single (l : ℕ) (((fun _ : Fin (r + 1) => r) l : ℕ) : ℤ)) =
      (r : ℤ) • ∑ l : Fin (r + 1), Finsupp.single (l : ℕ) (1 : ℤ) := by
    rw [Finset.smul_sum]
    simp [Finsupp.smul_single]
  have hSumEq : finiteShellPoint S (m + 1) (constantProfileFamily r (m + 1) (indicatorWeight U)) (fun ω α => coordForm ι (basisVector (α : ℕ) : LevelVector p m) ω) 0 =
      FiniteRankModel.mapFiltration φ (hφ Unit) (X.leftComponent ((r : ℤ) • ∑ l : Fin (r + 1), Finsupp.single (l : ℕ) (1 : ℤ))).up := by
    rw [← hk]
    exact TranslationTorus.cone_sum_eq_graded_up S ι hφ hU hUI ok hX (fun _ => r)
  show Filtration2.IsOpposite (finiteShellPoint S (m + 1) (constantProfileFamily r (m + 1) (indicatorWeight U)) (fun ω α => coordForm ι (basisVector (α : ℕ) : LevelVector p m) ω) 0)
    (FiniteRankModel.mapFiltration φ (hφ Unit) (X.leftComponent (-((r : ℤ) • ∑ l : Fin (r + 1), Finsupp.single (l : ℕ) (1 : ℤ)))).up)
  rw [hSumEq, X.gradingOf_neg]
  exact FiniteRankModel.isoTransfer_equiv _ _ (X.leftComponent _).of_equiv2

end ZetaTheory.ProjectiveLineShells.ReversedGram.RepGram
