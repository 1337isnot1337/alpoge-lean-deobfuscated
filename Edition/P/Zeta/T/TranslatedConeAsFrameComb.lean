/- Reading edition
Identifies the translated cone sum of a truncated weighted profile with the frame
combination applied to basis coordinates, the unit translation matrix, and the profile
increments.
-/

module
public import P.Zeta.G.GradingEventualProperties
public import P.Zeta.S.ShellPointTriangularInvariance
public import P.Zeta.T.TriangularChangeOfDigitCoordinates
public import P.Zeta.S.ScaledConeTelescoping
public import P.Zeta.W.WittOrbitLineSpecifications
public import P.Zeta.C.CumulativeTorusProducts
public import P.Zeta.P.PascalShiftMatrixAlgebra
public import P.CoordinateModels.R.RestrictedCoordinateForms
public import P.PrimeCoordinates.D.DigitReductionAndAdaptedBases

@[expose] public section

open MeasureTheory Filter
open scoped NNReal BigOperators
noncomputable section
namespace ZetaTheory.ProjectiveLineShells.TranslationTorus
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.CoordinateModels MetricCone Matrix ZetaTheory.WittFrameConstruction ZetaTheory.ProjectiveLineShells

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResidueClosureModel p} [W.IsDense] {D : WeightedSupportSystem W} (S : Scheme2 D)
  {U : Set ℝ} {lam : ℝ≥0} {m r : ℕ} (ι : ℕ ↪ ℕ) {Ω : FiniteRankModel.{0} (PrimeFieldClosure p)} {X : TorusOrbits m Ω (logInner p (indicatorWeight U) (indicatorWeight U))}
  {φ : Ω.toSubmoduleModel.Hom W.M.toSubmoduleModel} (hφ : FiniteRankModel.PreservesDim φ)

theorem translated_cone_eq_frame_comb (hU : IsOpen U) (hUI : U ⊆ admissibleWindow p) {ξ : WittMatrixFiltrationFamily W (m + 1)}
    (hξ : IsLawfulSchemeCombination S U lam m ξ) {c : Fin (r + 1) → ℕ → ℝ≥0} (hc : IsTruncatedAntitone (m + 1) c) :
    finiteShellPoint S (m + 1) (windowProfileFamily2 c U) (fun ω α => coordForm ι (basisVector (α : ℕ) : LevelVector p m) ω) 1 = ξ (fun l : Fin (r + 1) => coordForm ι (basisVector (l : ℕ) : LevelVector p m)) (pascalShiftMatrix r (1 : WittRing2 p)) (shiftIncrement (m + 1) c) := by
  have hBasisCoordsNondeg : Uniform2 fun ω (l : Fin (r + 1)) => coordForm ι (basisVector (l : ℕ) : LevelVector p m) ω := by
    have h := coord_forms_nondegenerate (p := p) (ι := ι) (1 : LinearGroup p m) (r + 1)
    have e : (fun ω (l : Fin (r + 1)) => coordForm ι (PrimeCoordinates.survives (1 : LinearGroup p m) l) ω) =
        fun ω (l : Fin (r + 1)) => coordForm ι (basisVector (l : ℕ) : LevelVector p m) ω := by
      funext ω l
      rw [NatPrimes.unit_generator_basis_vector]
    rwa [e] at h
  have hCoordTransformEq : ∀ (α : Fin (r + 1)) (ω : SampleDomain),
      binomialMatrix ((1 : ℤ) : ZMod (p ^ (m + 1))) (fun l : Fin (r + 1) => coordForm ι (basisVector (l : ℕ) : LevelVector p m) ω) α =
        ∑ β, ((pascalShiftMatrix r (1 : ℤ) α β : ℤ) : ZMod (p ^ (m + 1))) * coordForm ι (basisVector (β : ℕ) : LevelVector p m) ω := by
    intro α ω
    simp [binomialMatrix, pascalShiftMatrix, Matrix.mulVec, dotProduct]
  have hE := Rational2.nondegenerate_binomialMatrix_map hBasisCoordsNondeg ((1 : ℤ) : ZMod (p ^ (m + 1)))
  have hTransformedCoordsNondeg : Uniform2 fun ω (α : Fin (r + 1)) =>
      ∑ β, ((pascalShiftMatrix r (1 : ℤ) α β : ℤ) : ZMod (p ^ (m + 1))) * coordForm ι (basisVector (β : ℕ) : LevelVector p m) ω := by
    convert hE using 1
    funext ω α
    exact (hCoordTransformEq α ω).symm
  have hframe : HasIndependentResidueRows (1 : Matrix (Fin (r + 1)) (Fin (r + 1)) (WittRing2 p)) := by
    have e : (fun (α l : Fin (r + 1)) => ((1 : Matrix (Fin (r + 1)) (Fin (r + 1)) (WittRing2 p)) α l).coeff 0) =
        fun α => Pi.basisFun (PrimeFieldClosure p) (Fin (r + 1)) α := by
      funext α l
      rw [Pi.basisFun_apply, Matrix.one_apply, Pi.single_apply]
      by_cases h : α = l
      · subst h
        simp
      · simp [h, Ne.symm h]
    unfold HasIndependentResidueRows
    rw [e]
    exact (Pi.basisFun (PrimeFieldClosure p) (Fin (r + 1))).linearIndependent
  have hOneMulCastMatrix : (1 : Matrix (Fin (r + 1)) (Fin (r + 1)) (WittRing2 p)) * (pascalShiftMatrix r (1 : ℤ)).map (Int.cast : ℤ → WittRing2 p) =
      pascalShiftMatrix r (1 : WittRing2 p) := by
    rw [Matrix.one_mul]
    ext i l
    simp [pascalShiftMatrix, Matrix.map_apply]
  have hPullBasisCoords := hξ.2.pull (fun l : Fin (r + 1) => coordForm ι (basisVector (l : ℕ) : LevelVector p m)) (pascalShiftMatrix r (1 : ℤ))
    (1 : Matrix (Fin (r + 1)) (Fin (r + 1)) (WittRing2 p)) (shiftIncrement (m + 1) c) hBasisCoordsNondeg hTransformedCoordsNondeg hframe
  unfold finiteShellPoint
  rw [cone_scaled_eq_lifting S hc hU hUI hE,
    ← hξ.2.base (fun (α : Fin (r + 1)) ω => binomialMatrix ((1 : ℤ) : ZMod (p ^ (m + 1)))
      (fun l : Fin (r + 1) => coordForm ι (basisVector (l : ℕ) : LevelVector p m) ω) α) (shiftIncrement (m + 1) c) hE,
    ← hOneMulCastMatrix]
  refine (congrArg (fun E : Fin (r + 1) → SampleDomain → ZMod (p ^ (m + 1)) => ξ E 1 (shiftIncrement (m + 1) c))
    (funext fun α => funext fun ω => hCoordTransformEq α ω)).trans ?_
  convert hPullBasisCoords using 1

end ZetaTheory.ProjectiveLineShells.TranslationTorus
