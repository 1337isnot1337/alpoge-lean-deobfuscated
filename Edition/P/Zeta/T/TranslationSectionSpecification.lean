/- Reading edition
Defines unipotent translation matrices, the combined coordinate point, and the
specification of a section with prescribed generic fibres and pairing bounds, then asserts
such a section exists for positive r.
-/

module
public import P.Zeta.T.TorusTwistApproximation
public import P.Zeta.S.ShellFiltrationPredicate
public import P.Zeta.F.FiltrationFromTorusLimits
public import P.Zeta.G.GradingEventualProperties
public import P.Zeta.T.TranslatedConeFirstMoment
public import P.Zeta.E.EventualBoundsForBoxSums
public import P.Auxiliary.G.GroupActionsOnFiltrationSpaces

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZetaTheory.ProjectiveLineShells.SectionConstruction2
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.CoordinateModels MetricCone AuxiliaryTheory.LocalModels Matrix ZetaTheory.WittFrameConstruction ZetaTheory.ProjectiveLineShells

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResidueClosureModel p} [W.IsDense] {D : WeightedSupportSystem W} (S : Scheme2 D)
  {U : Set ℝ} {lam : ℝ≥0} {m r : ℕ} (ι : ℕ ↪ ℕ) {Ω : FiniteRankModel.{0} (PrimeFieldClosure p)} {X : TorusOrbits m Ω (logInner p (indicatorWeight U) (indicatorWeight U))}
  {φ : Ω.toSubmoduleModel.Hom W.M.toSubmoduleModel} (hφ : FiniteRankModel.PreservesDim φ) {ξ : WittMatrixFiltrationFamily W (m + 1)} {c : Fin (r + 1) → ℕ → ℝ≥0}

def translationMatrix (v : PrimeFieldClosure p) : GL (Fin 2) (PrimeFieldClosure p) :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero !![1, v; 0, 1] (by simp [Matrix.det_fin_two_of])

def combinedCoordPoint (c : Fin (r + 1) → ℕ → ℝ≥0) : W.M.F := finiteShellPoint S (m + 1) (windowProfileFamily2 c U) (fun ω α => basisCoordForms ι r α ω) 1

structure SectionSpec (ξ : WittMatrixFiltrationFamily W (m + 1)) (c : Fin (r + 1) → ℕ → ℝ≥0) (η : FrobeniusProjectiveFiltration p W.M) : Prop where
  hasFiniteDegree : η.HasFiniteDegree2
  fib : ∀ s : (PrimeFieldClosure p)ˣ, (s : PrimeFieldClosure p) ≠ 1 →
    η.eval2 ((s : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p)) = ξ (basisCoordForms ι r) (pascalShiftMatrix r (WittVector.teichmuller p (s : PrimeFieldClosure p))) (shiftIncrement (m + 1) c)
  of_admissible_frame_combination : ProjectiveFiltration.localPairing ((0 : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p)) (indexTwistedGrading hφ (X := X) r).up η =
    -pairing2 (indexTwistedGrading hφ (X := X) r).down2 (combinedCoordPoint (U := U) (m := m) S ι c)
  hLocalRelation : ProjectiveFiltration.localPairing OnePoint.infty (indexTwistedGrading hφ (X := X) r).down2 η = -pairing2 (indexTwistedGrading hφ (X := X) r).up (combinedCoordPoint (U := U) (m := m) S ι c)
  dg : η.degree4 ≤ -pairing2 (indexTwistedGrading hφ (X := X) r).up (combinedCoordPoint (U := U) (m := m) S ι c) - pairing2 (indexTwistedGrading hφ (X := X) r).down2 (combinedCoordPoint (U := U) (m := m) S ι c)

theorem exists_section_spec (hr : 1 ≤ r) (hU : IsOpen U) (hUI : U ⊆ admissibleWindow p) (ok : withinBounds p (indicatorWeight U) lam)
    (hξ : IsLawfulSchemeCombination S U lam m ξ)
    (hX : ∀ N, isTame N → FiniteRankModel.mapFiltration φ (hφ Unit) (X.ζ N) = S.extendedRep (indicatorWeight U) lam ι N) (hc : IsTruncatedAntitone (m + 1) c) :
    ∃ η : FrobeniusProjectiveFiltration p W.M, SectionSpec S ι hφ (X := X) (U := U) ξ c η := by
  have hκ : 0 < logInner p (indicatorWeight U) (indicatorWeight U) := ok.pos
  have h1 : (indexWeightVector r) 1 = 1 := by
    unfold indexWeightVector
    rw [Finsupp.finset_sum_apply, Finset.sum_eq_single (⟨1, by omega⟩ : Fin (r + 1))]
    · simp
    · intro b _ hb
      rw [Finsupp.single_apply, if_neg]
      intro h
      exact hb (Fin.ext h)
    · simp
  have hk : -indexWeightVector r ≠ 0 := by
    intro h
    have h' := congrArg (fun f : ℕ →₀ ℤ => f 1) h
    simp [Finsupp.neg_apply, h1] at h'
  have hat : ∀ a, (indexTwistedGrading hφ (X := X) r).up.extendedGroupLaw {a} = 0 := fun a => by
    show (FiniteRankModel.mapFiltration φ (hφ Unit) (X.leftComponent (-indexWeightVector r)).up).extendedGroupLaw {a} = 0
    rw [FiniteRankModel.isoTransfer_preserves_total]
    exact ZetaTheory.ProjectiveLineShells.grading_atom_eq_zero_of_ne_zero X hκ hk a
  obtain ⟨hNSpec, hNBound⟩ := TranslatedMoments.shifted_rep_matches_cone S ι hφ (r := r) hU hUI ok hX
  obtain ⟨η, hfin, hEtaCondition, h0, hinf, hEtaEstimate⟩ := ZetaTheory.ProjectiveLineShells.exists_finite_filtration_extension (N := indexTwistedGrading hφ (X := X) r) hat hNSpec hNBound
    (TranslatedMoments.translated_cone_first_moment_zero S ι hU hUI hc) (TranslatedMoments.translated_rep_eventually_bounded S ι hφ hU hUI ok hX hc)
    (fun s => ξ (basisCoordForms ι r) (pascalShiftMatrix r (WittVector.teichmuller p s)) (shiftIncrement (m + 1) c))
    (fun s => twisted_grading_approximates_shell S ι hφ hU hUI ok hξ hX hc s)
  exact ⟨η, hfin, fun s hs => hEtaCondition s (Units.ne_zero s) hs, h0, hinf, hEtaEstimate⟩

end ZetaTheory.ProjectiveLineShells.SectionConstruction2
