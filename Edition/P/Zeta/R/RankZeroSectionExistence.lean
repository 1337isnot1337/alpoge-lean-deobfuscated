/- Reading edition
Constructs a filtration section satisfying the section specification in the degenerate
case, using that the binomial matrix of size one is the identity.
-/

module
public import P.Zeta.T.TranslationSectionSpecification
public import P.Zeta.T.TranslatedConeAsFrameComb

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZetaTheory.ProjectiveLineShells.RankZeroSection
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.CoordinateModels MetricCone AuxiliaryTheory.LocalModels Matrix ZetaTheory.WittFrameConstruction ZetaTheory.ProjectiveLineShells ZetaTheory.ProjectiveLineShells.SectionConstruction2

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResidueClosureModel p} [W.IsDense] {D : WeightedSupportSystem W} (S : Scheme2 D)
  {U : Set ℝ} {lam : ℝ≥0} {m : ℕ} (ι : ℕ ↪ ℕ) {Ω : FiniteRankModel.{0} (PrimeFieldClosure p)} {X : TorusOrbits m Ω (logInner p (indicatorWeight U) (indicatorWeight U))}
  {φ : Ω.toSubmoduleModel.Hom W.M.toSubmoduleModel} (hφ : FiniteRankModel.PreservesDim φ) {ξ : WittMatrixFiltrationFamily W (m + 1)} {c : Fin (0 + 1) → ℕ → ℝ≥0}

theorem pascalShiftMatrix_zero {R : Type*} [CommRing R] (s : R) : pascalShiftMatrix 0 s = 1 := by
  ext i l
  fin_cases i
  fin_cases l
  simp [pascalShiftMatrix]

theorem exists_section_rank_zero (hU : IsOpen U) (hUI : U ⊆ admissibleWindow p) (ok : withinBounds p (indicatorWeight U) lam)
    (hξ : IsLawfulSchemeCombination S U lam m ξ)
    (hX : ∀ N, isTame N → FiniteRankModel.mapFiltration φ (hφ Unit) (X.ζ N) = S.extendedRep (indicatorWeight U) lam ι N) (hc : IsTruncatedAntitone (m + 1) c) :
    ∃ η : FrobeniusProjectiveFiltration p W.M, SectionSpec S ι hφ (X := X) (U := U) ξ c η := by
  have hL : Uniform2 (fun ω α => basisCoordForms (p := p) (m := m) ι 0 α ω) := by
    have h := coord_forms_nondegenerate (p := p) (m := m) (ι := ι) (1 : LinearGroup p m) (0 + 1)
    simpa [basisCoordForms, PrimeCoordinates.survives] using h
  have hActionAtZeroEq : ∀ (v : ZMod (p ^ (m + 1))) (z : Fin (0 + 1) → ZMod (p ^ (m + 1))), binomialMatrix v z = z := by
    intro v z
    simp [binomialMatrix, pascalShiftMatrix_zero]
  have hst : ∀ n : ℕ, ZeroEstimates.IsDecreasingProfile n (0 : ℕ → ℝ → ℝ≥0) := fun _ =>
    ⟨fun _ => measurable_const, ⟨0, fun _ _ => le_rfl⟩, fun _ _ => le_rfl, fun _ _ => rfl⟩
  have hZeroInputSpec : ∀ a : ProfileFamily 0, (∀ i, a i = 0) → ∀ v : ℤ,
      finiteShellPoint S (m + 1) a (fun ω α => basisCoordForms ι 0 α ω) v = 0 := by
    intro a ha v
    have ha' : a = 0 := funext ha
    subst ha'
    simp only [finiteShellPoint, hActionAtZeroEq]
    have h := ZeroEstimates.Cone.cone_sum_smul S (A := fun _ : Fin (0 + 1) => (0 : ℕ → ℝ → ℝ≥0))
      (fun _ => hst (m + 1)) (0 : ℝ≥0) hL
    simpa using h
  have hdn : (indexTwistedGrading hφ (X := X) 0).down2 = 0 :=
    (twisted_grading_up_eq (r := 0) S ι hφ hU hUI ok hX).1.trans (hZeroInputSpec _ (fun i => by
      fin_cases i; simp) 0)
  have hUpZero : (indexTwistedGrading hφ (X := X) 0).up = 0 := by
    have h := twisted_grading_down_eq (r := 0) S ι hφ hU hUI ok hX
    rw [hZeroInputSpec (constantProfileFamily 0 (m + 1) (indicatorWeight U)) (fun i => by simp [constantProfileFamily]) 0,
      hZeroInputSpec (descendingProfileFamily 0 (m + 1) (indicatorWeight U)) (fun i => by simp [descendingProfileFamily]) 0, MetricCone.box_zero] at h
    exact h
  refine ⟨ProjectiveFiltration.constantLift _ (combinedCoordPoint (U := U) (m := m) S ι c), ⟨?_, ?_, ?_, ?_, ?_⟩⟩
  · show (ProjectiveFiltration.constantLift _ _).extendedDegree ≠ ⊤
    rw [ProjectiveFiltration.extendedDegree_constantLift]
    exact ENNReal.zero_ne_top
  · intro s _
    have h := TranslationTorus.translated_cone_eq_frame_comb (r := 0) S ι hU hUI hξ hc
    rw [pascalShiftMatrix_zero] at h
    rw [ProjectiveFiltration.genericFiber_constantLift, pascalShiftMatrix_zero]
    exact h
  · rw [hUpZero, ProjectiveFiltration.local_pairing_zero_left, hdn, MetricCone.gram_zero_left4, neg_zero]
  · rw [hdn, ProjectiveFiltration.local_pairing_zero_left, hUpZero, MetricCone.gram_zero_left4, neg_zero]
  · rw [hUpZero, hdn]
    simp [ProjectiveFiltration.degree4, ProjectiveFiltration.extendedDegree_constantLift]

end ZetaTheory.ProjectiveLineShells.RankZeroSection
