/- Reading edition
Shows the indeterminate values are nondegenerate and constructs, for each node and
truncated profile, a shell filtration whose pairwise gram values match the table gram
formula.
-/

module
public import P.Zeta.S.ShellFiltrationPredicate
public import P.Zeta.T.TranslationSectionSpecification
public import P.Zeta.R.RankZeroSectionExistence
public import P.Zeta.C.CofiniteFibreAgreementForSections
public import P.Zeta.S.SectionBoundsFromIndexRamp
public import P.Zeta.G.GenericFibreIdentificationOfSections
public import P.Zeta.T.TranslationEquivarianceOfSections
public import P.Zeta.S.SectionComparisonAcrossTables
public import P.Zeta.R.RenamingEquivarianceOfSections
public import P.Zeta.T.TriangularChangeOfDigitCoordinates
public import P.Zeta.A.AdmissibleFrameCombinationExistence
public import P.CoordinateModels.E.ExtendedRepresentationModels
public import P.PrimeCoordinates.T.TaggedLimitSymmetrySplitting
public import P.PrimeCoordinates.D.DigitReductionAndAdaptedBases

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZetaTheory.ProjectiveLineShells
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.CoordinateModels MetricCone AuxiliaryTheory.LocalModels ZetaTheory.WittFrameConstruction

variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} [W.IsDense] {D : WeightedSupportSystem W} (S : Scheme2 D) {n r : ℕ}

namespace ShellExistence

omit [W.IsDense] in
theorem nondegenerate_appended (ι : ℕ ↪ ℕ) (m r : ℕ) :
    Uniform2 (fun ω (α : Fin (r + 1)) => basisCoordForms (p := p) (m := m) ι r α ω) := by
  have h := coord_forms_nondegenerate (p := p) (ι := ι) (1 : LinearGroup p m) (r + 1)
  have e : (fun ω (l : Fin (r + 1)) => coordForm ι (PrimeCoordinates.survives (1 : LinearGroup p m) l) ω) =
      fun ω α => basisCoordForms (p := p) (m := m) ι r α ω := by
    funext ω l
    simp only [basisCoordForms]
    rw [NatPrimes.unit_generator_basis_vector]
  rwa [e] at h

theorem shell_of_torus_model [NeZero p] {U : Set ℝ} (hU : IsOpen U) (hUI : U ⊆ admissibleWindow p) {lam : ℝ≥0} (ok : withinBounds p (indicatorWeight U) lam)
    {m : ℕ} (ι : ℕ ↪ ℕ) {Ω : FiniteRankModel.{0} (PrimeFieldClosure p)} {X : TorusOrbits m Ω (logInner p (indicatorWeight U) (indicatorWeight U))}
    {φ : Ω.toSubmoduleModel.Hom W.M.toSubmoduleModel} (hφ : FiniteRankModel.PreservesDim φ) {ξ : WittMatrixFiltrationFamily W (m + 1)} (hξ : IsLawfulSchemeCombination S U lam m ξ)
    (hX : ∀ N, isTame N → FiniteRankModel.mapFiltration φ (hφ Unit) (X.ζ N) = S.extendedRep (indicatorWeight U) lam ι N)
    {c : Fin (r + 1) → ℕ → ℝ≥0} (hc : IsTruncatedAntitone (m + 1) c) {η : FrobeniusProjectiveFiltration p W.M}
    (hη : SectionConstruction2.SectionSpec S ι hφ (X := X) (U := U) ξ c η) :
    IsShellFiltration S (m + 1) U (fun ω α => basisCoordForms (m := m) ι r α ω) 0 c η := by
  obtain ⟨hcon, hCompat, hBoundAux, hfix, hpos, hneg⟩ := SectionConstruction2.section_fibre_eventually S ι hφ hU hUI ok hξ hX hc hη
  have hinf := SectionConstruction2.section_bound_from_index_ramp S ι hφ hU hUI ok hξ hX hc hη
  have hConeSpec := SectionConstruction2.section_generic_fiber_eq S ι hφ hU hUI ok hξ hX hc hη
  have h0 : IntegralProjectivePoint.point2 p (some (0 : ℤ)) = ((0 : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p)) := by
    simp [IntegralProjectivePoint.point2, IntegralProjectivePoint.weightLevelSet, embed2]
  refine ⟨hη.hasFiniteDegree, hfix, hpos, hneg, hBoundAux, fun y hy hg => ?_, fun hg => ?_, fun hf => (hinf hf).1,
    fun hf => (hinf hf).2.1, fun hf => (hinf hf).2.2.1, fun hf => (hinf hf).2.2.2, fun hi => (hConeSpec hi).1,
    fun hi => (hConeSpec hi).2⟩
  · rw [h0]
    exact hcon y hy hg
  · rw [h0]
    exact hCompat hg

end ShellExistence

theorem exists_projective_family_preserving_gram (hW : ZeroEstimates.StandardWindowConventions) {U : Set ℝ} (hU : IsOpen U) (hUI : U ⊆ admissibleWindow p) {lam : ℝ≥0}
    (ok : withinBounds p (indicatorWeight U) lam) {Z : SampleDomain → Fin (r + 1) → ZMod (p ^ n)} (hDataZ : Uniform2 Z) (hn : 1 ≤ n) :
    ∃ η : ℤ → (Fin (r + 1) → ℕ → ℝ≥0) → FrobeniusProjectiveFiltration p W.M,
      (∀ v₀ c, IsTruncatedAntitone n c → IsShellFiltration S n U Z v₀ c (η v₀ c)) ∧
      ∀ v₀ c shift7 c', IsTruncatedAntitone n c → IsTruncatedAntitone n c' → isInterlaced p (windowProfileFamily2 c' U) →
        pairing2 (η v₀ c) (η shift7 c') = tableGram p n (windowProfileFamily2 c U) (windowProfileFamily2 c' U) := by
  classical
  haveI : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  obtain ⟨ι⟩ : Nonempty (ℕ ↪ ℕ) := ⟨Function.Embedding.refl ℕ⟩
  obtain ⟨Ω, X, φ, hφ, hX⟩ := S.exists_equivariant_realization hU hUI ok m ι
  obtain ⟨ξ, hξ⟩ := ZetaTheory.WittFrameConstruction.exists_admissible_frame_combination p W D S U lam m hU hUI ok
  have hN : ∀ c : Fin (r + 1) → ℕ → ℝ≥0, ∃ η : FrobeniusProjectiveFiltration p W.M,
      IsTruncatedAntitone (m + 1) c → SectionConstruction2.SectionSpec S ι hφ (X := X) (U := U) ξ c η := by
    intro c
    by_cases hc : IsTruncatedAntitone (m + 1) c
    · rcases Nat.eq_zero_or_pos r with rfl | hr
      · obtain ⟨η, h⟩ := RankZeroSection.exists_section_rank_zero S ι hφ hU hUI ok hξ hX hc
        exact ⟨η, fun _ => h⟩
      · obtain ⟨η, h⟩ := SectionConstruction2.exists_section_spec S ι hφ hr hU hUI ok hξ hX hc
        exact ⟨η, fun _ => h⟩
    · exact ⟨ProjectiveFiltration.constantLift _ 0, fun h => absurd h hc⟩
  choose errorTerm9 hEtaNonneg using hN
  have hL := ShellExistence.nondegenerate_appended (p := p) ι m r
  have hG : ∀ v₀ : ℤ, ∃ g : RenamingGroup, rename2 g (fun ω α => basisCoordForms (m := m) ι r α ω) =
      fun ω => binomialMatrix (v₀ : ZMod (p ^ (m + 1))) (Z ω) :=
    fun v₀ => PrimeCoordinates.DigitPartitions.exists_renaming_of_fiberCount_eq hL (Rational2.nondegenerate_binomialMatrix_map hDataZ _)
  choose g hg using hG
  refine ⟨fun v₀ c => ProjectiveFiltration.changeCoordinates (SectionConstruction2.translationMatrix (-(v₀ : PrimeFieldClosure p)))
      (ProjectiveFiltration.hom (W.act.hom (g v₀)) (W.hActDim (g v₀) Unit) (errorTerm9 c)), fun v₀ c hc => ?_,
    fun v₀ c shift7 c' hc hc' hi => ?_⟩
  · exact SectionConstruction2.section_data_translate S hW hU hUI hDataZ hc
      (SectionConstruction2.section_data_rename S hU.measurableSet hUI hL (hg v₀) hc (ShellExistence.shell_of_torus_model S hU hUI ok ι hφ hξ hX hc (hEtaNonneg c hc)))
  · exact SectionConstruction2.section_comparison_of_tables S ι hφ hU hUI ok hξ hX hc hc' hi (hEtaNonneg c hc) (hEtaNonneg c' hc') hDataZ (hg v₀) (hg shift7)

end ZetaTheory.ProjectiveLineShells
