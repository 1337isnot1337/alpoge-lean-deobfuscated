/- Reading edition
Shows a property holding at all non-identity units holds cofinitely on the projective
line, and applies it to sections satisfying the specification.
-/

module

public import P.Zeta.B.BoundedTranslateCoverProof
public import P.Zeta.B.BoundedTranslateCoverEntry
public import P.Zeta.T.TranslatedFrameCombProperties
public import P.Zeta.L.ListSumsOfRestrictedTables
import P.PrimeCoordinates.D.DigitReductionAndAdaptedBases
import P.CoordinateModels.R.RestrictedCoordinateForms
import P.Auxiliary.M.MetricConeGramBasics

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZetaTheory.ProjectiveLineShells.SectionConstruction2
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.CoordinateModels MetricCone AuxiliaryTheory.LocalModels Matrix ZetaTheory.WittFrameConstruction ZetaTheory.ProjectiveLineShells

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResidueClosureModel p} [W.IsDense] {D : WeightedSupportSystem W} (S : Scheme2 D)
  {U : Set ℝ} {lam : ℝ≥0} {m r : ℕ} (ι : ℕ ↪ ℕ) {Ω : FiniteRankModel.{0} (PrimeFieldClosure p)} {X : TorusOrbits m Ω (logInner p (indicatorWeight U) (indicatorWeight U))}
  {φ : Ω.toSubmoduleModel.Hom W.M.toSubmoduleModel} (hφ : FiniteRankModel.PreservesDim φ) {ξ : WittMatrixFiltrationFamily W (m + 1)} {c : Fin (r + 1) → ℕ → ℝ≥0}

theorem nondegenerate_appended : Uniform2 fun ω (α : Fin (r + 1)) => basisCoordForms (p := p) (m := m) ι r α ω := by
  have h := coord_forms_nondegenerate (ι := ι) (1 : LinearGroup p m) (r + 1)
  have e : (fun ω (l : Fin (r + 1)) => coordForm ι (PrimeCoordinates.survives (1 : LinearGroup p m) l) ω) =
      fun ω α => basisCoordForms (p := p) (m := m) ι r α ω := by
    funext ω l
    simp only [basisCoordForms]
    rw [NatPrimes.unit_generator_basis_vector]
  rwa [e] at h

omit [NeZero p] in
theorem eventually_cofinite_of_units_ne_one {P : OnePoint (PrimeFieldClosure p) → Prop}
    (h : ∀ s : (PrimeFieldClosure p)ˣ, (s : PrimeFieldClosure p) ≠ 1 → P ((s : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p))) : ∀ᶠ s in Filter.cofinite, P s := by
  rw [Filter.eventually_cofinite]
  refine (Set.toFinite ({OnePoint.infty, ((0 : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p)), ((1 : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p))} :
    Set (OnePoint (PrimeFieldClosure p)))).subset ?_
  intro s hs
  induction s using OnePoint.rec with
  | infty => simp
  | coe t =>
    by_cases h0 : t = 0
    · simp [h0]
    by_cases h1 : t = 1
    · simp [h1]
    exact absurd (h (Units.mk0 t h0) h1) hs

theorem section_fibre_eventually (hU : IsOpen U) (hUI : U ⊆ admissibleWindow p) (ok : withinBounds p (indicatorWeight U) lam) (hξ : IsLawfulSchemeCombination S U lam m ξ)
    (hX : ∀ N, isTame N → FiniteRankModel.mapFiltration φ (hφ Unit) (X.ζ N) = S.extendedRep (indicatorWeight U) lam ι N) (hc : IsTruncatedAntitone (m + 1) c)
    {η : FrobeniusProjectiveFiltration p W.M} (hη : SectionSpec S ι hφ (X := X) (U := U) ξ c η) :
    (∀ y, IsTruncatedAntitone (m + 1) y → isGapBounded p (indicatorWeight U) (windowProfileFamily2 y U) →
      tableGram p (m + 1) (windowProfileFamily2 y U) (windowProfileFamily2 c U) ≤
        ProjectiveFiltration.localPairing ((0 : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p)) (finiteShellPoint S (m + 1) (windowProfileFamily2 y U) (fun ω α => basisCoordForms (m := m) ι r α ω) 0) η) ∧
    (isGapBounded p (indicatorWeight U) (windowProfileFamily2 c U) →
      η.eval2 ((0 : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p)) = finiteShellPoint S (m + 1) (windowProfileFamily2 c U) (fun ω α => basisCoordForms (m := m) ι r α ω) 0) ∧
    norm2 η ^ 2 = tableGram p (m + 1) (windowProfileFamily2 c U) (windowProfileFamily2 c U) ∧
    (∀ s, Invariant2 (fun (ω : SampleDomain) (α : Fin (r + 1)) => basisCoordForms (p := p) (m := m) ι r α ω) (η.eval2 s)) ∧
    (∀ u : W.M.F, FixedByFiniteCoordStabilizer u → 0 ≤ pairing2 (ProjectiveFiltration.constantLift _ u) η) ∧
    ∀ B : SignedDigitExpansion, -hCellDim p (m + 1) (windowProfileFamily2 c U) ≤ pairing2 (ProjectiveFiltration.constantLift _ (B.neg2 W)) η := by
  classical
  have hIndetNondeg : Uniform2 fun ω (α : Fin (r + 1)) => basisCoordForms (p := p) (m := m) ι r α ω := nondegenerate_appended ι
  haveI : Infinite (OnePoint (PrimeFieldClosure p)) := Infinite.of_injective _ OnePoint.coe_injective
  have hcon := BoundedTranslateCover.of_admissible_frame_combination S ι hφ hU hUI ok hξ hX hc hη
  have hNormSq : norm2 η ^ 2 = tableGram p (m + 1) (windowProfileFamily2 c U) (windowProfileFamily2 c U) := by
    obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset ({0, 1} : Finset (PrimeFieldClosure p))
    have h0 : t ≠ 0 := fun h => ht (by simp [h])
    have h1 : t ≠ 1 := fun h => ht (by simp [h])
    have hf := hη.fib (Units.mk0 t h0) h1
    simp only [Units.val_mk0] at hf
    rw [← ProjectiveFiltration.normFromZero_genericFiber η ((t : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p)), ← inner_self, hf]
    exact gram_translated_frame_comb S hU hUI ok hξ hc hc hIndetNondeg _
  have hT : IsDecreasingTable (m + 1) (windowProfileFamily2 c U) := RenamingEquivariance.isDecreasingTable_restrict hc hU.measurableSet hUI
  refine ⟨hcon, fun hg => ?_, hNormSq, BoundedTranslateCover.perm_apply_eq_of_fixes_torsion S ι hφ hU hUI ok hξ hX hc hη, fun u hu => ?_, fun B => ?_⟩
  · have h := hcon c hc hg
    have h2 := ProjectiveFiltration.local_pairing_le_fiber_gram η ((0 : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p))
      (finiteShellPoint S (m + 1) (windowProfileFamily2 c U) (fun ω α => basisCoordForms (m := m) ι r α ω) 0)
    have hNormSqEq : norm2 (finiteShellPoint S (m + 1) (windowProfileFamily2 c U) (fun ω α => basisCoordForms (m := m) ι r α ω) 0) ^ 2 =
        tableGram p (m + 1) (windowProfileFamily2 c U) (windowProfileFamily2 c U) := by
      rw [← inner_self]
      exact gram_nodeShellPoint_same S hT hT hIndetNondeg (some 0)
    have hf : norm2 (η.eval2 ((0 : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p))) ^ 2 = tableGram p (m + 1) (windowProfileFamily2 c U) (windowProfileFamily2 c U) := by
      rw [ProjectiveFiltration.normFromZero_genericFiber]
      exact hNormSq
    apply MetricCone.MetricCone2.eq_of_norm_le_and_sq_le_gram
    rw [hf, hNormSqEq, inner_comm]
    linarith
  · refine ge_of_tendsto (ProjectiveFiltration.tendsto_gram_genericFiber (ProjectiveFiltration.constantLift _ u) η) (eventually_cofinite_of_units_ne_one fun s hs => ?_)
    rw [ProjectiveFiltration.genericFiber_constantLift, hη.fib s hs, inner_comm]
    exact gram_nonneg_of_fixed S hU hUI ok hξ hc hIndetNondeg _ hu
  · refine ge_of_tendsto (ProjectiveFiltration.tendsto_gram_genericFiber (ProjectiveFiltration.constantLift _ (B.neg2 W)) η) (eventually_cofinite_of_units_ne_one fun s hs => ?_)
    rw [ProjectiveFiltration.genericFiber_constantLift, hη.fib s hs, inner_comm]
    exact gram_neg_lower_bound S hU hUI ok hξ hc hIndetNondeg _ B

end ZetaTheory.ProjectiveLineShells.SectionConstruction2
