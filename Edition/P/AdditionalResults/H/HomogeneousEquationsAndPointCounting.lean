/- Reading edition
Defines bounded homogeneous descriptions and a conditional point counting estimate, then
proves closedness and controls the degree increase from imposing coordinate ratios.
-/

import P.AdditionalResults.T.TowerBoundReductionHypotheses

set_option autoImplicit false
noncomputable section
namespace GrowthBounds
open Siegel2 MvPolynomial
structure IsTrivialOn : Prop where
  hLTwo : Siegel2.GramDeterminantBounds
  polyPerturbation : Siegel2.SpecialLieStructure
  domain_spec : Siegel2.SubvarietyBasicProperties
  hStabilizer : Siegel2.BlockLieProducts
  hRouting2 : Siegel2.LieDomainTransportByIsomorphism
  torsion_criterion : Siegel2.TorsionCriterion
  hBounded22 : Siegel2.QuadraticProjectionBound
  hSecondAux2 : Siegel2.SecondAuxIndex
  equicontinuity : Siegel2.FrobeniusGradingExists
  hField2 : Siegel2.F.LevelThreeSpecialSetSpec
  hAdjointPairs : Siegel2.F.AdjointPairs
  hAnticommutators : Siegel2.F.OperatorAnticommutators
  hBinaryInput : Siegel2.F.ProductExpansionNormBounds
  hFieldInput : Siegel2.F.ModelDimensionFormula
  hNSucc : Siegel2.F.hNPos4
  binaryTag : Siegel2.F.BinaryPolynomial2
  hDyadicTheta : Siegel2.F.hErrorNonneg2
  hRateBound2 : Siegel2.F.hRate2
  fieldTag : Siegel2.F.domainAutomorphismProperties
  hFieldTower : Siegel2.F.GaloisTransitivity
  bounded8 : Siegel2.DefiningMatrixHeightBound
  reduction_spec : Siegel2.LevelThreeSpecialSetDescription
  count_bound4 : Siegel2.hMulLe17
  transfer_spec : Siegel2.hBetaLe5
  dimEq2 : Siegel2.ModularClosedIffThetaClosedSaturated
  hSiegelLift : Siegel2.ThetaSpecialSetSpecification

variable {A κ : Type} (X : Set A) (θ : A → κ → ℂ)

def IsCutOutByHomogeneousEquations (K : Set ℂ) (δ : ℕ) (V : Set A) : Prop :=
  ∃ 𝒢 : Set (MvPolynomial κ ℂ), (∀ P ∈ 𝒢, CoordDual K δ P) ∧ V = {τ ∈ X | ∀ P ∈ 𝒢, eval (θ τ) P = 0}
def HasExceptionalPointCountBound (sp : A → Set A) (KernelTestBounds : Set A → ℕ → Prop) (δ n C : ℕ) : Prop := ∀ V, IsCutOutByHomogeneousEquations X θ Set.univ δ V →
  ∀ (r T : ℕ) (S : Finset A), 1 ≤ T → (∀ p ∈ S, p ∈ V ∧ F.dim X (F.coordForm θ) (sp p) = r ∧ ∃ N ≤ T, KernelTestBounds (sp p) N) →
  (∀ p ∈ S, ∀ q ∈ S, NonzeroScalarProportional (θ p) (θ q) → p = q) → (∀ p ∈ S, ¬ F.IsOptimalAt X θ sp V p) → S.card ^ n ≤ C ^ n * T

variable {X θ}
theorem IsCutOutByHomogeneousEquations.closure_subset2 {K K' : Set ℂ} {δ : ℕ} {V : Set A} (h : IsCutOutByHomogeneousEquations X θ K δ V) (hK : K ⊆ K') :
    F.Closed2 X (F.formsOver θ K') V := by
  obtain ⟨𝒢, h1, rfl⟩ := h
  refine ⟨(fun P τ => eval (θ τ) P) '' 𝒢, ?_, by simp⟩
  rintro _ ⟨P, hP, rfl⟩
  obtain ⟨⟨k, -, hk⟩, hc⟩ := h1 P hP
  exact ⟨k, P, hk, fun m => hK (hc m), rfl⟩

theorem IsCutOutByHomogeneousEquations.inter_linear_conditions {K : Set ℂ} {δ : ℕ} {V : Set A} (h : IsCutOutByHomogeneousEquations X θ K δ V) (E : Subfield ℂ) (hK : K ⊆ E) (c₀ : κ) {w : ℕ}
    (j : Fin w → κ) (t : Fin w → ℂ) (ht : ∀ i, t i ∈ E) : IsCutOutByHomogeneousEquations X θ E (δ + 1) {τ ∈ V | ∀ i, θ τ (j i) = t i * θ τ c₀} := by
  classical
  obtain ⟨𝒢, h1, rfl⟩ := h
  refine ⟨𝒢 ∪ Set.range fun i => MvPolynomial.X (j i) - C (t i) * MvPolynomial.X c₀, ?_, ?_⟩
  · rintro P (hP | ⟨i, rfl⟩)
    · obtain ⟨⟨k, hk, hk'⟩, hc⟩ := h1 P hP
      exact ⟨⟨k, by omega, hk'⟩, fun m => hK (hc m)⟩
    · refine ⟨⟨1, by omega, (isHomogeneous_X ℂ _).sub (isHomogeneous_C_mul_X _ _)⟩, fun m => ?_⟩
      rw [coeff_sub, coeff_C_mul, coeff_X, coeff_X]
      refine E.sub_mem ?_ (E.mul_mem (ht i) ?_) <;> split_ifs
      all_goals first | exact E.one_mem | exact E.zero_mem
  · ext τ
    simp [or_imp, forall_and, sub_eq_zero, and_assoc]

end GrowthBounds
