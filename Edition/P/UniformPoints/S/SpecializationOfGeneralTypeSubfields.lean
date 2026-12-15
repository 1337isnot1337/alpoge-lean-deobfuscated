/- Reading edition
Proves or states degree bounds for polynomial maps, component counts, minimal relation
degrees, bounded rational transcendence bases, and specialization and uniqueness of
general type subfields in families.
-/

import P.UniformPoints.G.GaussValuationsAndChartPlaces
import P.UniformPoints.D.DeterminantControlledRatioFields
import P.UniformPoints.G.GeneralTypeFieldCountingBounds
import P.AdditionalResults.S.SubfieldDescentAndFinitenessPipeline

set_option autoImplicit false
noncomputable section
namespace UniformPoints2.S
open MvPolynomial IntermediateField Set GT Module
open UniformBounds2 (ForAllAlgClosedCharZero ForAllFieldExtensions ForAllBaseChangeEmbeddings FinitelyGeneratedExtension GridBoundary)
open UniformBounds2.GeneralPosition2 (CutOutInWeight2)
open BoundContext (defectIdeal)
open Fintype (card)
def polynomialMapDegreeBound : Prop := ForAllFieldExtensions fun k K _ _ _ => ∀ (ι : Type) [Fintype ι] (x : ι → K) (g : ι → MvPolynomial ι k) δ, adjoin k (range x) = ⊤ → (∀ i, (g i).totalDegree ≤ δ) →
  (AlgebraicIndependent k fun i => aeval x (g i)) → finrank (adjoin k (range fun i => aeval x (g i))) K ≤ (δ + 1) ^ card ι
def BezoutIsolatedPoints : Prop := ForAllAlgClosedCharZero fun k _ => ∀ (ι : Type) [Fintype ι] δ (T : Set (MvPolynomial ι k)), (∀ A ∈ T, A.totalDegree ≤ δ) → let X := {x : ι → k | ∀ A ∈ T, eval x A = 0}
  {x ∈ X | ∃ q, eval x q ≠ 0 ∧ ∀ x' ∈ X, eval x' q ≠ 0 → x' = x}.encard ≤ ((δ + 1) ^ card ι : ℕ)
def componentCountBound : Prop := ForAllAlgClosedCharZero fun k _ => ∀ (ι : Type) [Fintype ι] δ (T : Set (MvPolynomial ι k)), (∀ A ∈ T, A.totalDegree ≤ δ) → ∃ 𝒵 : Set (Set (ι → k)), 𝒵.encard ≤ ((2 * δ + 4) ^ card ι : ℕ) ∧
  ⋃₀ 𝒵 = {x | ∀ A ∈ T, eval x A = 0} ∧ ∀ Z ∈ 𝒵, Coordinates4.Irred2 univ Z
def ForAllCutOutTuples (p : ∀ (k L : Type) [Field k] [Field L] [Algebra k L] (N : ℕ), ℕ → (Fin N → L) → Prop) : Prop := ForAllAlgClosedCharZero fun k _ => ∀ (L : Type) [Field L] [Algebra k L] N δ (X : Set (Fin N → k)) (ξ : Fin N → L),
  CutOutInWeight2 δ X → (∀ P, aeval ξ P = 0 ↔ ∀ x ∈ X, eval x P = 0) → adjoin k (range ξ) = ⊤ → p k L N δ ξ
def lastGeneratorDegree (k : Type) {L σ : Type} [Field k] [Field L] [Algebra k L] (w : Option σ → L) : ℕ := (minpoly (adjoin k (range (w ∘ some))) (w none)).natDegree
def minimalRelationDegreeBound : Prop := ForAllCutOutTuples fun k _ _ _ _ N δ ξ => ∀ c ≥ δ, ∀ (σ : Type) [Fintype σ] (a : Option σ → MvPolynomial (Fin N) k) (b : MvPolynomial (Fin N) k), let w := fun o => aeval ξ (a o) / aeval ξ b
  (∀ o, (a o).totalDegree ≤ c) → b.totalDegree ≤ c → AlgebraicIndependent k (w ∘ some) → ¬ AlgebraicIndependent k w →
    ∃ R, defectIdeal k w = Ideal.span {R} ∧ R.degreeOf none = lastGeneratorDegree k w ∧ R.totalDegree ≤ (N + 1) * (c + 2) ^ N
def boundedRationalTranscendenceBasis : Prop := CertificateWiring.generalTypeRatiosGenerate → ForAllCutOutTuples fun k L _ _ _ N δ ξ => ∀ (W : Type) [Field W] [Algebra k W], GeneralType2 k W → Nonempty (W →ₐ[k] L) → ∃ d ≤ N, ∃ w : Option (Fin d) → W,
  IsTranscendenceBasis k (w ∘ some) ∧ adjoin k (range w) = ⊤ ∧ ∀ j : W →ₐ[k] L, ∃ (a : Option (Fin d) → MvPolynomial (Fin N) k) (b : MvPolynomial (Fin N) k),
    (∀ o, (a o).totalDegree ≤ (δ + 2) ^ 2 ^ (N + 16)) ∧ b.totalDegree ≤ (δ + 2) ^ 2 ^ (N + 16) ∧ aeval ξ b ≠ 0 ∧ ∀ o, j (w o) = aeval ξ (a o) / aeval ξ b
def mem_roots_map_of_eval_eq_zero {k L ρ σ : Type} [Field k] [Field L] [Algebra k L] [Fintype ρ] (β : ρ → L) (c : Option σ → ρ → k) (o : σ) : L := (∑ l, c (some o) l • β l) / ∑ l, c none l • β l
def generalTypeSpecializes : Prop := ForAllBaseChangeEmbeddings fun k F L K _ _ _ _ _ _ _ _ j => IsAlgClosed k → FinitelyGeneratedExtension k K → GridBoundary F j → ∀ (π ρ σ : Type) [Fintype π] [Fintype ρ] [Fintype σ] (β : ρ → K) (i : Option (Option σ) → ρ → π) (p : π → k) (η : π → F),
  let w := mem_roots_map_of_eval_eq_zero β fun o l => p (i o l); let w' : Option σ → L := mem_roots_map_of_eval_eq_zero (j ∘ β) fun o l => η (i o l); adjoin k (range η) = ⊤ → defectIdeal k η ≤ defectIdeal k p → ∑ l, p (i none l) • β l ≠ 0 → AlgebraicIndependent k (w ∘ some) → ¬ AlgebraicIndependent F w' → lastGeneratorDegree F w' ≤ lastGeneratorDegree k w →
    GeneralType2 k (adjoin k (range w)) → GeneralType2 F (adjoin F (range w'))
def generalTypeFiberUnique : Prop := ForAllAlgClosedCharZero fun k _ => ∀ (L π ρ σ : Type) [Field L] [Algebra k L] [Fintype π] [Fintype ρ] [Fintype σ] (β : ρ → L) (i : Option (Option σ) → ρ → π) (R : MvPolynomial (Option σ) (MvPolynomial π k))
  (Z : Set (π → k)), let w := fun p : π → k => mem_roots_map_of_eval_eq_zero β fun o l => p (i o l); FinitelyGeneratedExtension k L → Coordinates4.Irred2 univ Z → (∀ p ∈ Z, ∑ l, p (i none l) • β l ≠ 0 → aeval (w p) (map (eval p) R) = 0) →
    ((fun p => adjoin k (range (w p))) '' {p ∈ Z | ∑ l, p (i none l) • β l ≠ 0 ∧ map (eval p) R ≠ 0 ∧ AlgebraicIndependent k (w p ∘ some) ∧ R.degreeOf none ≤ lastGeneratorDegree k (w p) ∧
      GeneralType2 k (adjoin k (range (w p)))}).Subsingleton
def GeneralTypeSubfieldCount : Prop := CertificateWiring.generalTypeRatiosGenerate → ForAllCutOutTuples fun k L _ _ _ N δ _ => {W : IntermediateField k L | GeneralType2 k W}.encard ≤ (2 ^ (δ + 2) ^ 2 ^ (2 * N + 24) : ℕ)
def TM : Prop := CertificateWiring.generalTypeRatiosGenerate → UniformBounds2.FiniteGeneralTypeEmbeddings → GeneralTypeSubfieldCount → CertificateWiring.GeneralTypeBoundsOfAffinePresentation
def restrictTo : Prop := CertificateWiring.generalTypeRatiosGenerate → CertificateWiring.GeneralTypeBoundsOfAffinePresentation → CertificateWiring.FieldCountFromSectionGrowth
end UniformPoints2.S
