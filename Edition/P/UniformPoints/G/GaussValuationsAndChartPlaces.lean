/- Reading edition
Defines Gauss valuations of coefficient polynomials, chart places and extended degrees,
and states the normalization, factorization and pigeonhole comparison inputs assembled
into a bounded vector comparison.
-/

import P.UniformPoints.Q.QuantitativeReductionFramework
import P.AdditionalResults.C.CurveHeightAndSpecializationInputs

set_option autoImplicit false
noncomputable section
namespace UniformPoints2
open MvPolynomial IntermediateField Set
open Filter hiding map
open UniformBounds2 (ForAllFieldExtensions ForAllAlgClosedCharZero ForAllFinGenExtensions IsValuationAdaptedBasis ht)
open SmoothHypersurfaces2.Vojta (HasComputableWitness)
open BoundContext (defectIdeal Over maxValuation2)
open ArithmeticBackground (IndexSet OneVariableFunctionField indexWeight)
open Fintype (card)
section cmFieldPropertiesProof
variable {k K ι ν τ τ' : Type} [Field k] [Field K] [Algebra k K] [Fintype ι]
def hNormSmul (O : ValuationSubring K) (F : MvPolynomial τ K) : O.ValueGroup := F.support.sup fun α => O.valuation (F.coeff α)
def PrimitiveOfCoeffDegree (δ : ℕ) (P : MvPolynomial τ (MvPolynomial ι k)) : Prop := (∀ q, (∀ α, q ∣ P.coeff α) → IsUnit q) ∧ (P.support.sup fun α => (P.coeff α).totalDegree) = δ
def hScale8 (y : ι → K) (P : MvPolynomial τ (MvPolynomial ι k)) : MvPolynomial τ K := map (aeval y : MvPolynomial ι k →ₐ[k] K).toRingHom P
def scalar_substitution (c : K) (R : MvPolynomial (Option τ) K) : MvPolynomial τ K := aeval (fun o : Option τ => o.elim (C c) X) R
def specializeParams4 (t : ν → k) (N : MvPolynomial (τ ⊕ ι ⊕ ν) k) : MvPolynomial τ (MvPolynomial ι k) := aeval (Sum.elim X (Sum.elim (C ∘ X) (C ∘ C ∘ t))) N
def hCompatLeft (v : IndexSet k K) (α : ν → K) (t : ν → k) : Prop := ∀ j, v.OrderGE (α j - algebraMap k K (t j)) 1
def CurveConnected (X : Set (ν → k)) (x x' : ν → k) : Prop := ∃ (E : Type) (_ : Field E) (_ : Algebra k E) (_ : OneVariableFunctionField k E) (α : ν → E) (v v' : IndexSet k E), hCompatLeft v α x ∧ hCompatLeft v' α x' ∧ ∀ w t, hCompatLeft w α t → t ∈ X
variable (k) (y : ι → K)
def isGaussPlace (O : ValuationSubring K) : Prop := Over k O ∧ ∀ (τ : Type) δ (P : MvPolynomial τ (MvPolynomial ι k)), PrimitiveOfCoeffDegree δ P → hNormSmul O (hScale8 y P) = ht y O ^ δ
def numeral (F : MvPolynomial τ K) : MvPolynomial τ (AlgebraicClosure K) := ∏ᶠ s : K →ₐ[adjoin k (range y)] AlgebraicClosure K, map s.toRingHom F
def ScaledPrimitiveForm (δ : ℕ) (F : MvPolynomial τ K) : Prop := ∃ c ≠ (0 : AlgebraicClosure K), ∃ P : MvPolynomial τ (MvPolynomial ι k), PrimitiveOfCoeffDegree δ P ∧ numeral k y F = C c * hScale8 (algebraMap K _ ∘ y) P
def Le (g : ℕ) (F : MvPolynomial τ K) (G : MvPolynomial τ' K) : Prop := ∃ φ ≠ (0 : K), ∀ O, isGaussPlace k y O → O.valuation φ * hNormSmul O F ≤ hNormSmul O G * ht y O ^ g
def isChartPlace (σ : Type) [Fintype σ] [DecidableEq σ] (O : ValuationSubring K) (b : ι) : Prop := y b ≠ 0 ∧ (∀ l, y l / y b ∈ O) ∧ ∃ (u : σ → K) (i : σ), IsValuationAdaptedBasis k O u i ∧ ∀ j ≠ i, u j ∈ range fun l => y l / y b
end cmFieldPropertiesProof
def ForAllTranscendenceBases (p : ∀ (k K ι τ : Type) [Field k] [Field K] [Algebra k K] [Fintype ι], (ι → K) → Prop) : Prop :=
  ForAllFinGenExtensions fun k K ι _ _ _ _ _ => IsAlgClosed k → Nonempty ι → ∀ (τ : Type) (y : ι → K), IsTranscendenceBasis k y → p k K ι τ y

def gaussLemmaStatement : Prop := ∀ (K τ : Type) [Field K] (O : ValuationSubring K) (F G : MvPolynomial τ K), hNormSmul O (F * G) = hNormSmul O F * hNormSmul O G
def degreeBoundFromValuations : Prop := ForAllFieldExtensions fun k K _ _ _ => ∀ (ι : Type) [Fintype ι] [Nonempty ι] (y : ι → K), AlgebraicIndependent k y → ∀ a ∈ adjoin k (range y), a ≠ 0 → ∀ δ δ' : ℕ,
  (∀ O, isGaussPlace k y O → O.valuation a * ht y O ^ δ' ≤ ht y O ^ δ) → ∃ p : MvPolynomial ι k, a = aeval y p ∧ p.totalDegree + δ' ≤ δ
def normCoeffsAndDegree : Prop := ForAllTranscendenceBases fun k K _ τ _ _ _ _ y => ∀ F : MvPolynomial τ K, (∀ α, (numeral k y F).coeff α ∈ adjoin k (range (algebraMap K (AlgebraicClosure K) ∘ y))) ∧ (F ≠ 0 ↔ ∃ δ, ScaledPrimitiveForm k y δ F)
def extendedDegreeCalculus : Prop := ForAllTranscendenceBases fun k K _ τ _ _ _ _ y => (∀ φ ≠ (0 : K), ScaledPrimitiveForm k y 0 (C φ : MvPolynomial τ K)) ∧ ∀ (F : MvPolynomial τ K) δ δ', ScaledPrimitiveForm k y δ F → (∀ G, ScaledPrimitiveForm k y δ' G → ScaledPrimitiveForm k y (δ + δ') (F * G)) ∧
  ∀ (τ' : Type) (G : MvPolynomial τ' K), ScaledPrimitiveForm k y δ' G → Le k y 0 F G → δ ≤ δ' ∧ Le k y (δ' - δ) G F
def CofiniteScaledPrimitiveBound : Prop := ForAllTranscendenceBases fun k K _ τ _ _ _ _ y => ∀ R : MvPolynomial (Option τ) K, (∀ c, scalar_substitution (algebraMap k K c) R ≠ 0) →
  ∃ (δ : ℕ) (B : MvPolynomial (Option τ) K), ScaledPrimitiveForm k y δ B ∧ (∀ c, Le k y 0 (scalar_substitution (algebraMap k K c) R) B) ∧ ∀ᶠ c in cofinite, ScaledPrimitiveForm k y δ (scalar_substitution (algebraMap k K c) R)
def fiberFactorization : Prop := PartialHomomorphisms.ForBoundedPolynomialFamilies fun k E _ _ _ ψ => ∀ (ν : Type) [Fintype ν], ∀ α ≠ (0 : ν → E), ∃ R : MvPolynomial (Option ν) k, ∀ c : k, ∃ (v : Fin (indexWeight k ψ) → IndexSet k E) (t : Fin (indexWeight k ψ) → ν → k),
  scalar_substitution c R = ∏ i, ∑ j, C (t i j) * X j ∧ range v = {w | w.OrderGE (ψ - algebraMap k E c) 1} ∧ ∀ i, t i ≠ 0 ∧ ∃ e : E, hCompatLeft (v i) (e • α) (t i)
def sharedChannelComparison : Prop := ForAllTranscendenceBases fun k K _ τ _ _ _ _ y => ∀ (ν : Type) [Fintype ν] (μ : ν → MvPolynomial τ K) (X : Set (ν → k)) δ x x', (∀ t ∈ X, ScaledPrimitiveForm k y δ (∑ j, t j • μ j)) → CurveConnected X x x' →
  ∃ g, ∀ J, Le k y g ((∑ j, x' j • μ j) ^ J) ((∑ j, x j • μ j) ^ J)

def heightNoetherNormalization : Prop := ForAllFieldExtensions fun k K _ _ _ => ∀ (ι : Type) [Fintype ι] (ξ : ι → K), ∃ n ≤ card ι, ∃ y : Fin n → K, AlgebraicIndependent k y ∧ (∀ i, y i ∈ UniformBounds2.toFamily2 k ξ) ∧
  (∀ O, Over k O → ht ξ O = ht y O) ∧ ∀ l, IsIntegral (Algebra.adjoin k (range y)) (ξ l)
def linearProjectionSpecialization : Prop := ForAllAlgClosedCharZero fun k _ => ∀ (K ι ν : Type) [Field K] [Algebra k K] [Fintype ι] [Fintype ν] (ξ : ν → K) (a : ι → ν → k), let y := fun i => ∑ j, a i j • ξ j; let X := {x : ν → k | defectIdeal k ξ ≤ defectIdeal k x}
  AlgebraicIndependent k y → (∀ l, IsIntegral (Algebra.adjoin k (range y)) (ξ l)) → ∀ x ∈ X, ∃ s ∈ X, (∀ i, ∑ j, a i j * s j = 0) ∧ (x = s ∨ CurveConnected X x s)
def boundedRepresentatives : Prop := HasComputableWitness fun σ B => ForAllAlgClosedCharZero fun k _ => ∀ N ≤ σ, ∀ X : Set (Fin N → k), UniformBounds2.GeneralPosition2.CutOutInWeight2 σ X → ∃ S : Set (Fin N → k), S.encard ≤ B ∧ ∀ x ∈ X, ∃ s ∈ S, x = s ∨ CurveConnected X x s
def PrimitiveLineCriterion : Prop := ForAllAlgClosedCharZero fun k _ => ∀ (ι τ : Type) [Fintype ι] δ (P : MvPolynomial τ (MvPolynomial ι k)), PrimitiveOfCoeffDegree δ P ↔ (∀ α, (P.coeff α).totalDegree ≤ δ) ∧ ∃ (p q : ι → k) (A : (τ →₀ ℕ) → Polynomial k),
  let r := fun α => aeval (fun i => Polynomial.C (p i) + Polynomial.C (q i) * Polynomial.X) (P.coeff α); (∃ α, (r α).coeff δ ≠ 0) ∧ (∀ α, (A α).natDegree ≤ δ) ∧ ∑ α ∈ P.support, A α * r α = 1
def primitiveSpecializationsDefinable : Prop := HasComputableWitness fun σ B => ForAllAlgClosedCharZero fun k _ => ∀ (τ ι ν : Type) [Fintype τ] [Fintype ι] [Fintype ν] (N : MvPolynomial (τ ⊕ ι ⊕ ν) k), card τ + card ι + card ν ≤ σ → N.totalDegree ≤ σ → ∀ δ,
  ∃ M ≤ B, ∃ (X : Set (Fin M → k)) (e : ν ↪ Fin M), UniformBounds2.GeneralPosition2.CutOutInWeight2 B X ∧ (· ∘ e) '' X = {t | ∃ c ≠ (0 : MvPolynomial ι k), ∃ P : MvPolynomial τ (MvPolynomial ι k), PrimitiveOfCoeffDegree δ P ∧ specializeParams4 t N = C c * P}
def normFormDegreeBound : Prop := ForAllTranscendenceBases fun k K ι τ _ _ _ _ y => ∀ (ν : Type) [Fintype ν] (μ : ν → MvPolynomial τ K) (c : ℕ), (∀ j, (μ j).totalDegree ≤ 1 ∧ ∀ O, Over k O → hNormSmul O (μ j) ≤ ht y O ^ c) →
  ∃ N : MvPolynomial (τ ⊕ ι ⊕ ν) k, N.totalDegree ≤ (c + 2) * Module.finrank (adjoin k (range y)) K ∧ ∀ t, numeral k y (∑ j, t j • μ j) = hScale8 (algebraMap K _ ∘ y) (specializeParams4 t N)
def chartPlacesAreGauss : Prop := ForAllFinGenExtensions fun k K σ _ _ _ _ _ => ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (x : ι → K) (y : κ → K), 1 ∈ range x → IsTranscendenceBasis k y → (∀ O, Over k O → ht x O = ht y O) →
  ∀ O b, isChartPlace k x σ O b → isGaussPlace k y O
def boundedVectorComparison : Prop := HasComputableWitness fun s B => ForAllFinGenExtensions fun k K σ _ _ _ _ _ => IsAlgClosed k → ∀ M ≤ s, ∀ x : Fin M → K, 1 ∈ range x → adjoin k (range x) = ⊤ → BoundedAlgebraicRelations2 k s x → ∀ U : Fin (B + 1) → Fin s → K,
  (∀ i, U i ≠ 0 ∧ ∀ l, U i l ∈ UniformBounds2.toFamily2 k x ^ s) → ∃ i j, i < j ∧ ∃ g, ∀ J, ∃ φ ≠ (0 : K), ∀ O b, isChartPlace k x σ O b → O.valuation φ * maxValuation2 O (U j) ^ J ≤ maxValuation2 O (U i) ^ J * ht x O ^ g
def vectorComparisonFromInputs : Prop := heightNoetherNormalization → normFormDegreeBound → primitiveSpecializationsDefinable → boundedRepresentatives → sharedChannelComparison → chartPlacesAreGauss → boundedVectorComparison
end UniformPoints2
