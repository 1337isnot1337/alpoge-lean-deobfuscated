/- Reading edition
Defines monomial dominance, bounded term models, small-height charts and Lie domain
conditions, and chains them to reduce general type subfields in powers to Lie envelope
statements.
-/

import P.UniformPoints.U.UniformFieldBoundStatements
import P.UniformPoints.D.DeterminantControlledRatioFields
import P.UniformPoints.G.GeneralTypeSubfieldAfterPowers
import P.AdditionalResults.C.CartierReductionChains

set_option autoImplicit false
noncomputable section
namespace UniformPoints2.V
open IntermediateField GT BoundContext Submodule Set Filter Module
open UniformBounds2 hiding consistentBlockSum
open UniformPoints2.W (Db ackIterate)
open DerivationHeights.Frame2 (primesAtTop upperThreshold residueImage2 Corresponds)
open DerivationHeights.ModPReduction (ValuationFamily IntegralChangeOfBasis)
open Fintype (card)
open Coordinates4 (Qbar)
def HasUniformBound (d : ℕ) (p : ℕ → ℕ → Prop) : Prop := ∃ C : ℕ → ℕ, (∀ s, C s ≤ ackIterate 6 (100 ^ d) s) ∧ ∀ s, p s (C s)
abbrev subst_computed_inputs {τ α : Type} [Fintype τ] (t : τ → α) : Fin (card τ) → α := t ∘ (Fintype.equivFin τ).symm
section
variable {Ω R τ κ : Type} [Field Ω] [Field R] [Algebra Qbar Ω] [Algebra Ω R] [Algebra Qbar R] [Fintype τ] [DecidableEq τ] [Fintype κ] [DecidableEq κ] (W : ValuationFamily Qbar) (t : τ → Ω) (y : κ → R) (D : κ → Derivation Ω R R)
def ResidueIndependenceConditions (s m : ℕ) (F : ℕ → Set R) : Prop := (∀ p, ∀ g ∈ F p, g ∈ inWidth D m ∧ g ∈ W R p) ∧ ∀ (I : Type) [Fintype I] [DecidableEq I], ForAllIndependentEmbeddings Qbar Ω R I fun L _ _ _ _ ι => ∃ M : Submodule Qbar L, M.FG ∧
  (∀ g ∈ M, Good Qbar t y ι m ((card τ + 1) * m) (subst_computed_inputs t) g ∧ g ∈ ∏ i, (inWidth D m).map (ι i).toLinearMap) ∧ ∀ᶠ p in primesAtTop, p % s = 1 → ReductionSpanGenerated W ι p (F p) M
end
def boundedTermModelOfMultiplier : Prop := ForAllDerivationBases fun Ω R _ _ _ _ _ _ y D => ∀ (ι : Type) [Fintype ι] (z : ι → R), ∀ l > 0, ∀ g ≠ (0 : R), GeneralType2 Ω R → (∀ a ∈ insert 1 (range z), g * a ∈ inWidth D l) → ∃ e, ∀ J, ∃ (M : ℕ) (x : Fin M → R) (θ : R) (N : ℕ),
  UniformBoundCertificate Ω y (D ·) x θ (e + l * J) N ∧ span Ω (insert 1 (range z)) ^ J ≤ toFamily2 Ω x
def TermModelDominance : Prop := UniformBounds2.ForAllTranscendenceBases Qbar fun Ω R _ κ _ _ _ _ _ _ _ _ _ _ t y D => ∀ W, IntegralChangeOfBasis W → ∀ M (x : Fin M → R) θ e N, UniformBoundCertificate Ω y (D ·) x θ e N → let m := e * (card κ + 2) + 1
  ∃ F, ResidueIndependenceConditions W t y D m m F ∧ ∀ p, ∀ g ∈ span Ω {θ ^ (card κ + 2)} * toFamily2 Ω x, g ∈ W R p → g ∈ F p
def ReductionModPSections : Prop := UniformBounds2.ForAllTranscendenceBases Qbar fun Ω R _ κ _ _ _ _ _ _ _ _ _ _ t y D => ∀ W, IntegralChangeOfBasis W → ∀ (z : Option κ → R), ∀ l > 0, ∀ g ≠ (0 : R), IsTranscendenceBasis Qbar (Sum.elim (algebraMap Ω R ∘ t) (z ∘ some)) →
  (∀ a ∈ insert 1 (range z), g * a ∈ inWidth D l) → ∃ s > 1, ∃ F, ResidueIndependenceConditions W t y D s ((card κ + 2) ^ 2 * (l + 1) + 1) F ∧
    ∀ᶠ p in primesAtTop, p % s = 1 → ∃ h ∈ F p, residueImage2 (W R p) h ≠ 0 ∧ ∀ i, ∃ g ∈ F p, residueImage2 (W R p) g = residueImage2 _ h * residueImage2 _ (z i)
def GrowthFunctionBasis (k : Type) [Field k] (Q : ℕ) : Prop := UniformBounds2.ForAllTranscendenceBases k fun Ω R τ κ _ _ _ _ _ _ _ _ _ _ t y D => ∃ m > 0, m ≤ 2 ^ 2 ^ (card κ + 14) ∧ ∃ (r : ℕ) (ψ : Fin r → R), RatioGeneratingBasis Ω ψ ∧ (∀ i, ψ i ∈ inWidth D m) ∧
  ∀ (Λ : Type) [Fintype Λ] [DecidableEq Λ], ∃ g ≠ (0 : Ω), ForAllIndependentEmbeddings k Ω R (Λ × Fin r) fun _ _ _ _ _ ι => Good k t y ι m ((Q + card τ + 1) * m) (subst_computed_inputs t) (g • commutator3 ψ ι)
def lieDomainOverQBar : Prop := CertificateWiring.generalTypeRatiosGenerate → GrowthFunctionBasis Qbar 0
def GrowthBasisOverFinitelyGeneratedExtensions : Prop := GrowthFunctionBasis Qbar 0 → ∀ (k : Type) [Field k] [Algebra Qbar k] (Q : ℕ), FinitelyGeneratedExtension Qbar k → Algebra.trdeg Qbar k ≤ Q → GrowthFunctionBasis k Q
def BoundedAlgebraicPresentation (k : Type) {K σ : Type} [Field k] [Field K] [Algebra k K] [Fintype σ] (s : ℕ) (z : σ → K) : Prop := card σ ≤ s ∧ IsTranscendenceBasis k z ∧ finrank (adjoin k (range z)) K ≤ s ∧
  ∃ θ : K, adjoin k (insert θ (range z)) = ⊤ ∧ Db k z s ![θ]
def WidthRankAndHeightBound : Prop := HasUniformBound 1 fun s C => ForAllDerivationBases fun k K _ _ _ _ _ _ z D => BoundedAlgebraicPresentation k s z → ∀ m ≤ s, finrank k (inWidth D m) ≤ C ∧ ∀ g g', TaggedIndex D m (fun O => ht z O ^ s) g → TaggedIndex D m (fun O => ht z O ^ s) g' → Db k z C ![g / g']
def smallHeightChartExists : Prop := HasUniformBound 1 fun s C => ForAllFieldExtensions fun k K _ _ _ => ∀ (σ : Type) [Fintype σ] (z u : σ → K), BoundedAlgebraicPresentation k s z → IsTranscendenceBasis k u → Db k z s u → ∃ (p : MvPolynomial σ k) (θ : K) (χ : Polynomial (adjoin k (range u))),
  p ≠ 0 ∧ p.totalDegree ≤ C ∧ adjoin (adjoin k (range u)) {θ} = ⊤ ∧ Db k u C z ∧ ∀ O : ValuationSubring K, Over k O → (∀ i, u i ∈ O) → O.valuation (MvPolynomial.aeval u p) = 1 → IsEtaleGenerator O θ χ
def SizeBoundFiberDescent : Prop := HasUniformBound 1 fun s C => ForAllCharZeroFields fun k _ => UniformBounds2.ForAllTranscendenceBases k fun Ω R τ _ _ _ _ _ _ _ _ _ _ _ t y _ => BoundedAlgebraicPresentation k s (Sum.elim (algebraMap Ω R ∘ t) y) → BoundedAlgebraicPresentation Ω s y ∧ ∀ (I : Type) [Fintype I] [Nonempty I], card I ≤ s →
  ∀ (A : Set τ) [Fintype ↥Aᶜ], ForAllIndependentEmbeddings (adjoin k (t '' A)) Ω R I fun _ _ _ _ _ ι => BoundedAlgebraicPresentation (adjoin k (t '' A)) C (Z (fun i : ↥Aᶜ => t i) y ι)
def GeneralTypeSubfieldExists (k : Type) [Field k] (s : ℕ) : Prop := UniformBounds2.ForAllTranscendenceBases k fun Ω R _ _ _ _ _ _ _ _ _ _ _ _ t y _ => BoundedAlgebraicPresentation k s (Sum.elim (algebraMap Ω R ∘ t) y) → ∃ n > 0, n ≤ ackIterate 6 (100 ^ 3 * (s + 1)) s ∧
  ForAllIndependentEmbeddings k Ω R (Fin n) fun L _ _ _ _ _ => ∃ W : IntermediateField k L, GeneralType2 k W ∧ Algebra.IsAlgebraic (adjoin Ω (W : Set L)) L
def SubfieldExistenceFromGrowthBasis : Prop := ForAllCharZeroFields fun k _ => ∀ s, GrowthFunctionBasis k s → GeneralTypeSubfieldExists k s
def FiberPowerBoundFromGrowthBases : Prop := CertificateWiring.generalTypeRatiosGenerate → lieDomainOverQBar → GrowthBasisOverFinitelyGeneratedExtensions → SubfieldExistenceFromGrowthBasis → generalTypeSubfieldInPowers
end UniformPoints2.V
