/- Reading edition
Defines a structure bundling stage parameters, inner approximation data and per-prime
contexts for a family of rectangle representations, with consistency conditions tying each
prime context to the given indices and moduli.
-/

module
public import P.AuxiliaryBounds.S.SphereCapPrimePowerModulusConditions

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZeroEstimates.Field.Quantitative2.LowerBound
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZeroEstimates ZeroEstimates.Field ZeroEstimates.Field.Quantitative2

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

structure PrimeStageContext (w : Setup2 L) (c c₂ cF : ℕ) (sc : InfiniteDepthScaling) (g : ExtendedGridPoint) (σ : L ≃ₐ[ℚ] L) {κ : Type} [Fintype κ]
    [DecidableEq κ] (iA tA : κ → ℕ) (S : κ → RectangleRepresentation g) (q : κ → ℕ) [∀ α, NeZero (q α)]
    (J : ∀ α, w.VanishingWeightsFamily sc (q α) (fun τ' => (twoConjugateRectangles σ (g.intervalRect (iA α) (tA α)) (S α) τ').toBoundedStep))
    {Θ : κ → Type} [∀ α, Fintype (Θ α)] [∀ α, DecidableEq (Θ α)] (X : ∀ α, SampleDomain → ResidueVector w.D (q α))
    (V : ∀ α, SampleDomain → Θ α) (Ps : Finset (Place2 L)) where
  sc₂ : InfiniteDepthScaling
  inner : IsCompatibleRescaling w sc sc₂ g c₂ cF
  lv : SphereCapExtension w c sc sc₂ g σ iA tA S q J X V Ps
  ctx : ∀ p ∈ Ps, PrimePowerSetup w c₂ cF sc₂ (extendedGrid g sc.T) sc.T σ p κ
  hIndexEq16 : ∀ p (hp : p ∈ Ps), (ctx p hp).iA = iA
  hGammaEq9 : ∀ p (hp : p ∈ Ps), (ctx p hp).Γ = powerCeiling (underlyingPrime p) (copyScale g sc.T)
  contextCondition : ∀ p (hp : p ∈ Ps), (ctx p hp).IsAdmissibleProfileFamily (copyModulus (Ps := Ps) g sc.T sc.n q) (copyProfile g σ sc.n iA tA S)

end ZeroEstimates.Field.Quantitative2.LowerBound
