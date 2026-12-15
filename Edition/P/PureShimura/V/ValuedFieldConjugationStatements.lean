/- Reading edition
States group membership descent along field maps, integral diagonalising frames, valuation
lower-triangularisation and conjugacy into a standard form, then records how these steps
combine into good reduction.
-/

import P.PureShimura.R.RamifiedTowersAndGaloisTwisting
import P.SpecialPoints.Q.QuantitativeReductionSizeBounds
import P.PureShimura.C.CrystalChartTransportAxioms
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PureShimuraBounds2.QuantitativeReduction.TenVarPoly]
set_option autoImplicit false
noncomputable section
namespace PureShimura2.LatticeModel
open Matrix IsLocalRing
open Transfer4 (WeightedLieData)
variable {p : ℕ} (e : Loc p)
def GroupMembershipDescendsFields : Prop := FiniteGrowthAlgebra.boundedConstantStatement (degree18 := (PureShimuraBounds2.Y.affineLineGrading 2)) (Sₜ := PureShimuraBounds2.Y.KernelTestBounds.top) fun H c Λ => ∀ (K F : Type) [Field K] [Field F] (ι : K →+* F), FiniteGrowthAlgebra.withinBounds c (⊤ : Subring K) →
  ∀ g : SquareMatrix _ K, g.map ι ∈ FiniteGrowthAlgebra.G H Λ ⊤ → g ∈ FiniteGrowthAlgebra.G H Λ ⊤
def IntegralDiagonalisingFrameExists : Prop := ∀ s : TaggedSlotIndex, PureShimuraBounds2.Y.ExponentVector (PureShimuraBounds2.Y.Condition s) (PureShimuraBounds2.Y.affineLineGrading 2) PureShimuraBounds2.Y.Condition fun ε => PureShimuraBounds2.Y.ExponentVector (PureShimuraBounds2.Y.Condition s) (PureShimuraBounds2.Y.affineLineGrading 2) PureShimuraBounds2.Y.Condition fun c => 0 < ε ∧ ∀ p (e : Loc p), e.toTaggedSlotIndex = s → c < p → ∀ (F : Subfield ℂ) (T : AdmissibleSubspaceSequence p ε e.K F), e.Has2 T →
  ∀ Λ ϱ (B : ℕ), e.DiagonalTorsion Λ ϱ → (∀ i j, e.v.ν (ϱ i j) ≤ p ^ B) → ∃ t ∈ FiniteGrowthAlgebra.T e.H ⊤, ∃ rhoInv ∈ FiniteGrowthAlgebra.G e.H Λ (⊤ : Subring F),
    rhoInv.map F.subtype = ϱ * t ∧ (∀ i j, (p : F) ^ (c * B) * rhoInv i j ∈ T.O) ∧
      ∀ g ∈ ({T.s, T.τ} : Set (F ≃+* F)), rhoInv⁻¹ * rhoInv.map g ∈ FiniteGrowthAlgebra.N e.H Λ T.O.toSubring
def ValuationLowerTriangularization : Prop := FiniteGrowthAlgebra.boundedConstantStatement (degree18 := (PureShimuraBounds2.Y.affineLineGrading 2)) (Sₜ := PureShimuraBounds2.Y.KernelTestBounds.top) fun H c Λ => ∀ μ, (∀ i, |H.wt i ⬝ᵥ μ| ≤ 1) → ∀ (F : Type) [Field F] (O : ValuationSubring F) (v : Fˣ),
  FiniteGrowthAlgebra.IsDVRWithUniformizer O v → FiniteGrowthAlgebra.withinBounds c O.toSubring → ∀ k ∈ FiniteGrowthAlgebra.G H Λ O.toSubring, (∀ i j, H.wt i ⬝ᵥ μ < H.wt j ⬝ᵥ μ → k i j / v ∈ O) →
    ∃ Z : Vec2 _ F, ActiveKeysBounded H μ Λ Z ∧ (∀ i, Z i / v ∈ O) ∧ isWeightTriangular H μ (k * ex H Z)
def ConjugacyToStandardForm : Prop := FiniteGrowthAlgebra.boundedConstantStatement (degree18 := (PureShimuraBounds2.Y.affineLineGrading 2)) (Sₜ := PureShimuraBounds2.Y.KernelTestBounds.top) fun {n _} H c Λ => ∀ p ε (K F : Type) [Field K] [Field F] (T : AdmissibleSubspaceSequence p ε K F) μ b ϱ, c + 2 * ε < p →
  (∀ i, |H.wt i ⬝ᵥ μ| ≤ 1) → PadicFrobeniusLift.InDoubleCoset H Λ T.W.toSubring T.ϖ μ b → b.map T.σ = b → ϱ ∈ FiniteGrowthAlgebra.G H Λ ⊤ →
  ϱ⁻¹ * b.map T.ι * ϱ ∈ FiniteGrowthAlgebra.T H ⊤ → (∀ g ∈ ({T.s, T.τ} : Set (F ≃+* F)), ϱ⁻¹ * ϱ.map g ∈ FiniteGrowthAlgebra.N H Λ T.O.toSubring) →
  ∃ h ∈ FiniteGrowthAlgebra.G H Λ (⊤ : Subring K), (∃ k ∈ FiniteGrowthAlgebra.G H Λ T.W.toSubring, h⁻¹ * b * h.map T.σ = k * H.scale2 μ T.ϖ) ∧
    (∀ i j, (p : F) * (ϱ⁻¹ * h.map T.ι) i j ∈ T.O) ∧
    (∀ j ∈ FiniteGrowthAlgebra.G H Λ (⊤ : Subring K), hMulBound6 T.O T.v (ϱ⁻¹ * j.map T.ι * ϱ) → h⁻¹ * j * h ∈ FiniteGrowthAlgebra.G H Λ T.W.toSubring) ∧
    h⁻¹ * h.map (T.σ ^ (n.factorial * ε.factorial * (p ^ (n.factorial * ε.factorial) - 1)) : K ≃+* K) ∈ FiniteGrowthAlgebra.G H Λ T.W.toSubring ∧
    ∃ w ∈ FiniteGrowthAlgebra.N H Λ (⊤ : Subring F), ∃ k ∈ FiniteGrowthAlgebra.G H Λ T.O.toSubring, hMulBound6 T.O T.v k ∧ isWeightTriangular H μ ((ϱ * w)⁻¹ * h.map T.ι * k)
def ConjugacyFromAuxiliary : Prop := FiniteGrowthAlgebra.langLemmaStatement → FiniteGrowthAlgebra.twistedCocycleStatement → ConjugacyToStandardForm
def GoodReductionFromSteps : Prop := AdmissibleTowerExists → GroupMembershipDescendsFields → IntegralDiagonalisingFrameExists → ValuationLowerTriangularization → ConjugacyToStandardForm → LocalGaugeReduction
end PureShimura2.LatticeModel
