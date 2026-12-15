/- Reading edition
Introduces hypotheses for replacing one index by an unused index in an injective placement
of slot profiles, together with the induced partition families and pulled and scaled
signature points.
-/

module
public import P.AuxiliaryBounds.S.SphereCapPrimePowerModulusConditions
public import P.AuxiliaryBounds.T.TwoCoordinateProfileReindexing
public import P.AuxiliaryBounds.P.PairedSphereCapFiltrationConstraints

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal BigOperators NumberField

namespace ZeroEstimates.Field.Quantitative2.LowerBound

open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone LocalModels ZeroEstimates ZeroEstimates.Field ZeroEstimates.Field.Quantitative2 ZeroEstimates.Field.Quantitative2.LowerBound.TwoCoordinateReindexing

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

structure SwapHypotheses {w : Setup2 L} {c cF : ℕ} {sc : InfiniteDepthScaling} {g : ExtendedGridPoint} {cardBound : ℝ} {σ : L ≃ₐ[ℚ] L} {p : Place2 L} {κ : Type}
    [Fintype κ] [DecidableEq κ] (K : PrimePowerSetup w c cF sc g cardBound σ p κ) {ν : Type} [Fintype ν] [DecidableEq ν]
    (AlgNumbers : ν → ℕ) [∀ γ, NeZero (AlgNumbers γ)] (a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0) (tolerance2 : ℝ) (Λ : w.StructuralData sc ν AlgNumbers a tolerance2)
    (X : ∀ γ, SampleDomain → ResidueVector w.D (AlgNumbers γ)) (x y : ν) (lo hi : ℝ) (pos : κ → ν) (α₀ : κ) (lo' hi' : ℝ) : Prop where
  hErrorBound14 : tolerance2 ≤ (sc.T ^ 5)⁻¹
  ok : K.IsAdmissibleProfileFamily AlgNumbers a
  card : (Fintype.card ν : ℝ) ≤ cardBound ^ 4
  exists_uniform_multiplier_of_lifts : Uniform2 (fun o γ => X γ o)
  point_to_model_mono : norm2 (Λ.point2 X) ^ 2 ≤ cardBound ^ 6
  hxy : x ≠ y
  hσ : σ ≠ 1
  halfLeLo : g.β ≤ lo
  lo_le : lo ≤ hi
  upperScaleNN_le_two_mul2 : hi ≤ g.β * cardBound ^ 2
  hApproxX2 : K.IsAdmissibleModulus4 (AlgNumbers x)
  hYAdmissible2 : K.IsAdmissibleModulus4 (AlgNumbers y)
  ratio : (AlgNumbers y : ℝ) * K.Γ ≤ AlgNumbers x
  hPosInjective : Function.Injective pos
  pos_mem : ∀ α, K.IsAdmissibleModulus4 (AlgNumbers (pos α))
  hPosEqX : pos α₀ = x
  hYNotInRange : y ∉ Set.range pos
  support_mem : ∀ m μ, (interiorBandProfile g (K.iA α₀) (residuePrimePower p) m μ : ℝ) ≠ 0 → lo' ≤ μ ∧ μ ≤ hi'

abbrev slotProfiles {w : Setup2 L} {c cF : ℕ} {sc : InfiniteDepthScaling} {g : ExtendedGridPoint} {cardBound : ℝ} {σ : L ≃ₐ[ℚ] L} {p : Place2 L} {κ : Type}
    [Fintype κ] [DecidableEq κ] (K : PrimePowerSetup w c cF sc g cardBound σ p κ) : κ → ℕ → ℝ → ℝ≥0 :=
  fun α => interiorBandProfile g (K.iA α) (residuePrimePower p)

structure ShiftedModelComparison {w : Setup2 L} {c cF : ℕ} {sc : InfiniteDepthScaling} {g : ExtendedGridPoint} {cardBound : ℝ} {σ : L ≃ₐ[ℚ] L} {p : Place2 L} {κ : Type}
    [Fintype κ] [DecidableEq κ] {K : PrimePowerSetup w c cF sc g cardBound σ p κ} {ν : Type} [Fintype ν] [DecidableEq ν]
    {AlgNumbers : ν → ℕ} [∀ γ, NeZero (AlgNumbers γ)] {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {tolerance2 : ℝ} {Λ : w.StructuralData sc ν AlgNumbers a tolerance2}
    {X : ∀ γ, SampleDomain → ResidueVector w.D (AlgNumbers γ)} {x y : ν} {lo hi : ℝ} {pos : κ → ν} {α₀ : κ} {lo' hi' : ℝ}
    (I : SwapHypotheses K AlgNumbers a tolerance2 Λ X x y lo hi pos α₀ lo' hi') (automorphism : L ≃ₐ[ℚ] L) where
  C : Type
  [instFintype9 : Fintype C]
  [instDecEq3 : DecidableEq C]
  hCardC3 : Fintype.card C = underlyingPrime p ^ residueDegree3 p
  D : CapData w sc g c (OtherIndices2 x y) (RemainingCoordinates w AlgNumbers x y) (ResidueVector w.D (AlgNumbers y)) (AlgNumbers x) (remainingModuli AlgNumbers x y) C p
  hD : MatchesReindexedFamily x y I.hxy X a automorphism g.β D.frame4
  E : CapData w sc g c (OtherIndices2 x y) (RemainingCoordinates w AlgNumbers x y) (ResidueVector w.D (AlgNumbers y)) (AlgNumbers x) (remainingModuli AlgNumbers x y) C p
  hE : MatchesReindexedFamily x y I.hxy X (Setup2.extendProfile pos σ (slotProfiles K)) σ lo E.frame4
  hAuxEq5 : E.c₀ = D.c₀
  hCoeffEq23 : E.ul = D.ul
  graded2 : w.StructuralData sc ν AlgNumbers (Setup2.extendProfile pos σ (slotProfiles K)) (sc.T ^ 5)⁻¹
  hFamilyOnPositions : ∀ X' : ∀ γ, SampleDomain → ResidueVector w.D (AlgNumbers γ), Uniform2 (fun t α => X' (pos α) t) →
    graded2.point2 X' = K.U.sumAdmissibleExtensions (fun α => AlgNumbers (pos α)) (K.extension_of_admissible_moduli fun α => I.ok.2 (pos α)) fun α => X' (pos α)
  hPartZeroOffRange : ∀ γ, γ ∉ Set.range pos → graded2.part γ = 0
  updatedFamily : w.StructuralData sc ν AlgNumbers (Setup2.extendProfile (Function.update pos α₀ y) σ (slotProfiles K)) (sc.T ^ 5)⁻¹
  hFamilyOnUpdatedPositions : ∀ X' : ∀ γ, SampleDomain → ResidueVector w.D (AlgNumbers γ), Uniform2 (fun t α => X' (Function.update pos α₀ y α) t) →
    updatedFamily.point2 X' = K.U.sumAdmissibleExtensions (fun α => AlgNumbers (Function.update pos α₀ y α)) (K.extension_of_admissible_moduli fun α => I.ok.2 _)
      fun α => X' (Function.update pos α₀ y α)
  hUpdatedPartZeroOffRange : ∀ γ, γ ∉ Set.range (Function.update pos α₀ y) → updatedFamily.part γ = 0

attribute [instance] ShiftedModelComparison.instFintype9 ShiftedModelComparison.instDecEq3

namespace ShiftedModelComparison

variable {w : Setup2 L} {c cF : ℕ} {sc : InfiniteDepthScaling} {g : ExtendedGridPoint} {cardBound : ℝ} {σ : L ≃ₐ[ℚ] L} {p : Place2 L} {κ : Type}
  [Fintype κ] [DecidableEq κ] {K : PrimePowerSetup w c cF sc g cardBound σ p κ} {ν : Type} [Fintype ν] [DecidableEq ν]
  {AlgNumbers : ν → ℕ} [∀ γ, NeZero (AlgNumbers γ)] {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {tolerance2 : ℝ} {Λ : w.StructuralData sc ν AlgNumbers a tolerance2}
  {X : ∀ γ, SampleDomain → ResidueVector w.D (AlgNumbers γ)} {x y : ν} {lo hi : ℝ} {pos : κ → ν} {α₀ : κ} {lo' hi' : ℝ}
  {I : SwapHypotheses K AlgNumbers a tolerance2 Λ X x y lo hi pos α₀ lo' hi'} {automorphism : L ≃ₐ[ℚ] L} (construction3 : ShiftedModelComparison I automorphism)

def shiftedPointToModel (v : construction3.C) : w.W.M.F := Λ.point2 (Function.update X x (construction3.D.shiftedX v))

def shiftedModelPoint (v : construction3.C) : w.W.M.F := construction3.graded2.point2 (Function.update X x (construction3.D.shiftedX v))

def u' : w.W.M.F := construction3.updatedFamily.point2 X

end ShiftedModelComparison

end ZeroEstimates.Field.Quantitative2.LowerBound
