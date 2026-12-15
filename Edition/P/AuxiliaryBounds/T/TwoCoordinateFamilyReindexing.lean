/- Reading edition
Separates two distinct indices from the remaining coordinates and specifies when the
reindexed data reproduce the original variables, automorphism and profiles.
-/

module
public import P.AuxiliaryBounds.S.SphereCapPrimePowerModulusConditions
public import P.AuxiliaryBounds.G.GaloisMomentCombinedPointFamilies
public import P.AuxiliaryBounds.G.GaloisCombinedPointReindexing
public import P.AuxiliaryBounds.S.SphereCapRectangleAndRowUpdates
public import P.AuxiliaryBounds.I.IntegerShiftWitnessForHeightBounds
public import P.AuxiliaryBounds.G.GaloisProfileSumsAndResidueLifts

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZeroEstimates.Field.Quantitative2.LowerBound.TwoCoordinateReindexing
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZeroEstimates ZeroEstimates.Field ZeroEstimates.Field.Quantitative2 ZeroEstimates.Field.Quantitative2.LowerBound

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
variable {ν : Type} [Fintype ν] [DecidableEq ν]

abbrev OtherIndices2 (x y : ν) : Type := {γ : ν // γ ≠ x ∧ γ ≠ y}

def optionOtherIndicesEquiv (x y : ν) (hxy : x ≠ y) : Option (OtherIndices2 x y ⊕ Unit) ≃ ν where
  toFun := fun i => i.elim x (Sum.elim Subtype.val fun _ => y)
  invFun := fun γ => if h : γ = x then none else if h' : γ = y then some (.inr ()) else some (.inl ⟨γ, h, h'⟩)
  left_inv := by
    rintro (_ | (⟨γ, h, h'⟩ | ⟨⟩))
    · simp
    · simp [h, h']
    · simp [hxy.symm]
  right_inv := by
    intro γ
    by_cases h : γ = x
    · simp [h]
    · by_cases h' : γ = y
      · subst h'; simp [hxy.symm]
      · simp [h, h']

abbrev remainingModuli (AlgNumbers : ν → ℕ) (x y : ν) : OtherIndices2 x y ⊕ Unit → ℕ := Sum.elim (fun γ => AlgNumbers γ.1) fun _ => AlgNumbers y

instance instNeZeroRemainingModulus (AlgNumbers : ν → ℕ) [∀ γ, NeZero (AlgNumbers γ)] (x y : ν) : ∀ i, NeZero (remainingModuli AlgNumbers x y i)
  | .inl γ => inferInstanceAs (NeZero (AlgNumbers γ.1))
  | .inr _ => inferInstanceAs (NeZero (AlgNumbers y))

abbrev RemainingCoordinates (w : Setup2 L) (AlgNumbers : ν → ℕ) (x y : ν) : Type := ∀ γ : OtherIndices2 x y, ResidueVector w.D (AlgNumbers γ.1)

variable {w : Setup2 L} {sc : InfiniteDepthScaling} {g : ExtendedGridPoint} {AlgNumbers : ν → ℕ} [∀ γ, NeZero (AlgNumbers γ)]

def MatchesReindexedFamily {c : ℕ} (x y : ν) (hxy : x ≠ y) (X : ∀ γ, SampleDomain → ResidueVector w.D (AlgNumbers γ)) (a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0)
    (τ : L ≃ₐ[ℚ] L) (betaScale2 : ℝ)
    (frame4 : ProfilePerturbationData w sc g c (OtherIndices2 x y) Unit (RemainingCoordinates w AlgNumbers x y) (ResidueVector w.D (AlgNumbers y)) (AlgNumbers x) (remainingModuli AlgNumbers x y)) :
    Prop :=
  frame4.τ = τ ∧ frame4.betaScale2 = betaScale2 ∧ frame4.X = X x ∧ (frame4.T₀ = fun o (γ : OtherIndices2 x y) => X γ.1 o) ∧ frame4.T₁ = X y ∧
    frame4.U (.inr ()) = X y ∧ (∀ γ, frame4.U (.inl γ) = X γ.1) ∧ ∀ i, frame4.a i = a (optionOtherIndicesEquiv x y hxy i.1, i.2)

end ZeroEstimates.Field.Quantitative2.LowerBound.TwoCoordinateReindexing
