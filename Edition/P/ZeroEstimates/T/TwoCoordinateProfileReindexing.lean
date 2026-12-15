/- Reading edition
Defines an equivalence separating two distinguished coordinates from the remaining indices
and specifies when perturbation data match the reindexed coordinates and profiles.
-/

module
public import P.ZeroEstimates.P.PrimePowerModulusAdmissibility
public import P.ZeroEstimates.G.GradedAndUniformScaleFamilies
public import P.ZeroEstimates.G.GoodCombinedPointReindexing
public import P.ZeroEstimates.R.RectangleChangesAndResidueMixtures
public import P.ZeroEstimates.I.IntegerShiftApproximationWitness
public import P.ZeroEstimates.G.GaloisConjugateResidueFamilies

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZeroEstimates.Field.Quantitative2.LowerBound.HeightEstimates14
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
    (transfer16 : ProfilePerturbationData w sc g c (OtherIndices2 x y) Unit (RemainingCoordinates w AlgNumbers x y) (ResidueVector w.D (AlgNumbers y)) (AlgNumbers x) (remainingModuli AlgNumbers x y)) :
    Prop :=
  transfer16.τ = τ ∧ transfer16.betaScale2 = betaScale2 ∧ transfer16.X = X x ∧ (transfer16.T₀ = fun o (γ : OtherIndices2 x y) => X γ.1 o) ∧ transfer16.T₁ = X y ∧
    transfer16.U (.inr ()) = X y ∧ (∀ γ, transfer16.U (.inl γ) = X γ.1) ∧ ∀ i, transfer16.a i = a (optionOtherIndicesEquiv x y hxy i.1, i.2)

end ZeroEstimates.Field.Quantitative2.LowerBound.HeightEstimates14
