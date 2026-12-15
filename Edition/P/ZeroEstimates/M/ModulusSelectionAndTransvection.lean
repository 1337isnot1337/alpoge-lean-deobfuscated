/- Reading edition
Defines coordinatewise selection between two modulus families and their dependent
functions, together with transvections using negated algebraic integer lifts.
-/

module
public import P.ZeroEstimates.P.PrimePowerModulusAdmissibility

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZeroEstimates.Field.Quantitative2.LowerBound.JointExpansion
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZeroEstimates ZeroEstimates.Field ZeroEstimates.Field.Quantitative2 ZeroEstimates.Field.Quantitative2.LowerBound

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

def selectModulus {κ : Type} [DecidableEq κ] (S : Finset κ) (N N' : κ → ℕ) (α : κ) : ℕ :=
  if α ∈ S then N' α else N α

instance selectModulus.neZero4 {κ : Type} [DecidableEq κ] (S : Finset κ) (N N' : κ → ℕ) [∀ α, NeZero (N α)]
    [∀ α, NeZero (N' α)] (α : κ) : NeZero (selectModulus S N N' α) :=
  ⟨by unfold selectModulus; split_ifs <;> exact NeZero.ne _⟩

def selectFamily (w : Setup2 L) {κ : Type} [DecidableEq κ] (S : Finset κ) {N N' : κ → ℕ}
    (Y : ∀ α, SampleDomain → ResidueVector w.D (N α)) (Y' : ∀ α, SampleDomain → ResidueVector w.D (N' α)) :
    ∀ α, SampleDomain → ResidueVector w.D (selectModulus S N N' α) :=
  fun α => if h : α ∈ S then cast (by simp [selectModulus, h]) (Y' α) else cast (by simp [selectModulus, h]) (Y α)

def transvectedFamily (w : Setup2 L) {κ ν : Type} {AlgNumbers : ν → ℕ} (X : ∀ γ, SampleDomain → ResidueVector w.D (AlgNumbers γ)) (pos : κ → ν) {ω : ℕ}
    (W : κ → SampleDomain → ResidueVector w.D ω) (α : κ) : SampleDomain → ResidueVector w.D (AlgNumbers (pos α)) :=
  w.shiftByIntegralVector 1 (X (pos α)) fun o => -w.galoisIntegerLift 1 (W α) o

end ZeroEstimates.Field.Quantitative2.LowerBound.JointExpansion
