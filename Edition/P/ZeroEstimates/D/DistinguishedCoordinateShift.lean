/- Reading edition
Defines an extended modulus family and shifts its distinguished coordinate by an integer
multiple of an auxiliary lift, with a corresponding transformation of residues.
-/

module
public import P.ZeroEstimates.P.ProfilePerturbationData

@[expose] public section

noncomputable section
open scoped NumberField
namespace ZeroEstimates.Field.Quantitative2.DistinguishedCoordinateShift
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates ZeroEstimates.Field ZeroEstimates.Field.Quantitative2

def optionModulus4 (N : ℕ) {σ : Type} (AlgNumbers : σ → ℕ) : Option σ → ℕ := fun α => α.elim N AlgNumbers

instance instNeZeroIndexMap (N : ℕ) [NeZero N] {σ : Type} (AlgNumbers : σ → ℕ) [∀ γ, NeZero (AlgNumbers γ)] (α : Option σ) :
    NeZero (optionModulus4 N AlgNumbers α) := by
  cases α with
  | none => exact (inferInstance : NeZero N)
  | some γ => exact (inferInstance : NeZero (AlgNumbers γ))

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : Setup2 L} {sc : InfiniteDepthScaling} {g : ExtendedGridPoint} {c : ℕ}
  {σ₀ σ₁ : Type} [Fintype σ₀] [DecidableEq σ₀] [Fintype σ₁] [DecidableEq σ₁]
  {bound12 indexType2 : Type} [Fintype bound12] [DecidableEq bound12] [Fintype indexType2] [DecidableEq indexType2]
  {N : ℕ} [NeZero N] {AlgNumbers : σ₀ ⊕ σ₁ → ℕ} [∀ γ, NeZero (AlgNumbers γ)] (transfer16 : ProfilePerturbationData w sc g c σ₀ σ₁ bound12 indexType2 N AlgNumbers)

def shiftedX (v : ℤ) : SampleDomain → ResidueVector w.D N :=
  w.shiftByIntegralVector 1 transfer16.X fun o => (v : 𝓞 L) * w.galoisIntegerLift 1 (transfer16.U (.inr transfer16.j)) o

def extendWithShiftedX (v : ℤ) : ∀ α : Option (σ₀ ⊕ σ₁), SampleDomain → ResidueVector w.D (optionModulus4 N AlgNumbers α) := fun α =>
  Option.rec (motive := fun α => SampleDomain → ResidueVector w.D (optionModulus4 N AlgNumbers α)) (shiftedX transfer16 v) (fun γ => transfer16.U γ) α

def shiftDistinguishedCoordinate {m : ℕ} (E : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → SampleDomain → ZMod m) (s : ZMod m) :
    Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → SampleDomain → ZMod m := fun i o =>
  Option.elim i.1 (E i o + s * E (some (.inr transfer16.j), i.2) o) fun _ => E i o

end ZeroEstimates.Field.Quantitative2.DistinguishedCoordinateShift
