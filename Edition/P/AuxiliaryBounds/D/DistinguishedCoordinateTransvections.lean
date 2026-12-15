/- Reading edition
Extends a family of moduli by a distinguished coordinate and defines compatible shifts of
its integer lifts and modular coordinates.
-/

module
public import P.AuxiliaryBounds.G.GaloisShiftInvarianceStatement

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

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
  {Nodes Grid : Type} [Fintype Nodes] [DecidableEq Nodes] [Fintype Grid] [DecidableEq Grid]
  {N : ℕ} [NeZero N] {AlgNumbers : σ₀ ⊕ σ₁ → ℕ} [∀ γ, NeZero (AlgNumbers γ)] (frame4 : ProfilePerturbationData w sc g c σ₀ σ₁ Nodes Grid N AlgNumbers)

def shiftedX (v : ℤ) : SampleDomain → ResidueVector w.D N :=
  w.shiftByIntegralVector 1 frame4.X fun o => (v : 𝓞 L) * w.galoisIntegerLift 1 (frame4.U (.inr frame4.j)) o

def extendWithShiftedX (v : ℤ) : ∀ α : Option (σ₀ ⊕ σ₁), SampleDomain → ResidueVector w.D (optionModulus4 N AlgNumbers α) := fun α =>
  Option.rec (motive := fun α => SampleDomain → ResidueVector w.D (optionModulus4 N AlgNumbers α)) (shiftedX frame4 v) (fun γ => frame4.U γ) α

def shiftDistinguishedCoordinate {m : ℕ} (E : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → SampleDomain → ZMod m) (s : ZMod m) :
    Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → SampleDomain → ZMod m := fun i o =>
  Option.elim i.1 (E i o + s * E (some (.inr frame4.j), i.2) o) fun _ => E i o

end ZeroEstimates.Field.Quantitative2.DistinguishedCoordinateShift
