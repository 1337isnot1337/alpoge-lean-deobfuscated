/- Reading edition
Packages nonempty index sets, matching slopes modulo p, digit edges between linear forms,
and per‑node existence of compatible integer shifts into a structure for p‑adic digit
configurations.
-/

module
public import P.AuxiliaryBounds.C.ChebyshevGeneralPositionSetup

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroEstimates.Field.Quantitative2.GeneralPosition2
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.CoordinateModels MetricCone CompleteCATZeroSpace LocalModels ZeroEstimates.Cone ZeroEstimates.ProfileSteps ZeroEstimates.LogIntegration

structure canTransfer {p : ℕ} [Fact p.Prime] (W : ResidueClosureModel p) (n : ℕ) (firstCoord secondCoord : SampleDomain → ZMod (p ^ n)) (I₀ : Finset CoordSlot)
    (N' : Finset (ZMod p)) (η ζ ρ M : ℝ) {Λ Θ J : Type} [Fintype Θ] [Fintype J] (ν : Θ → Λ) (a a' : J → Λ)
    (sl : Λ → ℤ) (Lv : Λ → SampleDomain → ℤ) : Prop where
  nonemptyTheta : Nonempty Θ
  indexNonempty : Nonempty J
  slotCongr : ∀ j, ((sl (a' j) : ℤ) : ZMod p) = ((sl (a j) : ℤ) : ZMod p)
  edge : ∀ j, Nonempty (ShearLiftData W n (sl (a j)) firstCoord secondCoord I₀ (Lv (a j)) (Lv (a' j)) η)
  top_and_neg_decomposition : ∀ θ, ∃ (v : ℤ) (L' : SampleDomain → ℤ), ((v : ℤ) : ZMod p) = ((sl (ν θ) : ℤ) : ZMod p) ∧
    (Nonempty (ShearLiftData W n v firstCoord secondCoord I₀ (Lv (ν θ)) L' η) ∨ Nonempty (ShearLiftData W n v firstCoord secondCoord I₀ L' (Lv (ν θ)) η))
  law : ∀ (f : Λ → ℝ) (C : ℝ), (∀ l, |f l| ≤ C) →
    𝔼 θ, f (ν θ) ≤ 𝔼 j, (f (a j) + f (a' j)) / 2 + C * ζ
  atom : ∀ c : ZMod p, ((Finset.univ.filter fun θ => ((sl (ν θ) : ℤ) : ZMod p) = c).card : ℝ) /
    Fintype.card Θ ≤ ρ
  off : ∀ θ, ((sl (ν θ) : ℤ) : ZMod p) ∉ N'
  partition_norm_le : ∀ l, norm2 (partitionValue W (Lv l)) ≤ M
  liftWitness2 : ∀ θ, ∃ (v : ℤ) (L' : SampleDomain → ℤ),
    (((v : ℤ) : ZMod (p ^ n)) = ((sl (ν θ) : ℤ) : ZMod (p ^ n)) ∧
        Nonempty (ShearLiftData W n v firstCoord secondCoord I₀ (Lv (ν θ)) L' η)) ∨
      (((v + p : ℤ) : ZMod (p ^ n)) = ((sl (ν θ) : ℤ) : ZMod (p ^ n)) ∧
        Nonempty (ShearLiftData W n v firstCoord secondCoord I₀ L' (Lv (ν θ)) η))

end ZeroEstimates.Field.Quantitative2.GeneralPosition2
