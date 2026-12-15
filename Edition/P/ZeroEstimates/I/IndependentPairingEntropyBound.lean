/- Reading edition
Bounds the increase in the local stage pairing when adjoining an independent nondegenerate
family to both arguments by the weighted sum of logarithmic alphabet sizes.
-/

module
public import P.ZeroEstimates.S.SignedDigitStepCancellation
public import P.ZeroEstimates.I.IndependentPartitionPairingUpperBound
public import P.ZeroEstimates.I.IndependentCoordinateMixingBound
public import P.ZeroEstimates.P.PathApproximationBoundsAndReduction
public import P.ZeroEstimates.L.LocalSupportAndPartitionWeights

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZeroEstimates.Field.Quantitative2
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZeroEstimates.Field

namespace Setup2
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : Setup2 L)

theorem busemann_add_indep_le_add_log_card (p : Place2 L) {Γ₁ : Type} {W₁ : SampleDomain → Γ₁} (hW₁ : Loc W₁) {κ : Type} [Fintype κ] [DecidableEq κ]
    {Θ : κ → Type} [∀ α, Fintype (Θ α)] {V : ∀ α, SampleDomain → Θ α} (hV : Uniform2 fun o α => V α o)
    (hVW : Indep (fun o α => V α o) W₁) {Λ : w.W.M.F} (hΛ : InFixedPolar Λ) (hFixed44 : PrimeCoordinates.Invariant2 W₁ Λ)
    {Γ : κ → Type} {E : ∀ α, SampleDomain → Γ α} (hE : ∀ α, determinedBy (E α) W₁) (hIndep46 : mutuallyIndep E) (s : κ → ℝ≥0) :
    (w.stageFactor p).b (Λ ⊞₂ partitionValue w.W fun o α => V α o)
        ((w.stageFactor p).nu2 (ZeroEstimates.mixRows w.W (fun α => pair2 (E α) (V α)) s)) ≤
      (w.stageFactor p).b Λ ((w.stageFactor p).nu2 (ZeroEstimates.mixRows w.W E s)) +
        ∑ α, (s α : ℝ) * Real.log (Fintype.card (Θ α)) := by
  have h1 := EntropyBounds2.stageFactor_pairing_add_partition_le w p hW₁ hV hVW hΛ hFixed44 hE hIndep46 s
  have h2 := EntropyBounds2.pairing_mixRows_pair_le w p hW₁ hV hVW hΛ hFixed44 hE hIndep46 s
  linarith

end Setup2

end ZeroEstimates.Field.Quantitative2
