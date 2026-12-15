/- Reading edition
Converts near-residue conditions for one or two coordinates into bound predicates on unit
or sum-indexed families. Bounds the norm of a measurable unit-bounded profile cone by
√(log P).
-/

module
public import P.AuxiliaryBounds.S.ShortIntervalWeightStatement
public import P.AuxiliaryBounds.N.NondegenerateIndexingBounds
public import P.AuxiliaryBounds.S.SingleLayerConeIdentities
public import P.AuxiliaryBounds.T.ThresholdSubtractionAndGramIdentity

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace ZeroEstimates.Field.Quantitative2
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.PrimeCoordinates.Locality MetricCone ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem bounds_unit {w : Setup2 L} {P : Nat.Primes} {n : ℕ} [NeZero ((P : ℕ) ^ n)] {τ : ℝ}
    {E : SampleDomain → ZMod ((P : ℕ) ^ n)} {V : SampleDomain → 𝓞 L} (h : w.nearResidues P n τ E V) :
    w.Bounds5 P n τ (fun _ : Unit => E) (fun _ => V) :=
  ⟨ZeroEstimates.nondegenerate_unit_family3 h.1, fun _ => h.2⟩

theorem bounds_pair {w : Setup2 L} {P : Nat.Primes} {n : ℕ} [NeZero ((P : ℕ) ^ n)] {τ : ℝ}
    {E E' : SampleDomain → ZMod ((P : ℕ) ^ n)} {V V' : SampleDomain → 𝓞 L} (h : w.nearResidues P n τ E V) (h' : w.nearResidues P n τ E' V')
    (hp : Uniform2 (pair2 E E')) :
    w.Bounds5 P n τ (Sum.elim (fun _ : Unit => E) (fun _ : Unit => E')) (Sum.elim (fun _ => V) (fun _ => V')) := by
  refine ⟨ZeroEstimates.nondegenerate_sum_elim hp, fun α => ?_⟩
  cases α with
  | inl _ => exact h.2
  | inr _ => exact h'.2

theorem Setup2.norm_weightedSupport_le_sqrt_log (w : Setup2 L) (P : Nat.Primes) {γ : ℝ → ℝ≥0} (hGammaMeasurable2 : Measurable γ)
    (hγ : ∀ μ, γ μ ≤ 1) {e : SampleDomain → ZMod (P : ℕ)} (he : Uniform2 e) :
    norm2 (w.toBase5.digitCone P γ e) ≤ Real.sqrt (Real.log P) :=
  ZeroEstimates.Setup2.norm_weightedSupport_le_sqrt_log w.toBase5 P hGammaMeasurable2 hγ he

end ZeroEstimates.Field.Quantitative2
