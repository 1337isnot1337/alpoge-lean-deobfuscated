/- Reading edition
Proves that adding an independent nondegenerate partition element to a local one at a new
point splits the squared support fibre limit norm into the local part plus t² times an
entropy term.
-/

module

public import P.AuxiliaryBounds.P.PrimeWeightingsAndDigitCones
public import P.PrimeCoordinates.S.SupportFiberLimitPropertiesPart2
public import P.PrimeCoordinates.P.PartitionElementsAndEntropyGeometry
import P.PrimeCoordinates.S.SupportFiberLimitReparametrization
import P.PrimeCoordinates.B.BoxSumAndControlledApproxCalculus
import P.PrimeCoordinates.S.SignedDigitExpansionPartitions
import P.PrimeCoordinates.F.FixedPolarOrthogonalityAndBoxSums
import P.PrimeCoordinates.C.CoordinateBlocksAndIndependentCopies
import P.Auxiliary.F.FiltrationPairingAndOpposites

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open scoped NNReal
namespace ZeroEstimates
open AuxiliaryTheory MetricCone AuxiliaryTheory.PrimeCoordinates

theorem normSq_supportFiberLimit_add_orthogonal {K : Type} [Field K] [Infinite K] (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]
    [DecidableEq (OnePoint K)] {W : EquivariantModel K} [W.IsDense] (N : Finset (OnePoint K)) (z : OnePoint K → TriBits W.M) {w : OnePoint K}
    (hw : w ∉ N) {Γ₁ Γ Θ : Type} [Fintype Γ] {T : SampleDomain → Γ₁} {R : SampleDomain → Γ} {Z₀ : SampleDomain → Θ} (hT : Loc T) (hR : Uniform2 R)
    (hi : Indep Z₀ R) (hfix : ∀ v ∈ N, Invariant2 Z₀ (z v)) (hTDetermined : determinedBy T Z₀) (t : ℝ≥0) (s : OnePoint K) :
    norm2 (supportFiberLimit p (insert w N) (Function.update z w (t • partitionValue W T ⊞₂ t • partitionValue W R)) s) ^ 2 =
      norm2 (supportFiberLimit p (insert w N) (Function.update z w (t • partitionValue W T)) s) ^ 2 + (t : ℝ) ^ 2 * H R := by
  obtain ⟨B, hBProperty, hBAux⟩ := Uniform2.exists_representative_of_blocks hR hi.symm
  have hTopAddNegZero : Filtration2.IsOpposite (B.top W) (B.neg2 W) := by
    show B.top W ⊞₂ B.neg2 W = 0
    rw [box_comm]
    exact DigitPartitions.neg_box_top2 B
  have hnN : InFixedPolar (B.top W) ∧ B.On2 (B.top W) := ⟨(SignedDigitExpansion.outputNode (W := W) B).1, (SignedDigitExpansion.on_top (W := W) B).1⟩
  have hNegPolarAndCondition : InFixedPolar (B.neg2 W) ∧ B.On2 (B.neg2 W) := ⟨(SignedDigitExpansion.outputNode (W := W) B).2, (SignedDigitExpansion.on_top (W := W) B).2⟩
  have hnR : B.top W = partitionValue W R := hBProperty.top
  have hoff : ∀ y : W.M.F, Invariant2 Z₀ y →
      Filtration2.CancelsOnSteps (B.top W) (B.neg2 W) y ∧ pairing2 (B.top W) y = 0 ∧ pairing2 (B.neg2 W) y = 0 :=
    fun y hy => cancellation_and_gram_of_adapted hTopAddNegZero hnN hNegPolarAndCondition (Invariant2.agreeOff hy hBAux)
  have hScaledTFixed : Invariant2 Z₀ (t • partitionValue W T) := (stabilizer_fixed_closed_subcone Z₀).1.smul t _ ((partitionElement_fixedByStabilizer (W := W) hT).mono hTDetermined)
  have hUpdatedFixed : ∀ v ∈ insert w N, Invariant2 Z₀ (Function.update z w (t • partitionValue W T) v) := by
    intro v hWitness
    rcases eq_or_ne v w with rfl | h
    · simpa using hScaledTFixed
    · rw [Function.update_of_ne h]
      exact hfix v ((Finset.mem_insert.1 hWitness).resolve_left h)
  have hk : ∀ v ∈ insert w N, Filtration2.CancelsOnSteps (B.top W) (B.neg2 W) (Function.update z w (t • partitionValue W T) v) :=
    fun v hWitness => (hoff _ (hUpdatedFixed v hWitness)).1
  have hUpdatedLimitAux := support_fiber_add_smul (p := p) (N := insert w N) (z := Function.update z w (t • partitionValue W T)) (s := s) hTopAddNegZero hk
    (fun v => if v = w then t else 0)
  have hsum : ∑ v ∈ insert w N, (if v = w then t else 0) = t := by
    rw [Finset.sum_insert hw,
      Finset.sum_eq_zero (fun v hWitness => ite_eq_right_iff.2 (fun h : v = w => absurd (h ▸ hWitness) hw))]
    simp
  have hUpdatedLimitEq : supportFiberLimit p (insert w N) (Function.update z w (t • partitionValue W T ⊞₂ t • partitionValue W R)) s =
      supportFiberLimit p (insert w N) (fun v => Function.update z w (t • partitionValue W T) v ⊞₂ (if v = w then t else 0) • B.top W) s := by
    apply supportFiberLimit_congr
    intro v _
    rcases eq_or_ne v w with rfl | h
    · simp [hnR]
    · simp [h]
  have hip : pairing2 (supportFiberLimit p (insert w N) (Function.update z w (t • partitionValue W T)) s) (B.top W) = 0 := by
    have hK := support_fiber_cancels_on_steps (p := p) (N := insert w N) (z := Function.update z w (t • partitionValue W T)) (s := s) hTopAddNegZero hk
    have h1 := (hTopAddNegZero.compatible_iff_inner_add_eq_zero _).1 hK
    have hpos := sum_gram_le_supportFiberLimit (p := p) (N := insert w N) (z := Function.update z w (t • partitionValue W T)) (s := s) (B.top W)
    have hNegLimitAux := sum_gram_le_supportFiberLimit (p := p) (N := insert w N) (z := Function.update z w (t • partitionValue W T)) (s := s) (B.neg2 W)
    have e1 : ∑ v ∈ insert w N, pairing2 (Function.update z w (t • partitionValue W T) v) (B.top W) = 0 :=
      Finset.sum_eq_zero fun v hWitness => by rw [inner_comm]; exact (hoff _ (hUpdatedFixed v hWitness)).2.1
    have e2 : ∑ v ∈ insert w N, pairing2 (Function.update z w (t • partitionValue W T) v) (B.neg2 W) = 0 :=
      Finset.sum_eq_zero fun v hWitness => by rw [inner_comm]; exact (hoff _ (hUpdatedFixed v hWitness)).2.2
    linarith
  rw [hUpdatedLimitEq, hUpdatedLimitAux, hsum, normOf_box_sq, normOf_smul, inner_smul_right2, hip, mul_pow, hnR, normFromZero_partitionElement_sq hR.1]
  ring

end ZeroEstimates
