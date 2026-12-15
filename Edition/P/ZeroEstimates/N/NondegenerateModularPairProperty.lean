/- Reading edition
States a property for a nondegenerate pair of ZMod q and ZMod D valued point maps given
positive natural parameters P and Ω, starting with a local ZMod q map definition.
-/

module

public import P.ZeroEstimates.P.PrimeWeightedApproximationFramework
public import P.ZeroEstimates.M.ModularQuotientShiftsAndFailureBound

@[expose] public section

noncomputable section
open scoped NNReal
namespace ZeroEstimates
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates

theorem nondegenerate_zmod_pair_property {q D Ω P : ℕ} [NeZero q] [NeZero D] (hP : 1 ≤ P) (hPos22 : 1 ≤ Ω) {X'' : SampleDomain → ZMod q}
    {Y₀ : SampleDomain → ZMod D} (hU : Uniform2 (pair2 X'' Y₀)) :
    let X : SampleDomain → ZMod q := fun ω => X'' ω - ((P * (Y₀ ω).val : ℕ) : ZMod q)
    let τ₀ : ℝ := 10 * ((P : ℝ) * D / q + (Ω : ℝ) / D + (P : ℝ) / Ω)
    ∃ (C : SampleDomain → ℕ) (Y' : SampleDomain → ZMod D), determinedBy C (pair2 X'' Y₀) ∧ Indep C X'' ∧ determinedBy Y' (pair2 X Y₀) ∧
      determinedBy Y₀ (pair2 X Y') ∧ Uniform2 (pair2 X Y') ∧
      ∃ (f : ZMod q × ℕ → ZMod P × ℕ × ZMod D) (g : ZMod P × ℕ × ZMod D → ZMod q × ℕ),
        prob (fun ω => f (X'' ω, C ω) ≠ (((X ω).val : ZMod P), (X ω).val / Ω, Y' ω)) ≤ τ₀ ∧
        prob (fun ω => g (((X ω).val : ZMod P), (X ω).val / Ω, Y' ω) ≠ (X'' ω, C ω)) ≤ τ₀ := by
  intro X τ₀
  have hPp : 0 < P := hP
  have hOmegaPos2 : 0 < Ω := hPos22
  refine ⟨fun ω => PairConstruction.leadingCoefficientSpace P Ω (X'' ω) (Y₀ ω), fun ω => PairConstruction.carryDigit2 P Ω (X'' ω) (Y₀ ω),
    ?_, ?_, ?_, ?_, ?_, PairConstruction.ofResidueLevel P Ω, PairConstruction.toResidueLevel P Ω, ?_, ?_⟩
  · intro ω ω' h
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    show PairConstruction.leadingCoefficientSpace P Ω (X'' ω) (Y₀ ω) = PairConstruction.leadingCoefficientSpace P Ω (X'' ω') (Y₀ ω')
    rw [h1, h2]
  · have hPairNondeg : Uniform2 (pair2 X'' fun ω => PairConstruction.digitGap P Ω (X'' ω) (Y₀ ω)) :=
      hU.comp (uniform_fibers_equiv (PairConstruction.subRemainderQuotientEquiv P Ω))
    obtain ⟨-, -, hind⟩ := nondegenerate_pair_iff.1 hPairNondeg
    refine hind.symm.mono ?_ (Locality.factors_through_self X'')
    intro ω ω' h
    have h' : PairConstruction.digitGap P Ω (X'' ω) (Y₀ ω) = PairConstruction.digitGap P Ω (X'' ω') (Y₀ ω') := h
    show PairConstruction.leadingCoefficientSpace P Ω (X'' ω) (Y₀ ω) = PairConstruction.leadingCoefficientSpace P Ω (X'' ω') (Y₀ ω')
    unfold PairConstruction.leadingCoefficientSpace
    rw [h']
  · intro ω ω' h
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    have hDistConeLe : PairConstruction.shiftDown P (X'' ω) (Y₀ ω) = PairConstruction.shiftDown P (X'' ω') (Y₀ ω') := h1
    show PairConstruction.carryDigit2 P Ω (X'' ω) (Y₀ ω) = PairConstruction.carryDigit2 P Ω (X'' ω') (Y₀ ω')
    unfold PairConstruction.carryDigit2
    rw [hDistConeLe, h2]
  · intro ω ω' h
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    have hDistConeLe : PairConstruction.shiftDown P (X'' ω) (Y₀ ω) = PairConstruction.shiftDown P (X'' ω') (Y₀ ω') := h1
    have h2' : PairConstruction.carryDigit2 P Ω (X'' ω) (Y₀ ω) = PairConstruction.carryDigit2 P Ω (X'' ω') (Y₀ ω') := h2
    unfold PairConstruction.carryDigit2 at h2'
    rw [hDistConeLe] at h2'
    exact add_right_cancel h2'
  · exact (hU.comp (uniform_fibers_equiv (PairConstruction.shiftEquiv2 P))).comp (uniform_fibers_equiv (PairConstruction.addRemainderQuotientEquiv P Ω))
  · refine le_trans (PairConstruction.measure_mono5 ?_) (PairConstruction.prob_arithmetic_condition_failure_le P Ω hP hPos22 hU)
    intro ω hω hg
    exact hω (PairConstruction.encode_decode_roundtrip P Ω hPp hOmegaPos2 hg).1
  · refine le_trans (PairConstruction.measure_mono5 ?_) (PairConstruction.prob_arithmetic_condition_failure_le P Ω hP hPos22 hU)
    intro ω hω hg
    exact hω (PairConstruction.encode_decode_roundtrip P Ω hPp hOmegaPos2 hg).2

end ZeroEstimates
