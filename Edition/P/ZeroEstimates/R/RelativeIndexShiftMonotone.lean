/- Reading edition
Shows the relative index of a shifted pair decreases when the ambient box is enlarged,
given finiteness of the relative index for the smaller box and a nonnegative shift
parameter.
-/

module
public import P.ZeroEstimates.S.SlopeEstimateDataAndMatrices
import P.Auxiliary.R.RelativeHeightCalculusInMeasuredSystems

@[expose] public section

noncomputable section
open scoped BigOperators ENNReal
namespace ZeroEstimates.Field.SlopeEstimates
open AuxiliaryTheory

variable {T : Closed2} {ι : Type} [Fintype ι]

theorem rel_shift_le_rel_shift_of_le {R B B' : T.Sub ι} (hR : R ∈ T.C ι) (hB : B ∈ T.C ι) (hB' : B' ∈ T.C ι)
    (hBLe2 : B ≤ B') (hfin : T.rel (R ⊓ B') B ≠ ⊤) {s : ℝ} (hs : 0 ≤ s) :
    T.rel (R ⊓ B') (T.scale2 s B') ≤ T.rel (R ⊓ B) (T.scale2 s B) := by
  have hInfRBMem : R ⊓ B ∈ T.C ι := (T.C ι).inf_mem hR hB
  have hInfRBPrimeMem : R ⊓ B' ∈ T.C ι := (T.C ι).inf_mem hR hB'
  have hShiftBLeB : T.scale2 s B ≤ B := T.pow_le_pow_of_le s hs B hB
  have hShiftBPrimeLeBPrime : T.scale2 s B' ≤ B' := T.pow_le_pow_of_le s hs B' hB'
  have hShiftBLeShiftBPrime : T.scale2 s B ≤ T.scale2 s B' := (Closed2.shift_le_shift_iff s hB hB').2 hBLe2
  have hRLeNegShiftR : R ≤ T.scale2 (-s) R := by
    have h := Closed2.shift_antitone (S := R) (show -s ≤ 0 by linarith) hR
    rwa [Closed2.shift_zero hR] at h
  have hR' : T.scale2 s (T.scale2 (-s) R) = R := by
    rw [← Closed2.shift_add5 s (-s) hR, add_neg_cancel, Closed2.shift_zero hR]
  have hInfShiftBPrimeEqShiftInf : R ⊓ T.scale2 s B' = T.scale2 s (T.scale2 (-s) R ⊓ B') := by
    rw [Closed2.shift_inf s (T.tensorPow_mem _ R hR) hB', hR']
  have hRelInfBEqRelB : T.rel (R ⊓ B') (R ⊓ B) = T.rel (R ⊓ B') B := by
    rw [← T.rel_refl (R ⊓ B') B, inf_assoc, inf_eq_right.2 hBLe2]
  have hRelInfShiftBEqRelShiftB : T.rel (R ⊓ B) (R ⊓ T.scale2 s B) = T.rel (R ⊓ B) (T.scale2 s B) := by
    rw [← T.rel_refl (R ⊓ B) (T.scale2 s B), inf_assoc, inf_eq_right.2 hShiftBLeB]
  have hRelInfShiftBPrimeEq : T.rel (R ⊓ B') (R ⊓ T.scale2 s B') = T.rel (R ⊓ B') (T.scale2 s B') := by
    rw [← T.rel_refl (R ⊓ B') (T.scale2 s B'), inf_assoc, inf_eq_right.2 hShiftBPrimeLeBPrime]
  have hRelInfEq : T.rel (R ⊓ T.scale2 s B') (R ⊓ T.scale2 s B) = T.rel (R ⊓ T.scale2 s B') (T.scale2 s B) := by
    rw [← T.rel_refl (R ⊓ T.scale2 s B') (T.scale2 s B), inf_assoc, inf_eq_right.2 hShiftBLeShiftBPrime]
  have hRelLeTensor : T.rel (R ⊓ B') B ≤ T.rel (R ⊓ T.scale2 s B') (T.scale2 s B) := by
    rw [hInfShiftBPrimeEqShiftInf, Closed2.rel_tensor_self s ((T.C ι).inf_mem (T.tensorPow_mem _ R hR) hB') hB]
    exact AuxiliaryTheory.MeasuredSystem2.rel_mono_left _ (inf_le_inf_right B' hRLeNegShiftR) B
  have h1 := T.rel_add (A := R ⊓ B') (B := R ⊓ B) (C := R ⊓ T.scale2 s B)
    (inf_le_inf_left R hShiftBLeB) (inf_le_inf_left R hBLe2)
  have h2 := T.rel_add (A := R ⊓ B') (B := R ⊓ T.scale2 s B') (C := R ⊓ T.scale2 s B)
    (inf_le_inf_left R hShiftBLeShiftBPrime) (inf_le_inf_left R hShiftBPrimeLeBPrime)
  rw [hRelInfBEqRelB, hRelInfShiftBEqRelShiftB] at h1
  rw [hRelInfShiftBPrimeEq, hRelInfEq] at h2
  have key : T.rel (R ⊓ B') B + T.rel (R ⊓ B') (T.scale2 s B') ≤
      T.rel (R ⊓ B') B + T.rel (R ⊓ B) (T.scale2 s B) := by
    rw [← h1, h2, add_comm]
    gcongr
  exact ENNReal.le_of_add_le_add_left hfin key

end ZeroEstimates.Field.SlopeEstimates
