/- Reading edition
Bounds the squared norm of a signed digit expansion’s top element by S² using the entropy
bound for the full family and auxiliary coordinates.
-/

module

public import P.Zeta.C.ControlledConeApproximationSetup
public import P.Zeta.I.IndependentLocalEncodings
public import P.ZeroEstimates.I.IndependentDigitFamiliesAndEntropy

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField

noncomputable section

namespace ZetaTheory.GridApproximation.SignedDigitEstimates

open ZeroEstimates ZeroEstimates.Field ZeroEstimates.Field.Quantitative2 AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem norm_from_zero_top_sq_le (w : ZeroEstimates.Field.Quantitative2.Setup2 L) {r : ℕ} {ν : Type} [Fintype ν] [DecidableEq ν] {q₁ m : ℕ}
    [NeZero q₁] [NeZero m] (X : Fin (r + 1) × ν → SampleDomain → ResidueVector w.D q₁) (T : SampleDomain → Fin (r + 1) × ν → ResidueVector w.D m)
    (hU : Uniform2 (pair2 (fun o x => X x o) T)) {S : ℝ} (hH : H (pair2 (fun o x => X x o) T) ≤ S ^ 2) (B : SignedDigitExpansion)
    (j : Fin (r + 1)) (hB : B.Is (pair2 T fun o (x : {x : Fin (r + 1) × ν // x.1 < j}) => X x o)) :
    norm2 (B.top w.W) ^ 2 ≤ S ^ 2 := by
  rw [hB.top, normFromZero_partitionElement_sq hB.compare_of_coordinate_dependence]
  refine (ZeroEstimates.entropy_le_log_card hB.compare_of_coordinate_dependence).trans ?_
  have hsurj : Function.Surjective (fun p : (Fin (r + 1) × ν → ResidueVector w.D q₁) ×
      (Fin (r + 1) × ν → ResidueVector w.D m) =>
      (p.2, fun x : {x : Fin (r + 1) × ν // x.1 < j} => p.1 x.1)) := by
    rintro ⟨t, g⟩
    refine ⟨(fun x => if hx : x.1 < j then g ⟨x, hx⟩ else 0, t), Prod.ext rfl (funext fun x => ?_)⟩
    exact dif_pos x.2
  have hc := Fintype.card_le_of_surjective _ hsurj
  calc Real.log (Fintype.card ((Fin (r + 1) × ν → ResidueVector w.D m) ×
        ({x : Fin (r + 1) × ν // x.1 < j} → ResidueVector w.D q₁)))
      ≤ Real.log (Fintype.card ((Fin (r + 1) × ν → ResidueVector w.D q₁) ×
        (Fin (r + 1) × ν → ResidueVector w.D m))) :=
        Real.log_le_log (by exact_mod_cast Fintype.card_pos) (by exact_mod_cast hc)
    _ = H (pair2 (fun o x => X x o) T) := (Uniform2.H hU).symm
    _ ≤ S ^ 2 := hH

end ZetaTheory.GridApproximation.SignedDigitEstimates
