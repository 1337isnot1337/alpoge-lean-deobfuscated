/- Reading edition
Shows that the entropy of the integer quotient of a nondegenerate residue modulo q by any
d is at most log q.
-/

module
public import P.AuxiliaryBounds.P.PrimeWeightingsAndDigitCones
public import P.AuxiliaryBounds.I.IndependentShiftedResiduesAndDigits

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

namespace ZeroEstimates
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates

theorem entropy_div_le_log {q : ℕ} [NeZero q] {X : SampleDomain → ZMod q} (hX : Uniform2 X) (d : ℕ) :
    H (fun ω => (X ω).val / d) ≤ Real.log q := by
  have hL : Loc X := hX.1
  have h1 : H (fun ω => (X ω).val / d) ≤ H X := entropy_le_of_measurable hL (by intro ω ω' h; simp only [h])
  have h2 : H X ≤ Real.log (Fintype.card (ZMod q)) := entropy_le_log_card hL
  rw [ZMod.card] at h2
  exact h1.trans h2

end ZeroEstimates
