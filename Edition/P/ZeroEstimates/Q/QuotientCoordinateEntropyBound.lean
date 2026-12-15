/- Reading edition
Bounds the entropy of the integer-division quotient of a nondegenerate residue-ring-valued
random variable by the natural logarithm of the modulus.
-/

module
public import P.ZeroEstimates.P.PrimeWeightedApproximationFramework
public import P.ZeroEstimates.I.IndependentDigitFamiliesAndEntropy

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
