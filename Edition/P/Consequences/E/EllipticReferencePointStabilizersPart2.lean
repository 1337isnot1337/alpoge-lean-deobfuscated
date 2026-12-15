/- Reading edition
Lists the modular group stabilizers of the reference points ρ and i, proves their
membership criterion, and bounds their cardinalities by six.
-/

module
public import P.Consequences.E.EllipticReferencePointsAndFrickeCongruencesPart2

@[expose] public section

namespace ArithmeticResults

open UpperHalfPlane ModularGroup
open scoped MatrixGroups

def ellipticStabilizer (c : ℕ) : Finset SL(2, ℤ) :=
  if c = 0 then {1, -1, S * T, -(S * T), T⁻¹ * S, -(T⁻¹ * S)} else {1, -1, S, -S}

theorem elliptic_reference_zero_eq_rho : ellipticReferencePoint 0 = UpperHalfPlane.ρ := by
  apply UpperHalfPlane.ext
  simp [ellipticReferencePoint, UpperHalfPlane.ρ, Complex.ext_iff]

theorem fixes_reference_iff_mem_stabilizer (c : ℕ) (U : SL(2, ℤ)) :
    U • ellipticReferencePoint c = ellipticReferencePoint c ↔ U ∈ ellipticStabilizer c := by
  by_cases hc : c = 0
  · subst hc
    rw [elliptic_reference_zero_eq_rho]
    simp only [ellipticStabilizer, ↓reduceIte]
    exact ModularGroup.stabilizer_ρ
  · have h : ellipticReferencePoint c = UpperHalfPlane.I := by simp [ellipticReferencePoint, hc]
    rw [h]
    simp only [ellipticStabilizer, hc, ↓reduceIte]
    exact ModularGroup.stabilizer_I

theorem elliptic_stabilizer_card_le_six (c : ℕ) : (ellipticStabilizer c).card ≤ 6 := by
  unfold ellipticStabilizer
  split_ifs
  · exact Finset.card_le_six
  · exact Finset.card_le_four.trans (by norm_num)

theorem one_mem_elliptic_stabilizer (c : ℕ) : 1 ∈ ellipticStabilizer c := by
  unfold ellipticStabilizer
  split_ifs <;> simp

end ArithmeticResults
