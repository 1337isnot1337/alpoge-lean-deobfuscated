/- Reading edition
Proves that the stabilizer in SL(2,ℤ) of g·τ has the same cardinality as the stabilizer of
τ, reflecting conjugation of stabilizers.
-/

module
public import P.Consequences.F.FrickeFunctionStatementsDuplicatePart2

@[expose] public section

namespace ArithmeticResults

open UpperHalfPlane Real Complex Filter Topology
open scoped MatrixGroups

theorem stabilizer_card_smul_eq (g : SL(2, ℤ)) (τ : ℍ) :
    Nat.card {h : SL(2, ℤ) // h • (g • τ) = g • τ} = Nat.card {h : SL(2, ℤ) // h • τ = τ} :=
  Nat.card_congr
    { toFun := fun h => ⟨g⁻¹ * h.1 * g, by rw [mul_smul, mul_smul, h.2, inv_smul_smul]⟩
      invFun := fun h => ⟨g * h.1 * g⁻¹, by rw [mul_smul, mul_smul, inv_smul_smul, h.2]⟩
      left_inv := fun h => Subtype.ext (by simp [mul_assoc])
      right_inv := fun h => Subtype.ext (by simp [mul_assoc]) }

end ArithmeticResults
