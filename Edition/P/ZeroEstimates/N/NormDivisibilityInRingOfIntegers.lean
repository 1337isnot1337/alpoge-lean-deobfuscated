/- Reading edition
Shows every algebraic integer divides its absolute norm inside the ring of integers, by
exhibiting a complementary factor whose product with the element equals that norm.
-/

module
public import P.ZeroEstimates.E.EquivariantScalarExtensionHypothesis

@[expose] public section

noncomputable section
open scoped NumberField
namespace ZeroEstimates.Field.NormDivisibility

theorem exists_mul_eq_norm2 {L : Type} [Field L] [NumberField L] (a : 𝓞 L) :
    ∃ a' : 𝓞 L, a * a' = (Algebra.norm ℤ a : 𝓞 L) := by
  obtain ⟨y, hy⟩ := Algebra.dvd_algebraMap_intNorm_self ℤ (𝓞 L) a
  rw [Algebra.intNorm_eq_norm] at hy
  refine ⟨y, ?_⟩
  rw [← hy, eq_intCast]

end ZeroEstimates.Field.NormDivisibility
