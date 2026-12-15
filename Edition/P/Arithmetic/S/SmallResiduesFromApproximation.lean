/- Reading edition
Shows integral approximation of a/m yields, for each algebraic integer, a congruent
representative modulo m whose house is at most m times the approximation constant.
-/

module
public import P.Arithmetic.R.ReducedBasisComponentStatements

@[expose] public section

namespace ArithmeticCore.FrobeniusProjectiveFiltration.ReducedBasisEstimates

open NumberField

theorem residue_reps_from_approx : residueRepsFromApprox := by
  intro K _ _ κ hκ m hm a
  obtain ⟨α, hα⟩ := hκ fun _ => (a : K) / m
  refine ⟨a - m * α, ⟨α, by ring⟩, ?_⟩
  have hm0 : (m : K) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  rw [house]
  refine (pi_norm_le_iff_of_nonempty _).2 fun φ => ?_
  have hb : ((a - m * α : 𝓞 K) : K) = m * ((a : K) / m - α) := by
    push_cast
    field_simp
  rw [canonicalEmbedding.apply_at, hb, map_mul, norm_mul, map_natCast, Complex.norm_natCast,
    ← InfinitePlace.apply]
  exact mul_le_mul_of_nonneg_left (hα _) m.cast_nonneg

end ArithmeticCore.FrobeniusProjectiveFiltration.ReducedBasisEstimates
