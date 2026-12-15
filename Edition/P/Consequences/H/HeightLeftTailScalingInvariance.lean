/- Reading edition
Proves that multiplying all coordinates by a nonzero scalar preserves and reflects the
height left tail condition for cotangent generators.
-/

module
public import P.Consequences.U.UniformProjectiveHeightHypotheses

@[expose] public section

namespace ArithmeticResults.GeneratedCotangent2

theorem has_full_rank_differential_model_smul_iff {k : Type} [Field k] {r : ℕ} {ι : Type}
    {ρ : ι → MvPolynomial (Fin (r + 1)) k} (ω : CotangentGenerators ρ) {E : Type} [Field E] [Algebra k E]
    (z : Fin (r + 1) → E) {c : E} (hc : c ≠ 0) :
    ω.HasFullRankDifferentialModel (c • z) ↔ ω.HasFullRankDifferentialModel z := by
  have hSmulNeZeroIff : ∀ b, (c • z) b ≠ 0 ↔ z b ≠ 0 := fun b => by simp [hc]
  have hSmulRatioEq : ∀ b, (fun l => (c • z) l / (c • z) b) = fun l => z l / z b := fun b => by
    funext l
    exact mul_div_mul_left _ _ hc
  unfold CotangentGenerators.HasFullRankDifferentialModel
  simp_rw [hSmulNeZeroIff, hSmulRatioEq]

end ArithmeticResults.GeneratedCotangent2
