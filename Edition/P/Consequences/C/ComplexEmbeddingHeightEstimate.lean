/- Reading edition
Defines the canonical complex embedding of an intermediate field of algebraic numbers and
bounds the positive logarithm at an infinite place by logarithmic height.
-/

module
public import P.Consequences.E.EllipticTorsionHeightStatements

@[expose] public section

namespace ArithmeticResults.EllipticTorsionTheory.EllipticHeightBounds

open StatementData Real Module NumberField

namespace ComplexEmbeddingHeightBound

noncomputable def complexEmbedding (L : IntermediateField ℚ AlgebraicNumbers2) : L →+* ℂ :=
  ((algebraicClosure ℚ ℂ).val.comp L.val).toRingHom

theorem complex_embedding_apply (L : IntermediateField ℚ AlgebraicNumbers2) (x : L) :
    complexEmbedding L x = ((x : AlgebraicNumbers2) : ℂ) := rfl

theorem log_pos_infinite_place_le_log_height {K : Type} [Field K] [NumberField K] (w : InfinitePlace K) (x : K) :
    log⁺ (w x) ≤ Height.logHeight₁ x := by
  rw [NumberField.logHeight₁_eq]
  have hfin : 0 ≤ ∑ᶠ v : FinitePlace K, log⁺ (v x) := finsum_nonneg fun _ ↦ posLog_nonneg
  have hw : log⁺ (w x) ≤ (w.mult : ℝ) * log⁺ (w x) :=
    le_mul_of_one_le_left posLog_nonneg InfinitePlace.one_le_mult
  have hsum : (w.mult : ℝ) * log⁺ (w x) ≤ ∑ v : InfinitePlace K, (v.mult : ℝ) * log⁺ (v x) :=
    Finset.single_le_sum (f := fun v : InfinitePlace K ↦ (v.mult : ℝ) * log⁺ (v x))
      (fun v _ ↦ mul_nonneg (Nat.cast_nonneg _) posLog_nonneg) (Finset.mem_univ w)
  linarith

end ComplexEmbeddingHeightBound

open ComplexEmbeddingHeightBound in
theorem complex_embedding_height_bound : ComplexEmbeddingHeightBound := by
  intro L _ x
  have hd : (finrank ℚ L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Module.finrank_pos.ne'
  have hHeightEq : (finrank ℚ L : ℝ) * ht x = Height.logHeight₁ x := by
    unfold ht
    field_simp
  rw [hHeightEq, ← posLog_eq_log_max_one (norm_nonneg _), ← complex_embedding_apply,
    ← InfinitePlace.apply (complexEmbedding L) x]
  exact log_pos_infinite_place_le_log_height _ x

end ArithmeticResults.EllipticTorsionTheory.EllipticHeightBounds
