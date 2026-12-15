/- Reading edition
Proves finiteness of exceptional prime sets for one or two j-values and expresses their
truncated sums as normalized sums of logarithmic ideal norms.
-/

module
public import P.Consequences.E.ExceptionalPrimesAndTorsionGaloisDataPart2

@[expose] public section

namespace ArithmeticResults

open StatementData IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical

variable {F : Type} [Field F] [NumberField F]

private theorem norm_embedding_eq_rpow (v : HeightOneSpectrum (𝓞 F)) {x : F} (hx : x ≠ 0) :
    ‖FinitePlace.embedding v x‖ = (Ideal.absNorm v.asIdeal : ℝ) ^ (-projectiveVanishingOrder v x) := by
  obtain ⟨a, ha⟩ : ∃ a, v.valuation F x = WithZero.exp a :=
    ⟨_, (WithZero.exp_log ((Valuation.ne_zero_iff _).mpr hx)).symm⟩
  rw [FinitePlace.norm_embedding', ha, WithZeroMulInt.toNNReal_neg_apply _ WithZero.exp_ne_zero]
  simp only [projectiveVanishingOrder, ha, WithZero.log_exp, neg_neg]
  rfl

private theorem finite_projective_order_support (x : F) :
    {v : HeightOneSpectrum (𝓞 F) | projectiveVanishingOrder v x ≠ 0}.Finite := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [projectiveVanishingOrder]
  refine ((FinitePlace.hasFiniteMulSupport hx).preimage
    FinitePlace.equivHeightOneSpectrum.symm.injective.injOn).subset fun v hWitness => ?_
  change ‖FinitePlace.embedding v x‖ ≠ 1
  rw [norm_embedding_eq_rpow v hx, Ne, zpow_eq_one_iff_right₀ (by positivity)
    (mod_cast (NumberField.HeightOneSpectrum.one_lt_absNorm v).ne'), neg_eq_zero]
  exact hWitness

private theorem exceptional_j_order_subset_supports (j : F) :
    {v : HeightOneSpectrum (𝓞 F) | IsExceptionalJOrder v j} ⊆
      {v | projectiveVanishingOrder v j ≠ 0} ∪ {v | projectiveVanishingOrder v (j - 1728) ≠ 0} := by
  rintro v (h | h | h)
  · exact Or.inl (ne_of_lt h)
  · exact Or.inl (ne_of_gt h.1)
  · exact Or.inr (ne_of_gt h.1)
theorem finite_exceptional_j_primes (M p : ℕ) (j : F) : (exceptionalJPrimes M p j).Finite := by
  refine ((finite_projective_order_support j).union (finite_projective_order_support (j - 1728))).subset ?_
  rintro v ⟨-, h | h | h⟩
  · exact Or.inl (ne_of_lt (neg_pos.mp h.1))
  · exact Or.inl (ne_of_gt h.1)
  · exact Or.inr (ne_of_gt h.1)

theorem truncated_j_prime_sum_eq_log_norm_sum (M p : ℕ) (j : F) :
    truncatedJPrimeSum M p j = (∑ᶠ v ∈ exceptionalJPrimes M p j, log (Ideal.absNorm v.asIdeal)) / finrank ℚ F :=
  rfl

theorem finite_exceptional_j_pair_primes (M p : ℕ) (j₁ j₂ : F) : (exceptionalJPairPrimes M p j₁ j₂).Finite := by
  refine (((finite_projective_order_support j₁).union (finite_projective_order_support (j₁ - 1728))).union
    ((finite_projective_order_support j₂).union (finite_projective_order_support (j₂ - 1728)))).subset ?_
  rintro v ⟨-, -, -, h | h⟩
  · exact Or.inl (exceptional_j_order_subset_supports j₁ h)
  · exact Or.inr (exceptional_j_order_subset_supports j₂ h)

theorem pair_prime_sum_eq_log_norm_sum (M p : ℕ) (j₁ j₂ : F) :
    truncatedPairJPrimeSum M p j₁ j₂ =
      (∑ᶠ v ∈ exceptionalJPairPrimes M p j₁ j₂, log (Ideal.absNorm v.asIdeal)) / finrank ℚ F :=
  rfl

end ArithmeticResults
