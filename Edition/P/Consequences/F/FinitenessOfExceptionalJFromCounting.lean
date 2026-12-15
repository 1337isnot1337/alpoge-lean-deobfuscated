/- Reading edition
Establishes a common exponent bounding discriminant and place norms, derives finiteness
from the exceptional cardinality bound and exhibits a bounded polynomial for 2/3.
-/

module

public import P.Consequences.E.EffectiveExceptionalGaloisImageBounds

@[expose] public section

namespace ArithmeticResults.EllipticArithmetic

open IsDedekindDomain NumberField Polynomial

theorem exists_discriminant_and_norm_bound (F : Type) [Field F] [NumberField F]
    (S : Finset (HeightOneSpectrum (𝓞 F))) : ∃ g, DiscriminantAndNormBound F S g :=
  ⟨max (discr F).natAbs (∏ v ∈ S, Ideal.absNorm v.asIdeal),
    (le_max_left _ _).trans Nat.lt_two_pow_self.le, (le_max_right _ _).trans Nat.lt_two_pow_self.le⟩

theorem two_thirds_has_bounded_polynomial : HasBoundedAnnihilatingPolynomial2 1 3 (2 / 3 : ℚ) := by
  refine ⟨C 3 * X + C (-2), fun h => ?_, natDegree_linear_le, fun i => ?_, ?_⟩
  · simpa using congrArg (fun P : ℤ[X] => P.coeff 0) h
  · rw [coeff_add, coeff_C_mul, coeff_X, coeff_C]
    split_ifs <;> omega
  · rw [map_add, map_mul, aeval_C, aeval_C, aeval_X]
    norm_num

theorem exceptional_j_finite_of_card_bound {m : ℕ → ℕ → ℕ} (h : ExceptionalJCardinalityBound m) :
    ExceptionalJFinite := fun F _ _ S => by
  obtain ⟨g, hg⟩ := exists_discriminant_and_norm_bound F S
  exact Set.finite_of_encard_le_coe (h F S g hg)

end ArithmeticResults.EllipticArithmetic
