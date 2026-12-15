/- Reading edition
Shows that a Weierstrass curve over a field has no complex multiplication if its
j-invariant is not integral over the integers.
-/

module
public import P.Consequences.W.WeierstrassJMatchesModularJPart2
public import P.Consequences.C.CMValuesOfJAreIntegralPart2
public import P.Consequences.C.CartanImageHeightBoundStatements

@[expose] public section

namespace ArithmeticResults

theorem no_cm_of_nonintegral_j {F : Type} [Field F] (W : WeierstrassCurve F)
    (hj : ¬ IsIntegral ℤ (jInv2 W)) : NoComplexMultiplication W := by
  intro σ L hL α hα
  by_contra hn
  obtain ⟨τ, μ, hμ, hLattice⟩ := exists_scaled_period_pair_lattice L
  have hα' : ∀ ω ∈ (scaledPeriodPair4 τ μ hμ).lattice, α * ω ∈ (scaledPeriodPair4 τ μ hμ).lattice := by
    rw [← hLattice]
    exact hα
  have hint : IsIntegral ℤ (modularJ τ) :=
    j_integral_of_nontrivial_multiplier hμ (fun n h => hn ⟨n, h⟩) hα'
  have heq : σ (jInv2 W) = modularJ τ := by
    rw [← j_invariant_eq_of_lattice_eq_scaled hL hμ hLattice, jInv2, map_div₀, map_pow,
      WeierstrassCurve.map_c₄, WeierstrassCurve.map_Δ]
  rw [← heq] at hint
  exact hj ((isIntegral_algHom_iff σ.toIntAlgHom σ.injective).1 hint)

end ArithmeticResults
