/- Reading edition
Uses a family of good approximations with minimal vanishing orders to derive a conditional
bound on a normalized weighted sum of logarithmic prime ideal norms.
-/

module
public import P.Consequences.S.SerreUniformityReductionStatements
public import P.Consequences.A.AlgebraicLeadingTermsOfApproximations
public import P.Consequences.L.LocalOrderLowerBoundAtPrimes
public import P.Consequences.R.RamificationWeightedPrimeSum
public import P.Consequences.L.LocalToGlobalHeightEstimate
public import P.Consequences.H.HeightInvarianceAndRootBound

@[expose] public section

namespace ArithmeticResults.DegreeTheory

open StatementData IsDedekindDomain NumberField Real Module
open scoped Classical

theorem weighted_prime_bound_of_approximation : approxImpliesHeightBound := by
  intro hPairNondeg L _ _ ι p _ τ j ξ ψ Z g hp hτ _ hψ hmo hDataZ
  obtain ⟨N, A, r, b, β, n, m, R, hR, hIntegral10⟩ := hPairNondeg p ψ.det (le_trans (by norm_num) hp) hψ
  obtain ⟨e, H, M, _, _, _, _, _, κ, ζ, W, P, γ₀, M', _, _, _, κ', ρ, hζ, hKappaComp, hΔ, hJInv, hTauHalf, hκ',
    hSpecialJSpec, hρ, hRhoPos, hH, hBalance, hle, heAux3⟩ := exists_local_j_factor_order_le ι hp τ j ξ hτ hR hIntegral10 ψ rfl hmo
  let _ : Algebra L M' := ((algebraMap M M').comp (algebraMap L M)).toAlgebra
  have : IsScalarTower L M M' := IsScalarTower.of_algebraMap_eq fun _ => rfl
  obtain ⟨hAux5, hsize⟩ := local_order_lower_bound_assembly ι hp τ j ξ hτ hζ hKappaComp hΔ P hJInv γ₀ hTauHalf κ' hκ' hSpecialJSpec hR
    ψ rfl e hle H hH hBalance heAux3 ρ hρ hRhoPos Z g hDataZ
  set c : ℝ := (p : ℝ) ^ (1 / 4 : ℝ) / 8 with hc
  set S : HeightOneSpectrum (𝓞 M') → ℝ := fun w' => ∑ w ∈ Z,
    if LiesAbovePrime2 w' w then g w * relativeRamificationIndex (F := L) w' else 0 with hS
  have hS0 : ∀ w', 0 ≤ c * S w' := fun w' => mul_nonneg (by positivity)
    (Finset.sum_nonneg fun w hw => by
      split_ifs
      · exact mul_nonneg (hDataZ w hw).2.2.1.le (Nat.cast_nonneg _)
      · exact le_rfl)
  have hPAux2 := local_to_global_height_estimate M' ρ (algebraMap L M' (j 0)) (algebraMap L M' (j 1)) p (2 * N)
    A (fun w' => c * S w') Fact.out (by have := hR.pos.1; omega)
    (le_trans hR.pole (Nat.mul_le_mul_left _ (by omega))) hRhoPos hS0 hAux5 hsize
  rw [height_algebraMap_eq, height_algebraMap_eq] at hPAux2
  have hsum : (∑ᶠ w', c * S w' * log (Ideal.absNorm w'.asIdeal)) =
      c * ∑ᶠ w', S w' * log (Ideal.absNorm w'.asIdeal) := by
    rw [mul_finsum]
    exact finsum_congr fun _ => mul_assoc _ _ _
  have key : c * ((∑ w ∈ Z, g w * log (Ideal.absNorm w.asIdeal)) / finrank ℚ L) ≤
      2 * 10 ^ 30 * (ht (j 0) + ht (j 1) + log p ^ 3) := by
    rw [← sum_ramification_over_finset (M := M') Z g, ← mul_div_assoc, ← hsum]
    exact hPAux2
  have hlhs : (p : ℝ) ^ (1 / 4 : ℝ) / 4 * (∑ w ∈ Z, g w * log (Ideal.absNorm w.asIdeal)) / finrank ℚ L =
      2 * (c * ((∑ w ∈ Z, g w * log (Ideal.absNorm w.asIdeal)) / finrank ℚ L)) := by
    rw [hc]
    ring
  rw [hlhs]
  linarith

end ArithmeticResults.DegreeTheory
