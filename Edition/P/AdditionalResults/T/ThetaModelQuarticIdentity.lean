/- Reading edition
Proves that the theta model’s normalization constant is nonzero and expresses a product of
four shifted theta values as a weighted sum over two-torsion representatives.
-/

import P.AdditionalResults.S.StandalonePairImportBundle
import P.AdditionalResults.P.PrimitiveRootCompatibility
import P.AdditionalResults.A.AbstractThetaRelationsAndCoordinates
import P.AdditionalResults.I.IntegerMatrixPairAction
import P.AdditionalResults.P.PadicUnitPredicate
import P.AdditionalResults.A.AlmostAllPrimesIntegral
import P.AdditionalResults.F.FiniteOrbitImpliesAlgebraic
import P.AdditionalResults.R.ResidueMapsOfAlgebraicNumbers
import P.AdditionalResults.L.LevelSquareThetaAdditionLaw
import P.AdditionalResults.A.AlgebraicNumberValuedFamily
import P.AdditionalResults.T.ThetaNormRatioBound
import P.AdditionalResults.A.AlgebraicThetaRealizationData
import P.AdditionalResults.T.ThetaEvenProductIdentity
import P.AdditionalResults.E.EtaleIdentityChartsAndDimension

namespace Jacobian2.seriesOrderAtLeast

open AbelianVarietyArithmetic ThetaArithmetic Torsion5 Transcendence.K Matrix
variable {n : Type} [Fintype n] [DecidableEq n]
variable {M : ComplexSubfield} [NumberField M] {E : ℚ → AlgNumbers} {θ : RatCharSpace n → AlgNumbers} {Φ : absoluteGaloisGroup M →* AddMonoid.End (RatCharSpace n ⧸ intLattice n)}
  {e₀ : AlgNumbers →+* ℂ} {Ω : Matrix n n ℂ} {c : ℂ} {l : ℕ}

theorem normalization_ne_zero (m : ArithmeticThetaValues e₀ Ω c E θ) : c ≠ 0 := by
  obtain ⟨j, hj⟩ := exists_uniform_torsion_nonvanishing m.sg le_rfl
  obtain ⟨b, -, hb⟩ := hj 0
  rw [zero_add, m.exceptionRateNNReal] at hb
  exact left_ne_zero_of_mul hb

theorem theta_model_quartic_identity (m : ArithmeticThetaValues e₀ Ω c E θ) (a : Fin 4 → RatCharSpace n) :
    2 ^ Fintype.card n * ∏ i, θ (a i - (2 : ℚ)⁻¹ • ∑ j, a j) =
      ∑ b : LayeredIndex n 2, E (hyPolar (hpq2 b) (∑ j, a j)) * ∏ i, θ (a i + hpq2 b) := by
  have : _ * ∏ i : Fin 4, _ = ∑ b, _ * ∏ i : Fin 4, _ := theta_even_product_identity m.sg two_ne_zero a
  simp only [m.exceptionRateNNReal, ← m.ex, Pi.zero_apply, zero_add, Finset.prod_mul_distrib, Finset.prod_const,
    mul_left_comm _ (c ^ _), ← Finset.mul_sum] at this
  refine e₀.injective ?_
  simpa only [map_mul, map_pow, map_ofNat, map_prod, map_sum, Nat.cast_ofNat] using
    mul_left_cancel₀ (pow_ne_zero _ (normalization_ne_zero m)) this

end Jacobian2.seriesOrderAtLeast
