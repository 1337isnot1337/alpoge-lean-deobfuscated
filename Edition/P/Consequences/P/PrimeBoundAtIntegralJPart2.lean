/- Reading edition
Uses the geometric torsion product identity and a local integrality condition on j to
bound the prime by 144 times the field degree plus one under the stated hypotheses.
-/

module
public import P.Consequences.T.TorsionProductVanishingOrdersPart2
public import P.Consequences.G.GaloisRealizationOfScalarTorsionPart2
public import P.Consequences.S.ScalarTorsionAtPrimesAbovePPart2
public import P.Consequences.I.InertiaPrimeValuationBoundPart2
public import P.Consequences.P.PrimeVanishingOrderDegreeBoundPart2

@[expose] public section

namespace ArithmeticResults

open IsDedekindDomain NumberField WeierstrassCurve Module

theorem prime_bound_of_integral_j (hTB : GeometricTorsionProductIdentity) : ScalarTorsionPrimeBound := by
  intro F _ _ W p v hΔ hp hvAux6 hj hFourK
  have hd : 1 ≤ finrank ℚ F := Module.finrank_pos
  rcases lt_or_ge p 5 with hFifth | hFifth
  · omega
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨e, he, hs⟩ := hFourK
  obtain ⟨ρ, hρ, hsum⟩ := exists_torsion_products_order_sum hTB W p hΔ (by omega) e he hs
  obtain ⟨u, hu⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap F (AlgebraicClosure F) W.Δ)
    (by norm_num : 0 < 12)
  obtain ⟨L, _, _, _, _, ι, hLAux, eL, hIotaU2, hMapEq12, hExpAux3, hsL⟩ :=
    exists_galois_scalar_torsion_model F W p e he.1 hs u
  have hinj : Function.Injective ι := ι.toRingHom.injective
  have hLogLeL : hLAux ^ 12 = algebraMap F L W.Δ := by
    apply hinj
    rw [map_pow, hIotaU2, hu, AlgHom.commutes]
  have hRhoLe8 : ∀ c, algebraMap F L (ρ c) = normalizedTorsionProduct (W.baseChange L) p (eL (projectiveLineRep p c)) := by
    intro c
    apply hinj
    rw [AlgHom.commutes, hρ c, ← hMapEq12, point_op_comm_baseChange_map F L (AlgebraicClosure F) W ι p]
  obtain ⟨P, W', e', hD⟩ :=
    scalar_torsion_at_prime_above_p W hΔ p hFifth v hvAux6 hj hLAux hLogLeL eL hExpAux3 hsL ρ hRhoLe8 (hsum v)
  have hTwentyFour := prime_le_24_mul_valuation_add_one hD
  have hValEq := (prime_vanishing_order_bounds v hp hvAux6).2
  have : (p : ℤ) ≤ 144 * (finrank ℚ F : ℤ) + 1 := by omega
  exact_mod_cast this

end ArithmeticResults
