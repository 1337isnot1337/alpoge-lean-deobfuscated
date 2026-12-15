/- Reading edition
Uses the geometric torsion product identity and a local integrality condition on j to
bound the prime by 144 times the field degree plus one under the stated hypotheses.
-/

module
public import P.Consequences.T.TorsionProductVanishingOrdersPart3
public import P.Consequences.G.GaloisRealizationOfScalarTorsionPart3
public import P.Consequences.S.ScalarTorsionAtPrimesAbovePPart3
public import P.Consequences.I.InertiaPrimeValuationBoundPart3
public import P.Consequences.P.PrimeVanishingOrderDegreeBoundPart3

@[expose] public section

namespace ArithmeticResults

open IsDedekindDomain NumberField WeierstrassCurve Module

theorem prime_bound_of_integral_j (hTorsionProduct5 : GeometricTorsionProductIdentity) : ScalarTorsionPrimeBound := by
  intro F _ _ W p v hΔ hp hvAux hj hRest
  have hd : 1 ≤ finrank ℚ F := Module.finrank_pos
  rcases lt_or_ge p 5 with hpCase | hpCase
  · omega
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨e, he, hs⟩ := hRest
  obtain ⟨ρ, hρ, hsum⟩ := exists_torsion_products_order_sum hTorsionProduct5 W p hΔ (by omega) e he hs
  obtain ⟨u, hu⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap F (AlgebraicClosure F) W.Δ)
    (by norm_num : 0 < 12)
  obtain ⟨L, _, _, _, _, ι, discRoot, eL, hIotaU, hHeightMap, hExpSpec, hsL⟩ :=
    exists_galois_scalar_torsion_model F W p e he.1 hs u
  have hinj : Function.Injective ι := ι.toRingHom.injective
  have hRootPow : discRoot ^ 12 = algebraMap F L W.Δ := by
    apply hinj
    rw [map_pow, hIotaU, hu, AlgHom.commutes]
  have hRhoEq : ∀ c, algebraMap F L (ρ c) = normalizedTorsionProduct (W.baseChange L) p (eL (projectiveLineRep p c)) := by
    intro c
    apply hinj
    rw [AlgHom.commutes, hρ c, ← hHeightMap, point_op_comm_baseChange_map F L (AlgebraicClosure F) W ι p]
  obtain ⟨P, W', e', hD⟩ :=
    scalar_torsion_at_prime_above_p W hΔ p hpCase v hvAux hj discRoot hRootPow eL hExpSpec hsL ρ hRhoEq (hsum v)
  have hDBound := prime_le_24_mul_valuation_add_one hD
  have hOrderBound := (prime_vanishing_order_bounds v hp hvAux).2
  have : (p : ℤ) ≤ 144 * (finrank ℚ F : ℤ) + 1 := by omega
  exact_mod_cast this

end ArithmeticResults
