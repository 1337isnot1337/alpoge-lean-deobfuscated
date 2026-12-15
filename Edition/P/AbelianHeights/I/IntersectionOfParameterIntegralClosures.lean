/- Reading edition
Uses the valuation criterion for integrality to show that elements integral over both
parameter charts are algebraic over the base field.
-/

import P.AbelianHeights.F.FunctionFieldGaloisCharacters

noncomputable section

namespace ArithmeticCore.AbelianHeights2.ArtinSchreier

open Function

namespace algebraic_of_both_parameter_closures

variable {K : Type} [Field K]

theorem mem_of_isIntegral_of_le2 (V : ValuationSubring K) (R : Subring K) (hR : R ≤ V.toSubring)
    {y : K} (hy : IsIntegral R y) : y ∈ V := by
  have : IsIntegrallyClosedIn V.toSubring K := inferInstanceAs (IsIntegrallyClosedIn V K)
  have h : IsIntegral V.toSubring y := by
    simpa using IsIntegral.map_of_comp_eq (Subring.inclusion hR) (RingHom.id K) (by ext; rfl) hy
  obtain ⟨z, hz⟩ := IsIntegrallyClosedIn.isIntegral_iff.mp h
  rw [← hz]
  exact z.2

theorem algebraic_of_integral_over_base_image (k : Type) [Field k] [Algebra k K] {y : K}
    (hy : IsIntegral (Subring.closure (Set.range (algebraMap k K))) y) : IsAlgebraic k y := by
  obtain ⟨p, hp, he⟩ := hy
  have hsub : Subring.closure (Set.range (algebraMap k K)) ≤ (algebraMap k K).range :=
    Subring.closure_le.mpr fun x hx => hx
  have hl : p.map (Subring.closure (Set.range (algebraMap k K))).subtype ∈
      Polynomial.lifts (algebraMap k K) := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro n
    rw [Polynomial.coeff_map]
    exact hsub (p.coeff n).2
  obtain ⟨q, hq, -, hqm⟩ := Polynomial.lifts_and_degree_eq_and_monic hl (hp.map _)
  refine (IsIntegral.isAlgebraic ⟨q, hqm, ?_⟩)
  rw [← Polynomial.eval_map, hq, Polynomial.eval_map]
  exact he

theorem parameter_closure_le_valuation_ring (k : Type) [Field k] (V : ValuationSubring (algClosureRatFunc k))
    (hk : Set.range (algebraMap k (algClosureRatFunc k)) ⊆ V.toSubring) {u y : algClosureRatFunc k} (hu : u ∈ V)
    (hy : y ∈ integralClosureOver u) : y ∈ V := by
  have hR : (Algebra.adjoin k {u}).toSubring ≤ V.toSubring := by
    rw [Algebra.adjoin_eq_ring_closure, Subring.closure_le]
    rintro x (hx | hx)
    · exact hk hx
    · rw [Set.mem_singleton_iff.mp hx]
      exact hu
  have hy' : IsIntegral (Algebra.adjoin k {u}) y := hy
  exact mem_of_isIntegral_of_le2 V _ hR
    (IsIntegral.map_of_comp_eq (RingHom.id _) (RingHom.id _) (by ext; rfl) hy')

end algebraic_of_both_parameter_closures

theorem algebraic_of_both_parameter_closures : IntegralAtZeroAndInftyConstant := by
  intro k _ y h1 h2
  apply algebraic_of_both_parameter_closures.algebraic_of_integral_over_base_image k
  have hmem : y ∈ (⨅ V : {V : ValuationSubring (algClosureRatFunc k) //
      Set.range (algebraMap k (algClosureRatFunc k)) ⊆ V.toSubring}, V.1.toSubring) := by
    rw [Subring.mem_iInf]
    intro V
    rcases V.1.mem_or_inv_mem (rationalVariable k) with h | h
    · exact algebraic_of_both_parameter_closures.parameter_closure_le_valuation_ring k V.1 V.2 h h1
    · exact algebraic_of_both_parameter_closures.parameter_closure_le_valuation_ring k V.1 V.2 h h2
  rw [iInf_valuationSubring_superset] at hmem
  exact hmem

end ArithmeticCore.AbelianHeights2.ArtinSchreier
