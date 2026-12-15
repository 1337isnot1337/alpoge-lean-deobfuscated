/- Reading edition
Shows that specialization preserving Riemann–Roch membership transports differential
divisors and identifies reduced pluricanonical spaces in genus and degree at least two.
-/

module
public import P.Arithmetic.D.DivisorSpecializationAndReduction
public import P.Arithmetic.D.DifferentialDivisorParameterChange
public import P.AdditionalResults.C.CanonicalDifferentialDimensions

@[expose] public section

noncomputable section

namespace ArithmeticCore.FrobeniusProjectiveFiltration

open coordinateData.V FunctionFields IntermediateField Module Polynomial

namespace FrobeniusPointReduction

variable {k L hFirstCoord2 ExtendedLabel : Type} [Field k] [Field L] [Algebra k L] [Field hFirstCoord2] [Field ExtendedLabel] [Algebra hFirstCoord2 ExtendedLabel]
  {R : FrobeniusPointReduction k L hFirstCoord2 ExtendedLabel}
variable [IsAlgClosed k] [hasGraphSizeBound k L] [IsAlgClosed hFirstCoord2] [hasGraphSizeBound hFirstCoord2 ExtendedLabel]

variable {sp : Place2 k L → Place2 hFirstCoord2 ExtendedLabel} {z : L}

theorem preservesStageValues.differential_divisor_reduction (homogeneous_eq_span_variable_pow : R.preservesStageValues sp) (h : R.IsGoodReduction) (hz : R.IsSeparatingReduction z) :
    differentialDivisor hFirstCoord2 (R.localBallFamily z) = (differentialDivisor k z).mapDomain sp := by
  classical
  have hzs := hz.isSeparating
  have hzb := hz.reductionCondition
  refine divisor_eq_of_le_of_degree_ge (fun Q => ?_) ?_
  swap
  · rw [degree_map_domain2, (canonical_degree_and_dimension hzs).1, (canonical_degree_and_dimension hzb).1, h.genus_eq_sum_basis_degrees_sub_one]
  obtain ⟨x, hx⟩ := h.exists_base_element
  obtain ⟨t, ht, hQLe2⟩ : ∃ t, R.IsGoodReductionParameter t ∧ Q.1 (R.localBallFamily t) ≤ 1 := by
    rcases le_total (Q.1 (R.localBallFamily x)) 1 with hle | hle
    · exact ⟨x, hx, hle⟩
    · refine ⟨x⁻¹, hx.inv2, ?_⟩
      rw [reduce_inv, map_inv₀]
      exact inv_le_one_of_one_le₀ hle
  obtain ⟨m₀, hm₀⟩ := eventually_exists_simple_zero_section ht.transcendental hQLe2
  obtain ⟨m₁, hm₁⟩ := ht.exists_lift_riemannRoch h.genus_eq_sum_basis_degrees_sub_one
  obtain ⟨b, hbL, hNonneg6, hqAux5, -⟩ := hm₀ (max m₀ m₁) (le_max_left _ _) ∅
  obtain ⟨a, hLimitEq, haCondition, hab⟩ := hm₁ (max m₀ m₁) (le_max_right _ _) b hbL
  set m := max m₀ m₁
  have hE : (0 : Divisor3 k L) ≤ m • (principalDivisorOfFunction k t)⁻ := nsmul_nonneg (negPart_nonneg _) m
  have hd := homogeneous_eq_span_variable_pow _ _ (deriv_mem_differential_add_twice hzs hE hLimitEq)
  rw [hz.mapDeriv a haCondition, hab] at hd
  obtain ⟨hdNonneg, hDvd2⟩ := deriv_order_of_order_one hzb hqAux5
  have hQ := (mem_riemann_roch_iff_neg_le_order hdNonneg).1 hd Q
  rw [hDvd2] at hQ
  have hUpperEstimate : ((2 • m • (principalDivisorOfFunction k t)⁻).mapDomain sp) Q = 0 := by
    rw [Finsupp.mapDomain_smul, Finsupp.mapDomain_smul, ← homogeneous_eq_span_variable_pow.pole_divisor_reduce_eq ht]
    simp [(pole_divisor_eq_zero_iff).2 hQLe2]
  rw [Finsupp.mapDomain_add, Finsupp.add_apply, hUpperEstimate, add_zero] at hQ
  linarith

theorem preservesStageValues.residue_pluricanonical_eq_stage (homogeneous_eq_span_variable_pow : R.preservesStageValues sp) (h : R.IsGoodReduction) (hz : R.IsSeparatingReduction z)
    (n : ℕ) : pluricanonicalSpace hFirstCoord2 (R.localBallFamily z) n = combinedStageValue (((n : ℤ) • differentialDivisor k z).mapDomain sp) := by
  rw [pluricanonicalSpace, homogeneous_eq_span_variable_pow.differential_divisor_reduction h hz, Finsupp.mapDomain_smul]

omit [IsAlgClosed hFirstCoord2] [hasGraphSizeBound hFirstCoord2 ExtendedLabel] in
theorem two_genus_le_pluricanonical_degree (hz : isSeparatingParameter k z) {n : ℕ} (hn : 2 ≤ n) (hg : 2 ≤ genus2 k L) :
    2 * (genus2 k L : ℤ) ≤ ((n : ℤ) • differentialDivisor k z).degree := by
  rw [map_zsmul, (canonical_degree_and_dimension hz).1, smul_eq_mul]
  have hn' : (2 : ℤ) ≤ n := by exact_mod_cast hn
  have hg' : (2 : ℤ) ≤ genus2 k L := by exact_mod_cast hg
  nlinarith

theorem preservesStageValues.reduced_pluricanonical_space_eq (homogeneous_eq_span_variable_pow : R.preservesStageValues sp) (h : R.IsGoodReduction) (hz : R.IsSeparatingReduction z)
    {n : ℕ} (hn : 2 ≤ n) (hg : 2 ≤ genus2 k L) :
    R.reducedSubmodule (pluricanonicalSpace k z n) = pluricanonicalSpace hFirstCoord2 (R.localBallFamily z) n := by
  rw [pluricanonicalSpace, homogeneous_eq_span_variable_pow.reduced_riemann_roch_eq h ((two_genus_le_pluricanonical_degree hz.isSeparating hn hg).trans' (by omega)),
    ← homogeneous_eq_span_variable_pow.residue_pluricanonical_eq_stage h hz n, pluricanonicalSpace]

end FrobeniusPointReduction

end ArithmeticCore.FrobeniusProjectiveFiltration
