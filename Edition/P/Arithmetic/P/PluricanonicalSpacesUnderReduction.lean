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

variable {k L residueField6 boundedField : Type} [Field k] [Field L] [Algebra k L] [Field residueField6] [Field boundedField] [Algebra residueField6 boundedField]
  {R : FrobeniusPointReduction k L residueField6 boundedField}
variable [IsAlgClosed k] [hasGraphSizeBound k L] [IsAlgClosed residueField6] [hasGraphSizeBound residueField6 boundedField]

variable {sp : Place2 k L → Place2 residueField6 boundedField} {z : L}

theorem preservesStageValues.differential_divisor_reduction (hStage12 : R.preservesStageValues sp) (h : R.IsGoodReduction) (hz : R.IsSeparatingReduction z) :
    differentialDivisor residueField6 (R.residueMap8 z) = (differentialDivisor k z).mapDomain sp := by
  classical
  have hzs := hz.isSeparating
  have hzb := hz.reductionCondition
  refine divisor_eq_of_le_of_degree_ge (fun Q => ?_) ?_
  swap
  · rw [degree_map_domain2, (degree_and_dimension_differentialDivisor hzs).1, (degree_and_dimension_differentialDivisor hzb).1, h.genusEq]
  obtain ⟨x, hx⟩ := h.exists_base_element
  obtain ⟨t, ht, hQValLeOne⟩ : ∃ t, R.IsGoodReductionParameter t ∧ Q.1 (R.residueMap8 t) ≤ 1 := by
    rcases le_total (Q.1 (R.residueMap8 x)) 1 with hle | hle
    · exact ⟨x, hx, hle⟩
    · refine ⟨x⁻¹, hx.inv2, ?_⟩
      rw [reduce_inv, map_inv₀]
      exact inv_le_one_of_one_le₀ hle
  obtain ⟨m₀, hm₀⟩ := eventually_exists_simple_zero_section ht.transcendental hQValLeOne
  obtain ⟨m₁, hm₁⟩ := ht.exists_lift_riemannRoch h.genusEq
  obtain ⟨b, hbL, hbCond, hbSpec, -⟩ := hm₀ (max m₀ m₁) (le_max_left _ _) ∅
  obtain ⟨a, haL, haCond, hab⟩ := hm₁ (max m₀ m₁) (le_max_right _ _) b hbL
  set m := max m₀ m₁
  have hE : (0 : Divisor3 k L) ≤ m • (principalDivisorOfFunction k t)⁻ := nsmul_nonneg (negPart_nonneg _) m
  have hd := hStage12 _ _ (deriv_mem_differential_add_twice hzs hE haL)
  rw [hz.mapDeriv a haCond, hab] at hd
  obtain ⟨hLeft, hRight⟩ := deriv_order_of_order_one hzb hbSpec
  have hQ := (mem_riemann_roch_iff_neg_le_order hLeft).1 hd Q
  rw [hRight] at hQ
  have hMapDomainZero : ((2 • m • (principalDivisorOfFunction k t)⁻).mapDomain sp) Q = 0 := by
    rw [Finsupp.mapDomain_smul, Finsupp.mapDomain_smul, ← hStage12.pole_divisor_reduce_eq ht]
    simp [(pole_divisor_eq_zero_iff).2 hQValLeOne]
  rw [Finsupp.mapDomain_add, Finsupp.add_apply, hMapDomainZero, add_zero] at hQ
  linarith

theorem preservesStageValues.residue_pluricanonical_eq_stage (hStage12 : R.preservesStageValues sp) (h : R.IsGoodReduction) (hz : R.IsSeparatingReduction z)
    (n : ℕ) : pluricanonicalSpace residueField6 (R.residueMap8 z) n = combinedStageValue (((n : ℤ) • differentialDivisor k z).mapDomain sp) := by
  rw [pluricanonicalSpace, hStage12.differential_divisor_reduction h hz, Finsupp.mapDomain_smul]

omit [IsAlgClosed residueField6] [hasGraphSizeBound residueField6 boundedField] in
theorem two_genus_le_pluricanonical_degree (hz : IsSeparatingElement k z) {n : ℕ} (hn : 2 ≤ n) (hg : 2 ≤ genus2 k L) :
    2 * (genus2 k L : ℤ) ≤ ((n : ℤ) • differentialDivisor k z).degree := by
  rw [map_zsmul, (degree_and_dimension_differentialDivisor hz).1, smul_eq_mul]
  have hn' : (2 : ℤ) ≤ n := by exact_mod_cast hn
  have hg' : (2 : ℤ) ≤ genus2 k L := by exact_mod_cast hg
  nlinarith

theorem preservesStageValues.reduced_pluricanonical_space_eq (hStage12 : R.preservesStageValues sp) (h : R.IsGoodReduction) (hz : R.IsSeparatingReduction z)
    {n : ℕ} (hn : 2 ≤ n) (hg : 2 ≤ genus2 k L) :
    R.reducedSubmodule (pluricanonicalSpace k z n) = pluricanonicalSpace residueField6 (R.residueMap8 z) n := by
  rw [pluricanonicalSpace, hStage12.reduced_riemann_roch_eq h ((two_genus_le_pluricanonical_degree hz.isSeparating hn hg).trans' (by omega)),
    ← hStage12.residue_pluricanonical_eq_stage h hz n, pluricanonicalSpace]

end FrobeniusPointReduction

end ArithmeticCore.FrobeniusProjectiveFiltration
