/- Reading edition
Clear denominators and use trace integrality to pass to the generic fibre. Obtain either an independent
polynomial family bounded at infinity or two independent generic differentials at infinity.
-/

module
public import P.Arithmetic.G.GenericFiberFieldPowerBasis

@[expose] public section

noncomputable section
namespace ArithmeticCore.Deduction2.RationalValues2
open Polynomial IntermediateField

namespace IntegralToGenericFiberDichotomy

section Cases
variable {f : BivariateRatPolynomial}

theorem derivative_image_ne_zero (hd : 1 ≤ f.natDegree) : ι (derivative f) ≠ 0 := by
  rw [ι, ne_eq, map_eq_zero_iff _ (IsFractionRing.injective BivariateRatPolynomial E)]
  intro h
  have := derivative_eq_zero.1 h
  omega

theorem clear_integral_denominator_in_f {z : E} (hz : IsIntegral (Algebra.adjoin (ℚ⟮ι f⟯) {ι (C X)}) z) :
    ∃ c ∈ polynomialsInF f, c ≠ 0 ∧ ∃ g : BivariateRatPolynomial, algebraMap BivariateRatPolynomial E g = c * z := by
  obtain ⟨p, hp, hpz⟩ := hz
  set q : E[X] := p.map (algebraMap (Algebra.adjoin (ℚ⟮ι f⟯) {ι (C X)}) E) with hqDef
  have hq : q.Monic := hp.map _
  have hden : ∀ i ∈ Finset.range (q.natDegree + 1),
      HasDenominator (polynomialsInF f) binaryPolynomialRange (q.coeff i) := by
    intro i _
    rw [hqDef, coeff_map]
    exact has_denominator_of_mem_xy_algebra f (Algebra.adjoin_mono (Set.singleton_subset_iff.2 (Set.mem_insert _ _))
      (p.coeff i).2)
  obtain ⟨c, hc, hc0, hcSpec⟩ := HasDenominator.exists_common_denominator (polynomialsInF_le_binaryRange f) _ _ hden
  have hlift : q.scaleRoots c ∈ lifts (algebraMap BivariateRatPolynomial E) := by
    rw [lifts_iff_coeff_lifts]
    intro n
    rw [coeff_scaleRoots]
    rcases lt_trichotomy n q.natDegree with h | h | h
    · obtain ⟨e, he⟩ : ∃ e, q.natDegree - n = e + 1 := ⟨q.natDegree - n - 1, by omega⟩
      have e2 : q.coeff n * c ^ (q.natDegree - n) = c ^ e * (c * q.coeff n) := by
        rw [he]
        ring
      rw [e2]
      exact RingHom.mem_range.1 (binaryPolynomialRange.mul_mem
        (binaryPolynomialRange.pow_mem (polynomialsInF_le_binaryRange f hc) e)
        (hcSpec n (Finset.mem_range.2 (by omega))))
    · rw [h, hq.coeff_natDegree, Nat.sub_self, pow_zero, mul_one]
      exact ⟨1, map_one _⟩
    · rw [coeff_eq_zero_of_natDegree_lt h, zero_mul]
      exact ⟨0, map_zero _⟩
  obtain ⟨Q, hQ, -, hQMonic⟩ := lifts_and_natDegree_eq_and_monic hlift ((monic_scaleRoots_iff c).2 hq)
  have hqz : eval₂ (RingHom.id E) z q = 0 := by
    rw [hqDef, eval₂_map, RingHom.id_comp]
    exact hpz
  have hint : IsIntegral BivariateRatPolynomial (c * z) := by
    refine ⟨Q, hQMonic, ?_⟩
    rw [← eval_map, hQ]
    simpa using scaleRoots_eval₂_eq_zero (RingHom.id E) (s := c) hqz
  obtain ⟨g, hg⟩ := IsIntegrallyClosed.isIntegral_iff.1 hint
  exact ⟨c, hc, hc0, g, hg⟩

theorem mem_of_integral_over_inverse_chart (O : ValuationSubring E) (hk : ∀ c ∈ ℚ⟮ι f⟯, c ∈ O)
    (hx : ι (C X) ∉ O) {z : E} (hz : IsIntegral (Algebra.adjoin (ℚ⟮ι f⟯) {(ι (C X))⁻¹}) z) :
    z ∈ O := by
  have hinv : (ι (C X))⁻¹ ∈ O := (O.mem_or_inv_mem _).resolve_left hx
  have hAdjoinMem : ∀ w ∈ Algebra.adjoin (ℚ⟮ι f⟯) {(ι (C X))⁻¹}, w ∈ O := by
    intro w hw
    induction hw using Algebra.adjoin_induction with
    | mem w hw =>
      rw [Set.mem_singleton_iff.1 hw]
      exact hinv
    | algebraMap c => exact hk _ c.2
    | add _ _ _ _ h1 h2 => exact add_mem h1 h2
    | mul _ _ _ _ h1 h2 => exact mul_mem h1 h2
  let ρ : Algebra.adjoin (ℚ⟮ι f⟯) {(ι (C X))⁻¹} →+* O :=
    (algebraMap _ E).codRestrict O.toSubring (fun w => hAdjoinMem w w.2)
  obtain ⟨p, hp, hpz⟩ := hz
  have hint : IsIntegral O z := by
    refine ⟨p.map ρ, hp.map ρ, ?_⟩
    rw [eval₂_map]
    exact hpz
  obtain ⟨w, hw⟩ := IsIntegrallyClosed.isIntegral_iff.1 hint
  rw [← hw]
  exact w.2

theorem exists_polynomial_family_at_infinity (n : ℕ) (hn : n = f.natDegree) (φ : Fin n → E)
    (hli : LinearIndependent (ℚ⟮ι f⟯) φ) (hx : ∃ i, φ i = ι (C X))
    (hint : ∀ i, IsIntegral (Algebra.adjoin (ℚ⟮ι f⟯) {ι (C X)}) (φ i) ∧
      IsIntegral (Algebra.adjoin (ℚ⟮ι f⟯) {(ι (C X))⁻¹}) (φ i / ι (C X))) :
    ∃ φ', IsIndependentFamilyBoundedAtInfinity f φ' := by
  subst hn
  have key : ∀ i, ∃ c : E, c ∈ polynomialsInF f ∧ c ≠ 0 ∧ ∃ g : BivariateRatPolynomial, algebraMap BivariateRatPolynomial E g = c * φ i ∧
      (φ i = ι (C X) → g = C X) := by
    intro i
    by_cases h : φ i = ι (C X)
    · exact ⟨1, (polynomialsInF f).one_mem, one_ne_zero, C X, by rw [one_mul, h]; rfl, fun _ => rfl⟩
    · obtain ⟨c, hc, hc0, g, hg⟩ := clear_integral_denominator_in_f (hint i).1
      exact ⟨c, hc, hc0, g, hg, fun h' => absurd h' h⟩
  choose c hc hc0 g hg hgx using key
  refine ⟨g, ?_, ?_, ?_⟩
  · let w : Fin f.natDegree → (ℚ⟮ι f⟯)ˣ := fun i =>
      Units.mk0 ⟨c i, mem_adjoin_of_mem_polynomialsInF f (hc i)⟩
        (fun h0 => hc0 i (congrArg Subtype.val h0))
    convert hli.units_smul w using 1
    funext i
    rw [Pi.smul_apply', Units.smul_def, Units.val_mk0, Algebra.smul_def,
      IntermediateField.algebraMap_apply]
    exact hg i
  · obtain ⟨i, hi⟩ := hx
    exact ⟨i, hgx i hi⟩
  · intro i O hO
    have e : ι (g i) / ι (C X) = c i * (φ i / ι (C X)) := by
      rw [← mul_div_assoc]
      exact congrArg (· / ι (C X)) (hg i)
    rw [e]
    exact mul_mem (hO.1 _ (mem_adjoin_of_mem_polynomialsInF f (hc i)))
      (mem_of_integral_over_inverse_chart O hO.1 hO.2 (hint i).2)

theorem minpoly_div_coeff_mem_adjoin (hf : f.Monic) (hd : 1 ≤ f.natDegree) (i : ℕ) :
    (minpolyDiv (genericBaseField f) (ι X)).coeff i ∈ Algebra.adjoin (ℚ⟮ι f⟯) {ι (C X), ι X} := by
  have hy : ι X ∈ Algebra.adjoin (ℚ⟮ι f⟯) {ι (C X), ι X} :=
    Algebra.subset_adjoin (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  have hCoeffMem : ∀ j, algebraMap (genericBaseField f) E ((minpoly (genericBaseField f) (ι X)).coeff (j + 1)) ∈
      Algebra.adjoin (ℚ⟮ι f⟯) {ι (C X), ι X} := by
    intro j
    rw [minpoly_x_eq_generic_fiber_polynomial hf hd, genericFiberPolynomial, coeff_sub, coeff_C_succ, sub_zero, coeff_map]
    exact Algebra.adjoin_mono (Set.singleton_subset_iff.2 (Set.mem_insert _ _)) (map_C_mem_adjoin_x f _)
  by_contra H
  have : ∀ j, (minpolyDiv (genericBaseField f) (ι X)).coeff (i + j) ∉
      Algebra.adjoin (ℚ⟮ι f⟯) {ι (C X), ι X} := by
    intro j
    induction j with
    | zero => exact H
    | succ j IH =>
      intro H'
      apply IH
      rw [coeff_minpolyDiv]
      exact add_mem (hCoeffMem _) (mul_mem H' hy)
  apply this ((minpolyDiv (genericBaseField f) (ι X)).natDegree + 1)
  rw [coeff_eq_zero_of_natDegree_lt (by omega)]
  exact zero_mem _

theorem clear_trace_dual_derivative_den (hf : f.Monic) (hd : 1 ≤ f.natDegree) (α : E)
    (hα : ∀ g : E, IsIntegral (Algebra.adjoin (ℚ⟮ι f⟯) {ι (C X)}) g →
      (Algebra.trace (genericBaseField f) E (α * g) : E) ∈ Algebra.adjoin (ℚ⟮ι f⟯) {ι (C X)}) :
    ∃ c ∈ polynomialsInF f, c ≠ 0 ∧ ∃ A : BivariateRatPolynomial, algebraMap BivariateRatPolynomial E A = c * (α * ι (derivative f)) := by
  have : FiniteDimensional (genericBaseField f) E := (genericFiberPowerBasis hf hd).finite
  have hfy := derivative_image_ne_zero hd
  have hF : aeval (ι X) (derivative (minpoly (genericBaseField f) (ι X))) = ι (derivative f) := by
    rw [minpoly_x_eq_generic_fiber_polynomial hf hd, genericFiberPolynomial, derivative_sub, derivative_C, sub_zero, derivative_map,
      aeval_def,
      eval₂_map]
    exact eval2_iota_X _
  have hAlphaMul : α * ι (derivative f) = ∑ i : Fin (genericFiberPowerBasis hf hd).dim,
      (Algebra.trace (genericBaseField f) E (α * ι X ^ (i : ℕ)) : E) *
        (minpolyDiv (genericBaseField f) (ι X)).coeff (i : ℕ) := by
    conv_lhs => rw [← (genericFiberPowerBasis hf hd).basis.traceDual.sum_repr α]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Module.Basis.traceDual_repr_apply, Module.Basis.traceDual_powerBasis_eq,
      Algebra.traceForm_apply, PowerBasis.coe_basis, generic_fiber_power_basis_gen, hF, Algebra.smul_def,
      IntermediateField.algebraMap_apply]
    field_simp
  have hmem : α * ι (derivative f) ∈ Algebra.adjoin (ℚ⟮ι f⟯) {ι (C X), ι X} := by
    rw [hAlphaMul]
    refine Subalgebra.sum_mem _ fun i _ => mul_mem ?_ (minpoly_div_coeff_mem_adjoin hf hd i)
    exact Algebra.adjoin_mono (Set.singleton_subset_iff.2 (Set.mem_insert _ _))
      (hα _ ((y_integral_over_x_algebra hf hd).pow _))
  obtain ⟨c, hc, hc0, hMemRange⟩ := has_denominator_of_mem_xy_algebra f hmem
  obtain ⟨A, hA⟩ := RingHom.mem_range.1 hMemRange
  exact ⟨c, hc, hc0, A, hA⟩

theorem exists_independent_generic_differentials (hf : f.Monic) (hd : 1 ≤ f.natDegree) (α : Fin 2 → E)
    (hli : LinearIndependent (ℚ⟮ι f⟯) α)
    (h : ∀ i, (∀ g : E, IsIntegral (Algebra.adjoin (ℚ⟮ι f⟯) {ι (C X)}) g →
      (Algebra.trace (genericBaseField f) E (α i * g) : E) ∈ Algebra.adjoin (ℚ⟮ι f⟯) {ι (C X)}) ∧
      ∀ O : ValuationSubring E, (∀ c : ℚ⟮ι f⟯, algebraMap (ℚ⟮ι f⟯) E c ∈ O) → ι (C X) ∉ O →
        O.valuation (ι (C X) * α i) < 1) :
    ∃ A : Fin 2 → BivariateRatPolynomial, LinearIndependent (ℚ⟮ι f⟯) (fun i => ι (A i)) ∧
      ∀ i, GenericDifferentialAtInfinity f (A i) := by
  choose c hc hc0 A hA using fun i => clear_trace_dual_derivative_den hf hd (α i) (h i).1
  have hfy := derivative_image_ne_zero hd
  refine ⟨A, ?_, fun i O hO => ?_⟩
  · let w : Fin 2 → (ℚ⟮ι f⟯)ˣ := fun i =>
      Units.mk0 ⟨c i, mem_adjoin_of_mem_polynomialsInF f (hc i)⟩
        (fun h0 => hc0 i (congrArg Subtype.val h0))
    have hKerBot : LinearMap.ker (LinearMap.mulRight (ℚ⟮ι f⟯) (ι (derivative f))) = ⊥ :=
      LinearMap.ker_eq_bot.2 (mul_left_injective₀ hfy)
    convert (hli.units_smul w).map' _ hKerBot using 1
    funext i
    rw [Function.comp_apply, LinearMap.mulRight_apply, Pi.smul_apply', Units.smul_def,
      Units.val_mk0, Algebra.smul_def, IntermediateField.algebraMap_apply]
    change algebraMap BivariateRatPolynomial E (A i) = _
    rw [hA, mul_assoc]
  · have e : ι (C X) * ι (A i) / ι (derivative f) = c i * (ι (C X) * α i) := by
      change ι (C X) * algebraMap BivariateRatPolynomial E (A i) / ι (derivative f) = _
      rw [hA]
      field_simp
    rw [e, map_mul]
    calc O.valuation (c i) * O.valuation (ι (C X) * α i)
        ≤ 1 * O.valuation (ι (C X) * α i) :=
          mul_le_mul_left (O.valuation_le_one ⟨_, hO.1 _ (mem_adjoin_of_mem_polynomialsInF f (hc i))⟩) _
      _ < 1 := by
          rw [one_mul]
          exact (h i).2 O (fun c => hO.1 _ c.2) hO.2

end Cases

end IntegralToGenericFiberDichotomy

open IntegralToGenericFiberDichotomy in
theorem integral_to_generic_fiber_dichotomy : IntegralToGenericFiberDichotomy := by
  intro R f hf hd hc
  have hfin : FiniteDimensional (genericBaseField f) E := (genericFiberPowerBasis hf hd).finite
  have hAlgSurj : ∀ z : E, IsAlgebraic (ℚ⟮ι f⟯) z → ∃ c : ℚ⟮ι f⟯, algebraMap (ℚ⟮ι f⟯) E c = z :=
    fun z hz => ⟨⟨z, hc z hz⟩, rfl⟩
  rcases R (ℚ⟮ι f⟯) E (ι (C X)) (x_transcendental_over_f hd) hfin hAlgSurj with ⟨φ, hli, hx, hint⟩ | ⟨α, hli, h⟩
  · exact Or.inl (exists_polynomial_family_at_infinity _ (finrank_generic_base_field_eq_nat_degree hf hd) φ hli hx hint)
  · exact Or.inr (exists_independent_generic_differentials hf hd α hli h)

end ArithmeticCore.Deduction2.RationalValues2
