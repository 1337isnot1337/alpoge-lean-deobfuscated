/- Reading edition
Shows how to normalize a minimal integral family to contain one and have trace-zero
remaining members, and proves that its rescaled members span at infinity.
-/

module
public import P.Consequences.M.MinimalFamilyCoordinateDegreeBound

@[expose] public section

noncomputable section
namespace ArithmeticResults.Curves2.IntegralBasisCharts
open Polynomial IntermediateField Module Finset

variable {k K : Type} [Field k] [Field K] [Algebra k K] {ι : Type} [Fintype ι]

theorem MinimalIntegralFamily.of_sum_le {t : K} {ω ω' : ι → K} (hBelowFind : MinimalIntegralFamily k t ω)
    (hOmega : IntegralSpanningFamily k t ω')
    (hle : ∑ l, integralityExponentAtInfinity k t (ω' l) ≤ ∑ l, integralityExponentAtInfinity k t (ω l)) : MinimalIntegralFamily k t ω' :=
  ⟨hOmega, fun omegaMix h'' => hle.trans (hBelowFind.2 omegaMix h'')⟩

theorem exists_constant_of_pole_order_zero
    (hK : ∀ x : K, IsAlgebraic k x → ∃ c : k, algebraMap k K c = x)
    {t w : K} (ht : Transcendental k t) [FiniteDimensional k⟮t⟯ K]
    (hw : IsIntegral (Algebra.adjoin k {t}) w) (h0 : integralityExponentAtInfinity k t w = 0) :
    ∃ a : k, algebraMap k K a = w := by
  have hB := integral_at_pole_order (ne_zero_of_transcendental ht) hw
  rw [h0, pow_zero, mul_one] at hB
  exact hK w (is_algebraic_of_integral_two_charts ht hw hB)

theorem exists_minimal_family_with_one
    (hK : ∀ x : K, IsAlgebraic k x → ∃ c : k, algebraMap k K c = x)
    {t : K} (ht : Transcendental k t) [FiniteDimensional k⟮t⟯ K]
    (hcard : Fintype.card ι = finrank k⟮t⟯ K) {ω : ι → K} (hBelowFind : MinimalIntegralFamily k t ω)
    (i0 : ι) : ∃ ω' : ι → K, MinimalIntegralFamily k t ω' ∧ ω' i0 = 1 := by
  classical
  obtain ⟨c, hc⟩ := hBelowFind.1.coeffs_eq_zero 1 isIntegral_one
  obtain ⟨relativeMass, hLowerBound⟩ : ∃ relativeMass, c relativeMass ≠ 0 := by
    by_contra imported_bound_spec
    push Not at imported_bound_spec
    simp [imported_bound_spec] at hc
  have hIndexWeightEq := hBelowFind.coordinate_degree_add_pole_order_le hK ht hcard c (D := 0) (by simpa [← hc] using isIntegral_one)
    relativeMass hLowerBound
  obtain ⟨a, ha⟩ := exists_constant_of_pole_order_zero hK ht (hBelowFind.1.integral relativeMass)
    (by omega)
  have hli := hBelowFind.1.linearIndependent_iterates hcard
  have ha0 : a ≠ 0 := by
    rintro rfl
    exact hli.ne_zero relativeMass (by rw [← ha, map_zero])
  have hUpdate : IntegralSpanningFamily k t (Function.update ω relativeMass 1) := by
    convert hBelowFind.1.update_scaled_add_combination relativeMass (inv_ne_zero ha0) 0 using 2
    simp only [← ha, Pi.zero_apply, map_zero, zero_mul, sum_const_zero, add_zero, map_inv₀]
    exact (inv_mul_cancel₀ ((map_ne_zero_iff _ (algebraMap k K).injective).2 ha0)).symm
  have hMinAlong : MinimalIntegralFamily k t (Function.update ω relativeMass 1) := by
    refine hBelowFind.of_le2 hUpdate fun l => ?_
    rcases eq_or_ne l relativeMass with rfl | hl
    · rw [Function.update_self, pole_order_one]
      exact Nat.zero_le _
    · rw [Function.update_of_ne hl]
  refine ⟨Function.update ω relativeMass 1 ∘ Equiv.swap i0 relativeMass,
    hMinAlong.of_sum_le (hUpdate.reindex7 _) ?_, by simp⟩
  exact le_of_eq (Equiv.sum_comp (Equiv.swap i0 relativeMass)
    fun l => integralityExponentAtInfinity k t (Function.update ω relativeMass 1 l))

theorem exists_minimal_family_trace_zero [CharZero k] {t : K} (ht : Transcendental k t)
    [FiniteDimensional k⟮t⟯ K] {ω : ι → K} (hBelowFind : MinimalIntegralFamily k t ω) (i0 : ι)
    (h1 : ω i0 = 1) : ∃ ω' : ι → K, MinimalIntegralFamily k t ω' ∧ ω' i0 = 1 ∧
      ∀ l, l ≠ i0 → Algebra.trace k⟮t⟯ K (ω' l) = 0 := by
  classical
  have hPos12 := ne_zero_of_transcendental ht
  have hp : ∀ l, ∃ p : k[X], ((Algebra.trace k⟮t⟯ K (ω l) : k⟮t⟯) : K) = aeval t p :=
    fun l => exists_trace_eq_aeval_of_integral ht k⟮t⟯ rfl (hBelowFind.1.integral l)
  choose p hp using hp
  have hIndexWeightEq : ∀ l, (p l).natDegree ≤ integralityExponentAtInfinity k t (ω l) := by
    intro l
    have hB := integral_at_pole_order hPos12 (hBelowFind.1.integral l)
    obtain ⟨q, hq⟩ := exists_trace_eq_aeval_of_integral (transcendental_inv ht) k⟮t⟯ (adjoin_simple_inv_eq t).symm hB
    have hmem : t⁻¹ ^ integralityExponentAtInfinity k t (ω l) ∈ k⟮t⟯ :=
      pow_mem (inv_mem (mem_adjoin_simple_self k t)) _
    have hOff2 : ω l * t⁻¹ ^ integralityExponentAtInfinity k t (ω l) =
        (⟨t⁻¹ ^ integralityExponentAtInfinity k t (ω l), hmem⟩ : k⟮t⟯) • ω l := by
      rw [adjoin_field_smul_eq_mul, mul_comm]
    rw [hOff2, LinearMap.map_smul, smul_eq_mul, MulMemClass.coe_mul, hp l] at hq
    apply nat_degree_le_of_aeval_eq_inv_mul_pow ht (q := q)
    rw [← hq, mul_comm _ (aeval t (p l)), mul_assoc, ← mul_pow, inv_mul_cancel₀ hPos12, one_pow,
      mul_one]
  have hnNonneg : (finrank k⟮t⟯ K : k) ≠ 0 := Nat.cast_ne_zero.2 finrank_pos.ne'
  let r : ι → k[X] := fun l => if l = i0 then 0 else -(C ((finrank k⟮t⟯ K : k)⁻¹) * p l)
  have hr0 : r i0 = 0 := by simp [r]
  have hOmega := hBelowFind.1.shearMatrix i0 r hr0
  have hMinAlong := hBelowFind.of_le2 hOmega fun l => by
    apply pole_order_le_of_integral
    rw [add_mul]
    refine (integral_at_pole_order hPos12 (hBelowFind.1.integral l)).add ?_
    refine integral_aeval_mul_inv_pow hPos12 (hBelowFind.1.integral i0) ?_
    rw [h1, pole_order_one, add_zero]
    by_cases hl : l = i0
    · simp [r, hl]
    · simp only [r, hl, ↓reduceIte, natDegree_neg]
      exact (natDegree_C_mul_le _ _).trans (hIndexWeightEq l)
  refine ⟨_, hMinAlong, by simp [hr0, h1], fun l hl => ?_⟩
  apply Subtype.ext
  have hρ : aeval t (r l) * ω i0 =
      algebraMap k⟮t⟯ K ⟨aeval t (r l), aeval_mem_adjoin_field t _⟩ := by
    rw [h1, mul_one]
    rfl
  rw [hρ, map_add, Algebra.trace_algebraMap, AddMemClass.coe_add, hp l]
  have hNCast2 : (finrank k⟮t⟯ K : K) ≠ 0 := by
    have : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
    exact Nat.cast_ne_zero.2 finrank_pos.ne'
  simp only [hl, ↓reduceIte, aeval_neg, map_mul, aeval_C, map_inv₀, map_natCast,
    SetLike.mk_smul_of_tower_mk, smul_neg, nsmul_eq_mul, ZeroMemClass.coe_zero, r]
  rw [← mul_assoc, mul_inv_cancel₀ hNCast2, one_mul, add_neg_cancel]

theorem MinimalIntegralFamily.pole_order_pos_of_ne_one_index
    (hK : ∀ x : K, IsAlgebraic k x → ∃ c : k, algebraMap k K c = x)
    {t : K} (ht : Transcendental k t) [FiniteDimensional k⟮t⟯ K]
    (hcard : Fintype.card ι = finrank k⟮t⟯ K) {ω : ι → K} (hBelowFind : MinimalIntegralFamily k t ω)
    {i0 : ι} (h1 : ω i0 = 1) {l : ι} (hl : l ≠ i0) : 0 < integralityExponentAtInfinity k t (ω l) := by
  classical
  rw [Nat.pos_iff_ne_zero]
  intro h0
  obtain ⟨a, ha⟩ := exists_constant_of_pole_order_zero hK ht (hBelowFind.1.integral l) h0
  have hli := hBelowFind.1.linearIndependent_iterates hcard
  have key := Fintype.linearIndependent_iff.1 hli
    (Pi.single l 1 - Pi.single i0 (algebraMap k k⟮t⟯ a)) ?_ l
  · simp [hl] at key
  · simp only [Pi.sub_apply, sub_smul, Finset.sum_sub_distrib, Pi.single_apply, ite_smul, one_smul,
      zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [h1, ← ha, Algebra.smul_def, mul_one, sub_eq_zero]
    rfl

theorem MinimalIntegralFamily.exists_expansion_at_infinity
    (hK : ∀ x : K, IsAlgebraic k x → ∃ c : k, algebraMap k K c = x)
    {t : K} (ht : Transcendental k t) [FiniteDimensional k⟮t⟯ K]
    (hcard : Fintype.card ι = finrank k⟮t⟯ K) {ω : ι → K} (hBelowFind : MinimalIntegralFamily k t ω)
    {f : K} (hf : IsIntegral (Algebra.adjoin k {t⁻¹}) f) :
    ∃ c : ι → k[X], f = ∑ l, aeval t⁻¹ (c l) * (ω l / t ^ integralityExponentAtInfinity k t (ω l)) := by
  have hPos12 := ne_zero_of_transcendental ht
  obtain ⟨N, hN⟩ : ∃ N, IsIntegral (Algebra.adjoin k {t}) (f * t ^ N) := by
    have h := exists_pow_mul_integral_inv (inv_ne_zero hPos12) hf
    rwa [inv_inv] at h
  obtain ⟨c, hc⟩ := hBelowFind.1.coeffs_eq_zero _ hN
  have hfe : (∑ l, aeval t (c l) * ω l) * t⁻¹ ^ N = f := by
    rw [← hc, mul_assoc, ← mul_pow, mul_inv_cancel₀ hPos12, one_pow, mul_one]
  have hIndexWeightEq := hBelowFind.coordinate_degree_add_pole_order_le hK ht hcard c (D := N) (by rw [hfe]; exact hf)
  refine ⟨fun l => reflect (N - integralityExponentAtInfinity k t (ω l)) (c l), ?_⟩
  rw [← hfe, Finset.sum_mul]
  refine Finset.sum_congr rfl fun l _ => ?_
  by_cases hClosed4 : c l = 0
  · simp [hClosed4]
  have hl := hIndexWeightEq l hClosed4
  rw [← aeval_mul_inv_pow_eq_aeval_reflect3 hPos12 (show (c l).natDegree ≤ N - integralityExponentAtInfinity k t (ω l) by omega)]
  obtain ⟨E, hE⟩ : ∃ E, N = E + integralityExponentAtInfinity k t (ω l) := ⟨N - integralityExponentAtInfinity k t (ω l), by omega⟩
  rw [hE, Nat.add_sub_cancel, pow_add]
  field_simp
  rw [mul_assoc, ← mul_pow, one_div, inv_mul_cancel₀ hPos12, one_pow, mul_one]

end ArithmeticResults.Curves2.IntegralBasisCharts
