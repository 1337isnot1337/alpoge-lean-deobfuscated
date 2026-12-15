/- Reading edition
Builds valuations on ℂ that act as Gauss valuations on algebraically independent families,
then shows such families are independent, extend the base valuation, and assign base
values to algebraic elements.
-/

module

public import P.AbelianHeights.C.CountingPrerequisiteStatements

@[expose] public section

noncomputable section
namespace ArithmeticCore.AbelianHeights2.UniformExplicitBoundsForm
open ArithmeticCore.AbelianHeights2.Dual IntermediateField
open scoped NNReal

namespace GaussValuation

theorem exists_eq_valuation_of_sum_eq_zero {K : Type} [Field K] (v : Valuation K ℝ≥0) {ι : Type} {s : Finset ι} {t : ι → K}
    (hs : ∑ i ∈ s, t i = 0) (hNonzero : ∃ i ∈ s, t i ≠ 0) :
    ∃ i ∈ s, ∃ j ∈ s, i ≠ j ∧ v (t i) = v (t j) ∧ t i ≠ 0 := by
  classical
  obtain ⟨i₀, hi₀, hiZeroNe⟩ := hNonzero
  obtain ⟨k, hk, hkMax⟩ := Finset.exists_max_image s (fun i => v (t i)) ⟨i₀, hi₀⟩
  have htkNe : t k ≠ 0 := by
    intro h0
    have h := hkMax i₀ hi₀
    rw [h0, map_zero, nonpos_iff_eq_zero, map_eq_zero] at h
    exact hiZeroNe h
  have hSumErase : ∑ i ∈ s.erase k, t i = -t k := by
    rw [← Finset.add_sum_erase s t hk] at hs
    linear_combination hs
  have hEraseNonempty : (s.erase k).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro he
    rw [he, Finset.sum_empty] at hSumErase
    exact htkNe (neg_eq_zero.mp hSumErase.symm)
  obtain ⟨j, hj, hjMax⟩ := Finset.exists_max_image (s.erase k) (fun i => v (t i)) hEraseNonempty
  have hle : v (t k) ≤ v (t j) := by
    have h := v.map_sum_le (s := s.erase k) (f := t) (g := v (t j)) hjMax
    rwa [hSumErase, Valuation.map_neg] at h
  exact ⟨k, hk, j, Finset.mem_of_mem_erase hj, (Finset.ne_of_mem_erase hj).symm,
    le_antisymm hle (hkMax j (Finset.mem_of_mem_erase hj)), htkNe⟩

variable [Algebra AlgebraicNumbers3 ℂ]

theorem exists_algIndependent_complex_family (J : Type) [Finite J] : ∃ T : J → ℂ, AlgebraicIndependent AlgebraicNumbers3 T := by
  obtain ⟨ι, x, hx⟩ := exists_isTranscendenceBasis'.{0} AlgebraicNumbers3 ℂ
  have hQ : Cardinal.mk AlgebraicNumbers3 ≤ Cardinal.aleph0 := by
    simpa using Algebra.IsAlgebraic.cardinalMk_le_max ℚ AlgebraicNumbers3
  have : Infinite ι := by
    by_contra hι
    have : Finite ι := not_infinite_iff_finite.mp hι
    have hC : Cardinal.mk ℂ ≤ Cardinal.aleph0 := by
      rcases isEmpty_or_nonempty ι with hι | hι
      · have : Algebra.IsAlgebraic AlgebraicNumbers3 ℂ := hx.isEmpty_iff_isAlgebraic.mp hι
        exact (Algebra.IsAlgebraic.cardinalMk_le_max AlgebraicNumbers3 ℂ).trans (max_le hQ le_rfl)
      · have h := hx.lift_cardinalMk_eq_max_lift
        simp only [Cardinal.lift_id] at h
        rw [h]
        exact max_le (max_le hQ Cardinal.mk_le_aleph0) le_rfl
    rw [Cardinal.mk_complex] at hC
    exact absurd hC (not_le.mpr Cardinal.aleph0_lt_continuum)
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin J
  exact ⟨x ∘ (Infinite.natEmbedding ι ∘ Fin.val ∘ e),
    hx.1.comp _ ((Infinite.natEmbedding ι).injective.comp (Fin.val_injective.comp e.injective))⟩

theorem exists_normal_form (k : CountingPrerequisites) (extend : ValuationExtendsToComplex) (s : FinitePlace5) (n : ℕ) :
    ∃ (w : Valuation ℂ ℝ≥0) (T : Fin n → ℂ), IsGaussValuationAt2 s w T := by
  obtain ⟨T₀, hT₀⟩ := exists_algIndependent_complex_family (Fin n)
  let F := adjoin AlgebraicNumbers3 (Set.range T₀)
  let T : Fin n → F := fun i => ⟨T₀ i, subset_adjoin _ _ ⟨i, rfl⟩⟩
  have hT : AlgebraicIndependent AlgebraicNumbers3 T := AlgebraicIndependent.of_comp F.val hT₀
  have htop : adjoin AlgebraicNumbers3 (Set.range T) = ⊤ := by
    apply map_injective F.val
    rw [adjoin_map, ← Set.range_comp]
    ext x
    rw [mem_map]
    constructor
    · intro hx
      exact ⟨⟨x, hx⟩, trivial, rfl⟩
    · rintro ⟨y, -, rfl⟩
      exact y.2
  obtain ⟨v, hvSpec⟩ := k.dual_imported_fact AlgebraicNumbers3 F n T s.v hT htop
  obtain ⟨w, hw⟩ := extend F (algebraMap F ℂ) v
  refine ⟨w, T₀, fun P => ?_⟩
  have hP : MvPolynomial.aeval T₀ P = algebraMap F ℂ (MvPolynomial.aeval T P) := by
    rw [← MvPolynomial.aeval_algebraMap_apply]
    rfl
  rw [hP, hw, hvSpec]

variable {s : FinitePlace5} {w : Valuation ℂ ℝ≥0}

theorem isGauss_comp_equiv {n : ℕ} {T : Fin n → ℂ} (h : IsGaussValuationAt2 s w T) {J : Type} (e : J ≃ Fin n) :
    IsGaussValuationAt2 s w (T ∘ e) := by
  classical
  intro P
  rw [← MvPolynomial.aeval_rename, h, MvPolynomial.support_rename_of_injective e.injective, Finset.sup_image]
  refine Finset.sup_congr rfl fun d _ => ?_
  simp [MvPolynomial.coeff_rename_mapDomain _ e.injective]

variable {J : Type} {T : J → ℂ}

theorem exists_value_eq_valuation_aeval (h : IsGaussValuationAt2 s w T) (P : MvPolynomial J AlgebraicNumbers3) : ∃ c, w (MvPolynomial.aeval T P) = s.v c := by
  rw [h]
  rcases P.support.eq_empty_or_nonempty with hP | hP
  · exact ⟨0, by simp [hP]⟩
  · obtain ⟨d, -, hd⟩ := Finset.exists_mem_eq_sup _ hP fun d => s.v (P.coeff d)
    exact ⟨_, hd⟩

theorem exists_base_value_of_mem_adjoin (h : IsGaussValuationAt2 s w T) {x : ℂ} (hx : x ∈ adjoin AlgebraicNumbers3 (Set.range T)) : ∃ c, w x = s.v c := by
  obtain ⟨r, hr, q, hq, rfl⟩ := mem_adjoin_iff_div.mp hx
  rw [Algebra.adjoin_range_eq_range_aeval] at hr hq
  obtain ⟨P, rfl⟩ := hr
  obtain ⟨Q, rfl⟩ := hq
  obtain ⟨a, ha⟩ := exists_value_eq_valuation_aeval h P
  obtain ⟨b, hb⟩ := exists_value_eq_valuation_aeval h Q
  exact ⟨a / b, by rw [map_div₀, map_div₀]; exact congrArg₂ (· / ·) ha hb⟩

theorem exists_base_value_of_algebraic (h : IsGaussValuationAt2 s w T) {y : ℂ} (hy : IsAlgebraicOver T y) : ∃ c, w y = s.v c := by
  by_cases hy0 : y = 0
  · exact ⟨0, by simp [hy0]⟩
  obtain ⟨p, hp0, hpy⟩ := hy
  let t : ℕ → ℂ := fun i => (p.coeff i : ℂ) * y ^ i
  have hsum : ∑ i ∈ Finset.range (p.natDegree + 1), t i = 0 := by
    rw [Polynomial.aeval_eq_sum_range] at hpy
    simpa [t, Algebra.smul_def] using hpy
  have hNonzero : ∃ i ∈ Finset.range (p.natDegree + 1), t i ≠ 0 :=
    ⟨p.natDegree, by simp, mul_ne_zero (by simpa using hp0) (pow_ne_zero _ hy0)⟩
  obtain ⟨i, -, j, -, hij, heq, hti⟩ := exists_eq_valuation_of_sum_eq_zero w hsum hNonzero
  have hNeZero61 : t j ≠ 0 := by
    rw [← (map_ne_zero w), ← heq, map_ne_zero]
    exact hti
  have hwy : w y ≠ 0 := by rwa [map_ne_zero]
  have key : ∀ i j, i < j → w (t i) = w (t j) → t j ≠ 0 → ∃ c, w y = s.v c := by
    intro i j hlt heq hNeZero61
    have hCoeffNe : (p.coeff j : ℂ) ≠ 0 := left_ne_zero_of_mul hNeZero61
    obtain ⟨a, ha⟩ := exists_base_value_of_mem_adjoin h (p.coeff i).2
    obtain ⟨b, hb⟩ := exists_base_value_of_mem_adjoin h (p.coeff j).2
    have hvbNe : s.v b ≠ 0 := by rw [← hb, map_ne_zero]; exact hCoeffNe
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt hlt
    have hm : m + 1 ≠ 0 := Nat.succ_ne_zero m
    have e1 : s.v a = s.v b * w y ^ (m + 1) := by
      have h2 : s.v a * w y ^ i = s.v b * w y ^ (m + 1) * w y ^ i := by
        simp only [t, map_mul, map_pow, ha, hb] at heq
        rw [heq]
        ring
      exact mul_right_cancel₀ (pow_ne_zero _ hwy) h2
    obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq (a / b) (Nat.pos_of_ne_zero hm)
    refine ⟨r, (pow_left_inj₀ zero_le zero_le hm).mp ?_⟩
    rw [← map_pow s.v, hr, map_div₀, e1, mul_div_cancel_left₀ _ hvbNe]
  rcases lt_or_gt_of_ne hij with hlt | hlt
  · exact key i j hlt heq hNeZero61
  · exact key j i hlt heq.symm hti

theorem algebraic_independent_of_gauss (h : IsGaussValuationAt2 s w T) : AlgebraicIndependent AlgebraicNumbers3 T := by
  classical
  rw [algebraicIndependent_iff]
  intro P hP
  by_contra hNonzero
  obtain ⟨d, hd⟩ := MvPolynomial.ne_zero_iff.mp hNonzero
  have hle := Finset.le_sup (f := fun d => s.v (P.coeff d)) (MvPolynomial.mem_support_iff.mpr hd)
  rw [← h, hP, map_zero, nonpos_iff_eq_zero, map_eq_zero] at hle
  exact hd hle

theorem valuation_algebra_map_eq (h : IsGaussValuationAt2 s w T) (c : AlgebraicNumbers3) : w (algebraMap AlgebraicNumbers3 ℂ c) = s.v c := by
  classical
  by_cases hc : c = 0
  · simp [hc]
  have h1 := h (MvPolynomial.C c)
  rw [MvPolynomial.aeval_C] at h1
  rw [h1]
  simp [MvPolynomial.support_C, hc]

end GaussValuation

theorem GaussValuation.value_le_one_of_isIntegral (s : FinitePlace5) {c : AlgebraicNumbers3} (hc : IsIntegral ℤ c) : s.v c ≤ 1 :=
  (Valuation.integer.integers s.v).mem_of_integral (hc.tower_top (A := s.v.integer))

theorem gauss_valuation_facts_hold : CountingPrerequisites → ValuationExtendsToComplex → GaussValuationTheory := by
  intro k extend _ s J _
  refine ⟨?_, fun w T h => ⟨GaussValuation.algebraic_independent_of_gauss h, GaussValuation.valuation_algebra_map_eq h,
    fun c hc => GaussValuation.value_le_one_of_isIntegral s hc, fun y hy => GaussValuation.exists_base_value_of_algebraic h hy⟩⟩
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin J
  obtain ⟨w, T, hT⟩ := GaussValuation.exists_normal_form k extend s n
  exact ⟨w, T ∘ e, GaussValuation.isGauss_comp_equiv hT e⟩

end ArithmeticCore.AbelianHeights2.UniformExplicitBoundsForm
