/- Reading edition
For nonzero a, c, c - a in 𝓞 F, compares prime valuations to bound the idealLogRadical
sum by finrank ℚ F * logarithmicRadical2 (a/c) + 3 log(absNorm (span {a, c})).
-/

import P.ExplicitBounds.N.NumberFieldReductionParameters
import P.AdditionalResults.A.AbcAndUniformHeightStatements
import Mathlib.Algebra.AffineMonoid.Basic
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal

section

noncomputable section

namespace ArithBounds.NumberFieldReduction2

open NumberField Module IsDedekindDomain

variable {F : Type} [Field F] [NumberField F]

open Classical in
private theorem degree_mul_radical_eq_finset_sum (x : F) {T : Finset (HeightOneSpectrum (𝓞 F))}
    (hT : ∀ v, v.valuation F x ≠ 1 ∨ v.valuation F (x - 1) ≠ 1 → v ∈ T) :
    finrank ℚ F * StatementData.logarithmicRadical2 x = ∑ v ∈ T,
      if v.valuation F x ≠ 1 ∨ v.valuation F (x - 1) ≠ 1 then
        Real.log (Ideal.absNorm v.asIdeal : ℝ) else 0 := by
  rw [StatementData.logarithmicRadical2, mul_div_cancel₀ _ (Nat.cast_ne_zero.2 finrank_pos.ne'),
    finsum_congr fun v ↦ finsum_eq_if]
  refine finsum_eq_sum_of_support_subset _ fun v hvSupp ↦ hT v ?_
  by_contra hb
  exact hvSupp (by simp only [hb, ↓reduceIte])

open Classical in
private theorem idealLogRadical_span_le_sum {y : 𝓞 F} {T : Finset (HeightOneSpectrum (𝓞 F))}
    (hT : ∀ v, y ∈ v.asIdeal → v ∈ T) :
    idealLogRadical (Ideal.span {y}) ≤
      ∑ v ∈ T, if y ∈ v.asIdeal then Real.log (Ideal.absNorm v.asIdeal : ℝ) else 0 := by
  rw [← Finset.sum_filter, idealLogRadical, ← Finset.sum_image (g := HeightOneSpectrum.asIdeal)
    (f := fun P ↦ Real.log (Ideal.absNorm P : ℝ)) fun v _ w _ h ↦ HeightOneSpectrum.ext h]
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun P hP ↦ ?_) fun _ _ _ ↦
    Real.log_natCast_nonneg _
  rw [Multiset.mem_toFinset] at hP
  have hp := UniqueFactorizationMonoid.prime_of_normalized_factor P hP
  have hy := Ideal.dvd_span_singleton.1 (UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hP)
  exact Finset.mem_image.2
    ⟨⟨P, Ideal.isPrime_of_prime hp, hp.ne_zero⟩, Finset.mem_filter.2 ⟨hT _ hy, hy⟩, rfl⟩

open Classical in
private theorem sum_log_prime_norm_le_log_norm {I : Ideal (𝓞 F)} (hI : I ≠ ⊥)
    (T : Finset (HeightOneSpectrum (𝓞 F))) {p : HeightOneSpectrum (𝓞 F) → Prop}
    (hp : ∀ v, p v → I ≤ v.asIdeal) :
    ∑ v ∈ T, (if p v then Real.log (Ideal.absNorm v.asIdeal : ℝ) else 0) ≤
      Real.log (Ideal.absNorm I : ℝ) := by
  have hpos : ∀ v ∈ T.filter p, (0 : ℝ) < Ideal.absNorm v.asIdeal := fun v _ ↦
    Nat.cast_pos.2 (Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.1 v.ne_bot))
  have hdvd : ∏ v ∈ T.filter p, v.asIdeal ∣ I :=
    Finset.prod_dvd_of_coprime (fun v _ w _ hvw ↦ Ideal.isCoprime_iff_sup_eq.2
      (Ideal.IsMaximal.coprime_of_ne v.isMaximal w.isMaximal
        fun h ↦ hvw (HeightOneSpectrum.ext h)))
      fun v hvFilter ↦ Ideal.dvd_iff_le.2 (hp v (Finset.mem_filter.1 hvFilter).2)
  have hle := Nat.le_of_dvd (Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.1 hI))
    (map_dvd Ideal.absNorm hdvd)
  rw [map_prod] at hle
  rw [← Finset.sum_filter, ← Real.log_prod fun v hvFilter ↦ (hpos v hvFilter).ne']
  exact Real.log_le_log (Finset.prod_pos hpos) (by exact_mod_cast hle)

private theorem valuation_fraction_eq_one_iff (v : HeightOneSpectrum (𝓞 F)) {a c : 𝓞 F}
    (hc : c ≠ 0) :
    (v.valuation F ((a : F) / c) = 1 ↔ v.valuation F (a : F) = v.valuation F (c : F)) ∧
    (v.valuation F ((a : F) / c - 1) = 1 ↔
      v.valuation F ((c - a : 𝓞 F) : F) = v.valuation F (c : F)) := by
  have hc' : (c : F) ≠ 0 := by exact_mod_cast hc
  have hc0 : v.valuation F (c : F) ≠ 0 := (Valuation.ne_zero_iff _).2 hc'
  have e : (a : F) / c - 1 = -(((c - a : 𝓞 F) : F) / c) := by
    push_cast
    field_simp
    ring
  rw [e, Valuation.map_neg, map_div₀, map_div₀, div_eq_one_iff_eq hc0, div_eq_one_iff_eq hc0]
  exact ⟨Iff.rfl, Iff.rfl⟩

private theorem valuation_eq_one_iff_notMem2 (v : HeightOneSpectrum (𝓞 F)) (y : 𝓞 F) :
    v.valuation F (y : F) = 1 ↔ y ∉ v.asIdeal :=
  v.valuation_eq_one_iff_notMem

private theorem abc_mem_of_radical_support {v : HeightOneSpectrum (𝓞 F)} {a c : 𝓞 F}
    (hc : c ≠ 0)
    (h : v.valuation F ((a : F) / c) ≠ 1 ∨ v.valuation F ((a : F) / c - 1) ≠ 1) :
    a * (c - a) * c ∈ v.asIdeal := by
  by_contra hn
  simp only [v.isPrime.mul_mem_iff_mem_or_mem, not_or] at hn
  obtain ⟨⟨ha, hb⟩, hc'⟩ := hn
  rw [Ne, Ne, (valuation_fraction_eq_one_iff (a := a) v hc).1, (valuation_fraction_eq_one_iff v hc).2,
    (valuation_eq_one_iff_notMem2 v a).2 ha, (valuation_eq_one_iff_notMem2 v _).2 hb,
    (valuation_eq_one_iff_notMem2 v c).2 hc'] at h
  simp at h

private theorem valuation_ne_of_opposite_membership (v : HeightOneSpectrum (𝓞 F)) {y c : 𝓞 F}
    (h : y ∈ v.asIdeal ↔ c ∉ v.asIdeal) : v.valuation F (y : F) ≠ v.valuation F (c : F) := by
  intro e
  have hy := valuation_eq_one_iff_notMem2 v y
  rw [e, valuation_eq_one_iff_notMem2] at hy
  tauto

theorem sum_idealLogRadical_le_fraction {F : Type} [Field F] [NumberField F] (a c : 𝓞 F) (ha : a ≠ 0)
    (hc : c ≠ 0) (hca : c - a ≠ 0) :
    idealLogRadical (Ideal.span {a}) + idealLogRadical (Ideal.span {c - a}) + idealLogRadical (Ideal.span {c}) ≤
      finrank ℚ F * StatementData.logarithmicRadical2 ((a : F) / c) +
        3 * Real.log (Ideal.absNorm (Ideal.span {a, c}) : ℝ) := by
  classical
  have hI : (Ideal.span {a * (c - a) * c} : Ideal (𝓞 F)) ≠ 0 :=
    mt Ideal.span_singleton_eq_bot.1 (mul_ne_zero (mul_ne_zero ha hca) hc)
  set T := (Ideal.finite_factors hI).toFinset
  have hT : ∀ v : HeightOneSpectrum (𝓞 F), a * (c - a) * c ∈ v.asIdeal → v ∈ T := fun v hProdMem ↦
    (Set.Finite.mem_toFinset _).2 (Ideal.dvd_span_singleton.2 hProdMem)
  have hSpanNeBot : (Ideal.span {a, c} : Ideal (𝓞 F)) ≠ ⊥ := fun h ↦
    hc (Ideal.span_eq_bot.1 h c (by simp))
  have hle := sum_log_prime_norm_le_log_norm hSpanNeBot T (p := fun v ↦ a ∈ v.asIdeal ∧ c ∈ v.asIdeal)
    fun v h ↦ Ideal.span_le.2 (by simp [Set.insert_subset_iff, h.1, h.2])
  rw [degree_mul_radical_eq_finset_sum _ fun v h ↦ hT v (abc_mem_of_radical_support hc h)]
  have h1 := idealLogRadical_span_le_sum (y := a) (T := T) fun v h ↦
    hT v (v.asIdeal.mul_mem_right _ (v.asIdeal.mul_mem_right _ h))
  have h2 := idealLogRadical_span_le_sum (y := c - a) (T := T) fun v h ↦
    hT v (v.asIdeal.mul_mem_right _ (v.asIdeal.mul_mem_left _ h))
  have h3 := idealLogRadical_span_le_sum (y := c) (T := T) fun v h ↦ hT v (v.asIdeal.mul_mem_left _ h)
  refine (add_le_add (add_le_add h1 h2) h3).trans
    ((add_le_add le_rfl (mul_le_mul_of_nonneg_left hle (by norm_num))).trans' ?_)
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun v _ ↦ ?_
  have hw : 0 ≤ Real.log (Ideal.absNorm v.asIdeal : ℝ) := Real.log_natCast_nonneg _
  have hIdealImp : (a ∈ v.asIdeal ↔ c ∉ v.asIdeal) ∨ (c - a ∈ v.asIdeal ∧ c ∉ v.asIdeal) →
      v.valuation F ((a : F) / c) ≠ 1 ∨ v.valuation F ((a : F) / c - 1) ≠ 1 := by
    rw [Ne, Ne, (valuation_fraction_eq_one_iff (a := a) v hc).1, (valuation_fraction_eq_one_iff v hc).2]
    exact Or.imp (valuation_ne_of_opposite_membership v) fun h ↦
      valuation_ne_of_opposite_membership v (iff_of_true h.1 h.2)
  by_cases hac : a ∈ v.asIdeal ∧ c ∈ v.asIdeal
  · split_ifs <;> linarith
  simp only [hac, ↓reduceIte, mul_zero, add_zero]
  by_cases ha' : a ∈ v.asIdeal
  · have hc' : c ∉ v.asIdeal := fun h ↦ hac ⟨ha', h⟩
    have hb' : c - a ∉ v.asIdeal := fun h ↦ hc' (by simpa using v.asIdeal.add_mem h ha')
    simp only [ha', hb', hc', hIdealImp (.inl (iff_of_true ha' hc')), ↓reduceIte]
    linarith
  by_cases hc' : c ∈ v.asIdeal
  · have hb' : c - a ∉ v.asIdeal := fun h ↦ ha' (by simpa using v.asIdeal.sub_mem hc' h)
    simp only [ha', hb', hc', hIdealImp (.inl (iff_of_false ha' (not_not.2 hc'))), ↓reduceIte]
    linarith
  by_cases hb' : c - a ∈ v.asIdeal
  · simp only [ha', hb', hc', hIdealImp (.inr ⟨hb', hc'⟩), ↓reduceIte]
    linarith
  · simp only [ha', hb', hc', ↓reduceIte]
    split_ifs <;> linarith

end ArithBounds.NumberFieldReduction2
