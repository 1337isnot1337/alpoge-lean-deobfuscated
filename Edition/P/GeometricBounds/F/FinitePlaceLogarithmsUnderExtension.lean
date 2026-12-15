/- Reading edition
Relates logarithmic valuations across number field extensions, groups finite sums by the
place below, and bounds prime contributions from products and positive integers.
-/

import P.GeometricBounds.P.PlaneCurveHeightReductionFramework

noncomputable section

open NumberField MvPolynomial Module
open scoped LaurentSeries

namespace ArithmeticCore.MilnorWood2.PlaneCurveHeights.FinitePlaceLogarithms

private lemma exists_place_eq_abs_norm_zpow {F : Type} [Field F] [NumberField F] (w : FinitePlace F) {D : F} (hD : D ≠ 0) :
    ∃ k : ℤ, w D = (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ) ^ k := by
  rw [← FinitePlace.norm_embedding_eq, FinitePlace.norm_embedding',
    WithZeroMulInt.toNNReal_neg_apply _ ((Valuation.ne_zero_iff _).mpr hD)]
  exact ⟨_, by rw [NNReal.coe_zpow]; rfl⟩

private lemma place_algebraMap_eq_pow_ram_inertia {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    (w : FinitePlace F) (v : FinitePlace E) (hWitness : v ∈ ArithmeticModel.four_point_height_bound E {w}) (D : F) :
    v (algebraMap F E D) = w D ^ (v.maximalIdeal.asIdeal.ramificationIdx (𝓞 F) *
      v.maximalIdeal.asIdeal.inertiaDeg (𝓞 F)) := by
  obtain ⟨w', hw', hvw⟩ := hWitness
  rw [Set.mem_singleton_iff] at hw'
  subst hw'
  have : v.maximalIdeal.asIdeal.LiesOver w'.maximalIdeal.asIdeal := ⟨hvw.symm⟩
  have h := FinitePlace.equivHeightOneSpectrum_symm_apply_algebraMap w'.maximalIdeal v.maximalIdeal D
  have e1 : FinitePlace.equivHeightOneSpectrum.symm v.maximalIdeal = v := by
    rw [Equiv.symm_apply_eq]; rfl
  have e2 : FinitePlace.equivHeightOneSpectrum.symm w'.maximalIdeal = w' := by
    rw [Equiv.symm_apply_eq]; rfl
  rw [e1, e2] at h
  exact h


theorem finsum_log_places_above {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    (w : FinitePlace F) (D : F) :
    ∑ᶠ v ∈ ArithmeticModel.four_point_height_bound E {w}, Real.log (v (algebraMap F E D)) = finrank F E * Real.log (w D) := by
  set p := w.maximalIdeal.asIdeal
  let h : Ideal (𝓞 E) → ℝ := fun q => ((q.ramificationIdx (𝓞 F) * q.inertiaDeg (𝓞 F) : ℕ) : ℝ) * Real.log (w D)
  have hLogSumEq : ∑ᶠ v ∈ ArithmeticModel.four_point_height_bound E {w}, Real.log (v (algebraMap F E D)) =
      ∑ᶠ q ∈ p.primesOver (𝓞 E), h q := by
    refine finsum_mem_eq_of_bijOn (fun v : FinitePlace E => v.maximalIdeal.asIdeal) ⟨?_, ?_, ?_⟩ ?_
    · intro v hWitness
      obtain ⟨w', hw', hvw⟩ := hWitness
      rw [Set.mem_singleton_iff] at hw'
      subst hw'
      exact ⟨v.maximalIdeal.isPrime, ⟨hvw.symm⟩⟩
    · intro v₁ _ v₂ _ h12
      exact FinitePlace.maximalIdeal_injective (IsDedekindDomain.HeightOneSpectrum.ext h12)
    · intro q hq
      obtain ⟨hqp, hLiesOver2⟩ := hq
      have hqNeBot : q ≠ ⊥ := Ideal.ne_bot_of_liesOver_of_ne_bot w.maximalIdeal.ne_bot q
      refine ⟨FinitePlace.mk ⟨q, hqp, hqNeBot⟩, ?_, ?_⟩
      · refine ⟨w, rfl, ?_⟩
        rw [FinitePlace.maximalIdeal_mk]
        exact hLiesOver2.over.symm
      · simp [FinitePlace.maximalIdeal_mk]
    · intro v hWitness
      rw [place_algebraMap_eq_pow_ram_inertia w v hWitness D, Real.log_pow]
  rw [hLogSumEq, ← finsum_set_coe_eq_finsum_mem, finsum_eq_sum_of_fintype]
  simp only [h, ← Finset.sum_mul]
  congr 1
  rw [← Nat.cast_sum]
  have := Ideal.sum_ramification_inertia_eq_finrank p (𝓞 E)
  rw [IsFractionRing.finrank_eq (𝓞 F) F (𝓞 E) E]
  exact_mod_cast this

private lemma one_lt_abs_norm_maximal_ideal2 {F : Type} [Field F] [NumberField F] (w : FinitePlace F) :
    (1 : ℝ) < Ideal.absNorm w.maximalIdeal.asIdeal := by
  exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm w.maximalIdeal

theorem log_abs_norm_le_neg_log_place {F : Type} [Field F] [NumberField F] (w : FinitePlace F) (D : F) (hD : D ≠ 0)
    (h : w D < 1) : Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) ≤ -Real.log (w D) := by
  obtain ⟨k, hk⟩ := exists_place_eq_abs_norm_zpow w hD
  have hN := one_lt_abs_norm_maximal_ideal2 w
  rw [hk] at h ⊢
  have hk' : k < 0 := by
    by_contra hc
    push Not at hc
    exact absurd h (not_lt.mpr (one_le_zpow₀ hN.le hc))
  rw [Real.log_zpow]
  have hKLeNegOne : (k : ℝ) ≤ -1 := by exact_mod_cast (show k ≤ -1 by omega)
  have hl : 0 < Real.log (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ) := Real.log_pos hN
  nlinarith

theorem two_log_norm_le_neg_log_mul {F : Type} [Field F] [NumberField F] (w : FinitePlace F) (s t : F) (hs0 : s ≠ 0)
    (htNeZero7 : t ≠ 0) (hs : w s < 1) (ht : w t < 1) :
    2 * Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) ≤ -Real.log (w (s * t)) := by
  have h1 := log_abs_norm_le_neg_log_place w s hs0 hs
  have h2 := log_abs_norm_le_neg_log_place w t htNeZero7 ht
  have hs' : w s ≠ 0 := (FinitePlace.pos_iff.mpr hs0).ne'
  have ht' : w t ≠ 0 := (FinitePlace.pos_iff.mpr htNeZero7).ne'
  rw [map_mul, Real.log_mul hs' ht']
  linarith

private lemma place_nat_cast_le_one {F : Type} [Field F] [NumberField F] (w : FinitePlace F) (k : ℕ) :
    w (k : F) ≤ 1 := by
  have := FinitePlace.norm_le_one (K := F) w.maximalIdeal (k : 𝓞 F)
  rw [FinitePlace.norm_embedding_eq] at this
  simpa using this

theorem primeSum_natCast_le {F : Type} [Field F] [NumberField F] (k : ℕ) (hk : 0 < k) :
    primeSum2 {w : FinitePlace F | w (k : F) ≠ 1} ≤ finrank ℚ F * Real.log k := by
  have hkNeZero : (k : F) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  have hfin : (Function.mulSupport fun w : FinitePlace F => w (k : F)).Finite :=
    FinitePlace.hasFiniteMulSupport (K := F) hkNeZero
  set T := hfin.toFinset
  have hmem : ∀ w, w ∈ T ↔ w (k : F) ≠ 1 := by
    intro w; simp [T, Set.Finite.mem_toFinset, Function.mem_mulSupport]
  have hST : {w : FinitePlace F | w (k : F) ≠ 1} = (T : Set (FinitePlace F)) := by
    ext w; simp [hmem]
  have hProdNorm : ∏ w ∈ T, w (k : F) = ((|Algebra.norm ℚ (k : F)|⁻¹ : ℚ) : ℝ) := by
    rw [← FinitePlace.prod_eq_inv_abs_norm hkNeZero]
    refine (finprod_eq_prod_of_mulSupport_subset _ ?_).symm
    intro w hw; exact (hmem w).mpr hw
  have hnorm : Algebra.norm ℚ (k : F) = (k : ℚ) ^ finrank ℚ F := by
    rw [show (k : F) = algebraMap ℚ F k by simp, Algebra.norm_algebraMap]
  have hLogSum : ∑ w ∈ T, Real.log (w (k : F)) = -(finrank ℚ F * Real.log k) := by
    rw [← Real.log_prod (fun w _ => (FinitePlace.pos_iff.mpr hkNeZero).ne'), hProdNorm, hnorm]
    push_cast
    rw [abs_of_nonneg (by positivity), Real.log_inv, Real.log_pow]
  unfold primeSum2
  rw [hST, finsum_mem_coe_finset]
  have : ∀ w ∈ T, Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) ≤ -Real.log (w (k : F)) := by
    intro w hw
    refine log_abs_norm_le_neg_log_place w _ hkNeZero (lt_of_le_of_ne (place_nat_cast_le_one w k) ?_)
    exact (hmem w).mp hw
  calc ∑ w ∈ T, Real.log (Ideal.absNorm w.maximalIdeal.asIdeal)
      ≤ ∑ w ∈ T, -Real.log (w (k : F)) := Finset.sum_le_sum this
    _ = finrank ℚ F * Real.log k := by rw [Finset.sum_neg_distrib, hLogSum, neg_neg]

private lemma unique_place_below2 {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    {w₁ w₂ : FinitePlace F} {v : FinitePlace E} (h₁ : v ∈ ArithmeticModel.four_point_height_bound E {w₁})
    (h₂ : v ∈ ArithmeticModel.four_point_height_bound E {w₂}) : w₁ = w₂ := by
  obtain ⟨a, ha, h1⟩ := h₁
  obtain ⟨b, hb, h2⟩ := h₂
  rw [Set.mem_singleton_iff] at ha hb
  subst ha
  subst hb
  exact FinitePlace.maximalIdeal_injective (IsDedekindDomain.HeightOneSpectrum.ext (h1.symm.trans h2))

theorem finsum_eq_finsum_places_above {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    (hPlaces4 : ArithmeticModel.FinitePlaceFacts) (f : FinitePlace E → ℝ) (hf : (Function.support f).Finite) :
    ∑ᶠ v, f v = ∑ᶠ w : FinitePlace F, ∑ᶠ v ∈ ArithmeticModel.four_point_height_bound E {w}, f v := by
  classical
  have hex : ∀ v : FinitePlace E, ∃ w : FinitePlace F, v ∈ ArithmeticModel.four_point_height_bound E {w} := by
    intro v
    have hWitness : v ∈ ArithmeticModel.four_point_height_bound E (Set.univ : Set (FinitePlace F)) := by
      rw [(hPlaces4.2.2.1 F E).1]; trivial
    obtain ⟨w, -, hw⟩ := hWitness
    exact ⟨w, w, rfl, hw⟩
  choose π hπ using hex
  have hFiberEq : ∀ w, ArithmeticModel.four_point_height_bound E {w} = {v | π v = w} := by
    intro w; ext v; constructor
    · intro hWitness; exact unique_place_below2 (hπ v) hWitness
    · intro hWitness
      simp only [Set.mem_ofPred_eq] at hWitness
      rw [← hWitness]; exact hπ v
  set T := hf.toFinset
  have hsub : Function.support f ⊆ (T : Set (FinitePlace E)) := by
    intro v hWitness; simpa [T] using hWitness
  have hinner : ∀ w, ∑ᶠ v ∈ ArithmeticModel.four_point_height_bound E {w}, f v = ∑ v ∈ T with π v = w, f v := by
    intro w
    rw [hFiberEq w, finsum_mem_def, finsum_eq_sum_of_support_subset _ (s := T), Finset.sum_filter]
    · rfl
    · intro v hWitness
      refine hsub fun h0 => hWitness ?_
      simp [Set.indicator_apply, h0]
  simp_rw [hinner]
  rw [finsum_eq_sum_of_support_subset _ (s := T.image π), finsum_eq_sum_of_support_subset f hsub]
  · convert (Finset.sum_fiberwise_of_maps_to (fun v hWitness => Finset.mem_image_of_mem π hWitness) (f := f)).symm
  · intro w hw
    by_contra hn
    apply hw
    refine Finset.sum_eq_zero fun v hWitness => ?_
    rw [Finset.mem_filter] at hWitness
    exact absurd (hWitness.2 ▸ Finset.mem_image_of_mem π hWitness.1) hn

end ArithmeticCore.MilnorWood2.PlaneCurveHeights.FinitePlaceLogarithms
