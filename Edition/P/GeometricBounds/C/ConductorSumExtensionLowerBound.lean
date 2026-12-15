/- Reading edition
Relates an extended finite place on a number field extension to the base place via
ramification index and inertia degree, then sums local norm-log bounds to prove the
conductor-sum lower bound.
-/

import P.GeometricBounds.S.SuperellipticHeightReductionChain

noncomputable section

namespace ArithmeticCore.MilnorWood2.Curves2

open NumberField Height Module Polynomial
open ArithmeticModel
open ArithmeticCore.MilnorWood2.ArithmeticModel

namespace conductor_sum_lower_bound

open IsDedekindDomain

theorem abs_norm_le_of_one_lt_finite_place {K : Type} [Field K] [NumberField K] (w : FinitePlace K) (x : K)
    (h : 1 < w x) : (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ) ≤ w x := by
  rw [← FinitePlace.norm_embedding_eq] at h ⊢
  have hk := Valued.toNormedField.one_lt_norm_iff.1 h
  rw [FinitePlace.norm_def, WithZeroMulInt.toNNReal_neg_apply (HeightOneSpectrum.absNorm_ne_zero _)
    (by aesop)]
  push_cast
  conv_lhs => rw [← zpow_one ((Ideal.absNorm w.maximalIdeal.asIdeal : ℝ))]
  apply zpow_le_zpow_right₀ (by exact_mod_cast (HeightOneSpectrum.one_lt_absNorm _).le)
  simpa [← Int.sub_one_lt_iff, sub_self, ← toAdd_one, Multiplicative.toAdd_lt,
    WithZero.lt_unzero_iff] using hk

theorem finitePlace_algebraMap_eq_pow_ef {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E]
    [Algebra F E] (w : FinitePlace F) (v : FinitePlace E)
    (h : v.maximalIdeal.asIdeal.under (𝓞 F) = w.maximalIdeal.asIdeal) (x : F) :
    v (algebraMap F E x) = w x ^ (v.maximalIdeal.asIdeal.ramificationIdx (𝓞 F) *
      v.maximalIdeal.asIdeal.inertiaDeg (𝓞 F)) := by
  have : v.maximalIdeal.asIdeal.LiesOver w.maximalIdeal.asIdeal := ⟨h.symm⟩
  have := FinitePlace.equivHeightOneSpectrum_symm_apply_algebraMap w.maximalIdeal v.maximalIdeal x
  simpa [FinitePlace.equivHeightOneSpectrum, FinitePlace.mk_maximalIdeal] using this

def finitePlaceOfPrimeOver {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    (w : FinitePlace F) (q : w.maximalIdeal.asIdeal.primesOver (𝓞 E)) : FinitePlace E :=
  FinitePlace.mk ⟨q.1, q.2.1, by
    have := q.2.2
    exact Ideal.ne_bot_of_liesOver_of_ne_bot w.maximalIdeal.ne_bot q.1⟩

theorem mem_places_above_singleton_iff {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    (w : FinitePlace F) (v : FinitePlace E) :
    v ∈ four_point_height_bound E {w} ↔ v.maximalIdeal.asIdeal.under (𝓞 F) = w.maximalIdeal.asIdeal := by
  simp [four_point_height_bound]

open Classical in
theorem finrank_mul_log_absNorm_le_sum_over {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    (w : FinitePlace F) (t : F) (hPos12 : t ≠ 0) (hSlotAdd : w t < 1) (u : FinitePlace E → ℝ)
    (T : Finset (FinitePlace E)) (hT : ∀ v, u v ≠ 0 → v ∈ T)
    (hu : ∀ v ∈ four_point_height_bound E {w}, -Real.log (v (algebraMap F E t)) ≤ u v) :
    (finrank F E : ℝ) * Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) ≤
      ∑ v ∈ T.filter (· ∈ four_point_height_bound E {w}), u v := by
  classical
  set p := w.maximalIdeal.asIdeal with hp
  set L := Real.log (Ideal.absNorm p) with hL
  have hN1 : (1 : ℝ) < Ideal.absNorm p := by
    exact_mod_cast HeightOneSpectrum.one_lt_absNorm w.maximalIdeal
  have hLower2 : 0 < L := Real.log_pos hN1
  have hWeight8 : 0 < w t := FinitePlace.pos_iff.mpr hPos12
  have hinv : (Ideal.absNorm p : ℝ) ≤ w t⁻¹ :=
    abs_norm_le_of_one_lt_finite_place w t⁻¹ (by rw [map_inv₀]; exact one_lt_inv₀ hWeight8 |>.mpr hSlotAdd)
  have hLogNonneg19 : L ≤ -Real.log (w t) := by
    rw [← Real.log_inv, ← map_inv₀]
    exact Real.log_le_log (by linarith) hinv
  have hbound : ∀ v ∈ four_point_height_bound E {w}, ((v.maximalIdeal.asIdeal.ramificationIdx (𝓞 F) *
      v.maximalIdeal.asIdeal.inertiaDeg (𝓞 F) : ℕ) : ℝ) * L ≤ u v := by
    intro v hWitness
    refine le_trans ?_ (hu v hWitness)
    rw [finitePlace_algebraMap_eq_pow_ef w v ((mem_places_above_singleton_iff w v).mp hWitness) t, Real.log_pow]
    have : (0 : ℝ) ≤ ((v.maximalIdeal.asIdeal.ramificationIdx (𝓞 F) *
      v.maximalIdeal.asIdeal.inertiaDeg (𝓞 F) : ℕ) : ℝ) := Nat.cast_nonneg _
    nlinarith
  have hpos : ∀ v ∈ four_point_height_bound E {w}, 0 < v.maximalIdeal.asIdeal.ramificationIdx (𝓞 F) *
      v.maximalIdeal.asIdeal.inertiaDeg (𝓞 F) := by
    intro v hWitness
    have : v.maximalIdeal.asIdeal.LiesOver p := ⟨((mem_places_above_singleton_iff w v).mp hWitness).symm⟩
    exact Nat.mul_pos (v.maximalIdeal.asIdeal.ramificationIdx_pos (𝓞 F))
      (v.maximalIdeal.asIdeal.inertiaDeg_pos (𝓞 F))
  have : Fintype (p.primesOver (𝓞 E)) := Fintype.ofFinite _
  have hsum := Ideal.sum_ramification_inertia_eq_finrank p (𝓞 E)
  rw [← IsFractionRing.finrank_eq (𝓞 F) F (𝓞 E) E] at hsum
  have hMemRange : ∀ v ∈ four_point_height_bound E {w}, v ∈ T := fun v hWitness ↦ hT v (by
    have h1 := hbound v hWitness
    have h2 : (0 : ℝ) < ((v.maximalIdeal.asIdeal.ramificationIdx (𝓞 F) *
      v.maximalIdeal.asIdeal.inertiaDeg (𝓞 F) : ℕ) : ℝ) := by exact_mod_cast hpos v hWitness
    have := mul_pos h2 hLower2
    linarith)
  have hAuxBound6 : ∀ q : p.primesOver (𝓞 E), (finitePlaceOfPrimeOver w q).maximalIdeal.asIdeal = q.1 := by
    intro q
    simp [finitePlaceOfPrimeOver, FinitePlace.maximalIdeal_mk]
  have hcast : (finrank F E : ℝ) * L = ∑ q : p.primesOver (𝓞 E),
      ((q.1.ramificationIdx (𝓞 F) * q.1.inertiaDeg (𝓞 F) : ℕ) : ℝ) * L := by
    rw [← Finset.sum_mul, ← hsum]
    push_cast
    rfl
  rw [hcast]
  calc ∑ q : p.primesOver (𝓞 E), ((q.1.ramificationIdx (𝓞 F) * q.1.inertiaDeg (𝓞 F) : ℕ) : ℝ) * L
      = ∑ v ∈ T.filter (· ∈ four_point_height_bound E {w}), ((v.maximalIdeal.asIdeal.ramificationIdx (𝓞 F) *
          v.maximalIdeal.asIdeal.inertiaDeg (𝓞 F) : ℕ) : ℝ) * L := by
        refine Finset.sum_bij (fun q _ ↦ finitePlaceOfPrimeOver w q) ?_ ?_ ?_ ?_
        · intro q _
          have hWitness : finitePlaceOfPrimeOver w q ∈ four_point_height_bound E {w} := by
            rw [mem_places_above_singleton_iff, hAuxBound6]
            exact q.2.2.over.symm
          exact Finset.mem_filter.mpr ⟨hMemRange _ hWitness, hWitness⟩
        · intro q₁ _ q₂ _ h
          apply Subtype.ext
          rw [← hAuxBound6 q₁, ← hAuxBound6 q₂, h]
        · intro v hWitness
          have hv' := (mem_places_above_singleton_iff w v).mp (Finset.mem_filter.mp hWitness).2
          refine ⟨⟨v.maximalIdeal.asIdeal, v.maximalIdeal.isPrime, ⟨hv'.symm⟩⟩,
            Finset.mem_univ _, ?_⟩
          simp only [finitePlaceOfPrimeOver]
          exact FinitePlace.mk_maximalIdeal v
        · intro q _
          rw [hAuxBound6]
    _ ≤ ∑ v ∈ T.filter (· ∈ four_point_height_bound E {w}), u v :=
        Finset.sum_le_sum fun v hWitness ↦ hbound v (Finset.mem_filter.mp hWitness).2

end conductor_sum_lower_bound

theorem conductor_sum_lower_bound : conductorSumLowerBound := by
  intro F E _ _ _ _ _ S u hS hu0 hsupp ht
  classical
  set T := hsupp.toFinset with hTDef
  have hT : ∀ v, u v ≠ 0 → v ∈ T := fun v h ↦ hsupp.mem_toFinset.mpr h
  have hfin : ∑ᶠ v, u v = ∑ v ∈ T, u v :=
    finsum_eq_sum_of_support_subset u (by simp [hTDef])
  rw [hfin, primeSum2, finsum_mem_eq_finite_toFinset_sum _ hS, Finset.mul_sum]
  calc ∑ w ∈ hS.toFinset, (finrank F E : ℝ) * Real.log (Ideal.absNorm w.maximalIdeal.asIdeal)
      ≤ ∑ w ∈ hS.toFinset, ∑ v ∈ T.filter (· ∈ four_point_height_bound E {w}), u v := by
        refine Finset.sum_le_sum fun w hw ↦ ?_
        obtain ⟨t, hPos12, hSlotAdd, htu⟩ := ht w (hS.mem_toFinset.mp hw)
        exact conductor_sum_lower_bound.finrank_mul_log_absNorm_le_sum_over w t hPos12 hSlotAdd u T hT htu
    _ = ∑ v ∈ hS.toFinset.biUnion (fun w ↦ T.filter (· ∈ four_point_height_bound E {w})), u v := by
        rw [Finset.sum_biUnion]
        intro w₁ _ w₂ _ hNonzero
        simp only [Function.onFun]
        rw [Finset.disjoint_filter]
        intro v _ h₁ h₂
        apply hNonzero
        rw [conductor_sum_lower_bound.mem_places_above_singleton_iff] at h₁ h₂
        exact FinitePlace.maximalIdeal_injective
          (IsDedekindDomain.HeightOneSpectrum.asIdeal_injective (h₁.symm.trans h₂))
    _ ≤ ∑ v ∈ T, u v := by
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun v _ _ ↦ hu0 v
        intro v hWitness
        obtain ⟨w, -, hWitness⟩ := Finset.mem_biUnion.mp hWitness
        exact (Finset.mem_filter.mp hWitness).1

end ArithmeticCore.MilnorWood2.Curves2
