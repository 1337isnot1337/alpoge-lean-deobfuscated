/- Reading edition
Decomposes the logarithmic height into archimedean and finite local suprema via the
product formula, then combines local estimates in extended reals to bound a height
quantity.
-/

module

public import P.AbelianHeights.L.LocalLogNormHeightCriteria

public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open NumberField IsDedekindDomain Height Module

variable {L : Type} [Field L] [NumberField L]

private lemma sum_embeddings_eq_mult_sum_places (f : InfinitePlace L → ℝ) :
    ∑ s : L →+* ℂ, f (InfinitePlace.mk s) = ∑ v : InfinitePlace L, (v.mult : ℝ) * f v := by
  classical
  rw [← Finset.sum_fiberwise Finset.univ InfinitePlace.mk (fun s => f (InfinitePlace.mk s))]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Finset.sum_congr rfl (g := fun _ => f v) (fun s hs => by rw [(Finset.mem_filter.mp hs).2]),
    Finset.sum_const, InfinitePlace.card_filter_mk_eq, nsmul_eq_mul]

private lemma finsum_log_eq_log_finprod {α : Type*} {f : α → ℝ}
    (hf : (Function.mulSupport f).Finite) (hpos : ∀ i, 0 < f i) :
    ∑ᶠ i, Real.log (f i) = Real.log (∏ᶠ i, f i) := by
  rw [finprod_eq_prod_of_mulSupport_subset f (s := hf.toFinset) (by simp),
    finsum_eq_sum_of_support_subset _ (s := hf.toFinset), Real.log_prod fun i _ => (hpos i).ne']
  intro i hi
  simp only [Set.Finite.coe_toFinset, Function.mem_mulSupport]
  intro h
  exact hi (by simp [h])

private lemma finite_support_log_of_finite_mul_support {α : Type*} {f : α → ℝ} (hf : (Function.mulSupport f).Finite) :
    (Function.support fun i => Real.log (f i)).Finite :=
  hf.subset fun i hi h => hi (by simp [h])

private lemma product_formula_log4 {a : L} (ha : a ≠ 0) :
    ∑ᶠ w : FinitePlace L, Real.log (w a) + ∑ s : L →+* ℂ, Real.log ‖s a‖ = 0 := by
  have h := congrArg Real.log (prod_abs_eq_one ha)
  rw [Real.log_one, Real.log_mul, Real.log_prod, ← finsum_log_eq_log_finprod
    (FinitePlace.hasFiniteMulSupport ha) fun w => FinitePlace.pos_iff.mpr ha] at h
  · have he := sum_embeddings_eq_mult_sum_places (fun v : InfinitePlace L => Real.log (v a))
    rw [show (∑ s : L →+* ℂ, Real.log ‖s a‖) = _ from he]
    simp only [Real.log_pow] at h
    linarith
  · intro v _
    exact pow_ne_zero _ (v.pos_iff.mpr ha).ne'
  · exact Finset.prod_ne_zero_iff.mpr fun v _ => pow_ne_zero _ (v.pos_iff.mpr ha).ne'
  · exact finprod_ne_zero fun w => (FinitePlace.pos_iff.mpr ha).ne'

private lemma finite_place_sup_pos_of_ne_zero {ι : Type*} [Finite ι] {y : ι → L} (hy : y ≠ 0)
    (w : FinitePlace L) : 0 < ⨆ c, w (y c) := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hy
  exact lt_of_lt_of_le (FinitePlace.pos_iff.mpr hi) (Finite.le_ciSup_of_le i le_rfl)

private lemma finite_mul_support_finite_place_sup {ι : Type*} [Finite ι] {y : ι → L}
    (hy : y ≠ 0) : (Function.mulSupport fun w : FinitePlace L => ⨆ c, w (y c)).Finite := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hy
  have : Nonempty {j // y j ≠ 0} := ⟨⟨i, hi⟩⟩
  have : Nonempty ι := ⟨i⟩
  have key : (fun w : FinitePlace L => ⨆ c, w (y c)) =
      fun w => ⨆ c : {j // y j ≠ 0}, w (y c) := by
    funext w
    refine le_antisymm (ciSup_le fun j => ?_) (ciSup_le fun j => Finite.le_ciSup_of_le j.1 le_rfl)
    rcases eq_or_ne (y j) 0 with h | h
    · rw [h, map_zero]
      exact Real.iSup_nonneg' ⟨⟨i, hi⟩, apply_nonneg _ _⟩
    · exact Finite.le_ciSup_of_le ⟨j, h⟩ le_rfl
  rw [key]
  exact Function.HasFiniteMulSupport.iSup fun c => FinitePlace.hasFiniteMulSupport c.2

private lemma log_height_eq_local_sups {ι : Type*} [Fintype ι] {y : ι → L}
    (hy : y ≠ 0) :
    logHeight y = ∑ s : L →+* ℂ, Real.log (⨆ c, ‖s (y c)‖) +
      ∑ᶠ w : FinitePlace L, Real.log (⨆ c, w (y c)) := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hy
  have hpos : ∀ v : InfinitePlace L, 0 < ⨆ c, v (y c) := fun v =>
    lt_of_lt_of_le (v.pos_iff.mpr hi) (Finite.le_ciSup_of_le i le_rfl)
  have he := sum_embeddings_eq_mult_sum_places (fun v : InfinitePlace L => Real.log (⨆ c, v (y c)))
  rw [show (∑ s : L →+* ℂ, Real.log (⨆ c, ‖s (y c)‖)) = _ from he,
    finsum_log_eq_log_finprod (finite_mul_support_finite_place_sup hy)
      (finite_place_sup_pos_of_ne_zero hy),
    logHeight_eq_log_mulHeight, NumberField.mulHeight_eq hy,
    Real.log_mul (Finset.prod_ne_zero_iff.mpr fun v _ => pow_ne_zero _ (hpos v).ne')
      (finprod_ne_zero fun w => (finite_place_sup_pos_of_ne_zero hy w).ne'),
    Real.log_prod fun v _ => pow_ne_zero _ (hpos v).ne']
  simp only [Real.log_pow]

private lemma coe_finset_sum_ereal2 {α : Type*} (s : Finset α) (f : α → ℝ) :
    ((∑ i ∈ s, f i : ℝ) : EReal) = ∑ i ∈ s, (f i : EReal) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih => rw [Finset.sum_insert hj, Finset.sum_insert hj, EReal.coe_add, ih]

private lemma finsum_le_ereal_tsum_diff {α : Type*} {f : α → EReal} {ℓ : α → ℝ}
    (hℓ : (Function.support ℓ).Finite) (h : ∀ i, (ℓ i : EReal) ≤ f i) :
    ((∑ᶠ i, ℓ i : ℝ) : EReal) ≤
      ((∑' i, (f i).toENNReal : ENNReal) : EReal) -
        ((∑' i, (-f i).toENNReal : ENNReal) : EReal) := by
  classical
  set s := hℓ.toFinset with hs
  have hpos : ENNReal.ofReal (∑ i ∈ s, max (ℓ i) 0) ≤ ∑' i, (f i).toENNReal := by
    rw [ENNReal.ofReal_sum_of_nonneg fun i _ => le_max_right _ _]
    refine le_trans (Finset.sum_le_sum fun i _ => ?_) (ENNReal.sum_le_tsum s)
    rw [show ENNReal.ofReal (max (ℓ i) 0) = ((ℓ i : ℝ) : EReal).toENNReal by simp]
    exact EReal.toENNReal_le_toENNReal (h i)
  have hneg : ∑' i, (-f i).toENNReal ≤ ENNReal.ofReal (∑ i ∈ s, max (-ℓ i) 0) := by
    rw [ENNReal.ofReal_sum_of_nonneg fun i _ => le_max_right _ _]
    calc ∑' i, (-f i).toENNReal ≤ ∑' i, ENNReal.ofReal (max (-ℓ i) 0) :=
          ENNReal.tsum_le_tsum fun i => by
            rw [show ENNReal.ofReal (max (-ℓ i) 0) = ((-ℓ i : ℝ) : EReal).toENNReal by simp]
            exact EReal.toENNReal_le_toENNReal
              (by rw [EReal.coe_neg]; exact EReal.neg_le_neg_iff.mpr (h i))
      _ = ∑ i ∈ s, ENNReal.ofReal (max (-ℓ i) 0) := tsum_eq_sum fun i hi => by
            have : ℓ i = 0 := by simpa [hs] using hi
            simp [this]
  have key := EReal.sub_le_sub (EReal.coe_ennreal_le_coe_ennreal_iff.mpr hpos)
    (EReal.coe_ennreal_le_coe_ennreal_iff.mpr hneg)
  refine le_trans (le_of_eq ?_) key
  rw [EReal.coe_ennreal_ofReal, EReal.coe_ennreal_ofReal,
    max_eq_left (Finset.sum_nonneg fun i _ => le_max_right _ _),
    max_eq_left (Finset.sum_nonneg fun i _ => le_max_right _ _), ← EReal.coe_sub,
    ← Finset.sum_sub_distrib, finsum_eq_sum ℓ hℓ]
  exact congrArg _ (Finset.sum_congr rfl fun i _ => (max_zero_sub_eq_self (ℓ i)).symm)

theorem log_height_bound_assembly : FaltingsHeightFromLocalBounds := by
  intro g L K _ _ _ _ m ι _ y a N b hy ha hN hb hloc hLocAux
  have hN' : (N : L) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  set ℓ : FinitePlace L → ℝ := fun w =>
    Real.log (w a) - 2 * Real.log (⨆ c, w (y c)) + Real.log (w (N : L)) with hℓ
  have hsa := finite_support_log_of_finite_mul_support (FinitePlace.hasFiniteMulSupport ha)
  have hsy := finite_support_log_of_finite_mul_support (finite_mul_support_finite_place_sup hy)
  have hsN := finite_support_log_of_finite_mul_support (FinitePlace.hasFiniteMulSupport hN')
  have hFiniteLogSupport : (Function.support fun w : FinitePlace L => 2 * Real.log (⨆ c, w (y c))).Finite :=
    hsy.subset fun w hw h => hw (by simp [h])
  have hFinitePlaceSupport : (Function.support fun w : FinitePlace L =>
      Real.log (w a) - 2 * Real.log (⨆ c, w (y c))).Finite :=
    (hsa.union hFiniteLogSupport).subset (Function.support_sub _ _)
  have hSuppFinite : (Function.support ℓ).Finite :=
    (hFinitePlaceSupport.union hsN).subset (Function.support_add _ _)
  have hsum : ∑ᶠ w : FinitePlace L, ℓ w =
      ∑ᶠ w : FinitePlace L, Real.log (w a) - 2 * ∑ᶠ w : FinitePlace L, Real.log (⨆ c, w (y c)) +
        ∑ᶠ w : FinitePlace L, Real.log (w (N : L)) := by
    rw [hℓ, finsum_add_distrib hFinitePlaceSupport hsN, finsum_sub_distrib hsa hFiniteLogSupport, mul_finsum]
  have hcomp : ((∑ᶠ w : FinitePlace L, ℓ w : ℝ) : EReal) ≤ m.finLogNormSum2 := by
    rw [← finsum_comp_equiv FinitePlace.equivHeightOneSpectrum.symm]
    exact finsum_le_ereal_tsum_diff
      (hSuppFinite.preimage FinitePlace.equivHeightOneSpectrum.symm.injective.injOn) fun w => hloc w
  have hSumLe := Finset.sum_le_sum fun s (_ : s ∈ Finset.univ) => hLocAux s
  rw [← coe_finset_sum_ereal2] at hSumLe
  have hY : ∑ s : L →+* ℂ, (Real.log ‖s a‖ - 2 * Real.log (⨆ c, ‖s (y c)‖) + Real.log b) =
      ∑ s : L →+* ℂ, Real.log ‖s a‖ - 2 * ∑ s : L →+* ℂ, Real.log (⨆ c, ‖s (y c)‖) +
        finrank ℚ L * Real.log b := by
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_univ, NumberField.Embeddings.card, nsmul_eq_mul]
  have h₁ := product_formula_log4 ha
  have h₂ := product_formula_log4 hN'
  have hN₂ : ∑ s : L →+* ℂ, Real.log ‖s (N : L)‖ = finrank ℚ L * Real.log N := by
    simp only [map_natCast, Complex.norm_natCast, Finset.sum_const, Finset.card_univ,
      NumberField.Embeddings.card, nsmul_eq_mul]
  have hH := log_height_eq_local_sups hy
  have hAddLe := add_le_add hcomp hSumLe
  calc m.relFaltingsHeight2 = -(m.finLogNormSum2 +
        ∑ s : L →+* ℂ, ((1 / 2 : ℝ) : EReal) * ENNReal.log (m.archSqNorm2 s)) := rfl
    _ ≤ -(((∑ᶠ w : FinitePlace L, ℓ w : ℝ) : EReal) +
        ((∑ s : L →+* ℂ, (Real.log ‖s a‖ - 2 * Real.log (⨆ c, ‖s (y c)‖) + Real.log b) : ℝ) :
          EReal)) := EReal.neg_le_neg_iff.mpr hAddLe
    _ = ((-(∑ᶠ w : FinitePlace L, ℓ w +
        ∑ s : L →+* ℂ, (Real.log ‖s a‖ - 2 * Real.log (⨆ c, ‖s (y c)‖) + Real.log b)) : ℝ) :
          EReal) := by rw [EReal.coe_neg, EReal.coe_add]
    _ ≤ _ := EReal.coe_le_coe_iff.mpr (by linarith [hsum, hY, h₁, h₂, hN₂, hH])

end ArithmeticCore.AbelianHeights2
