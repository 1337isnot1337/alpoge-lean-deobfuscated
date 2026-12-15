/- Reading edition
Combines local logarithmic inequalities with prime sums and the product formula to derive
explicit numerical estimates for plane curve height bounds.
-/

import P.GeometricBounds.P.PlaneCurveHeightReductionFramework
import P.GeometricBounds.F.FinitePlaceLogarithmsUnderExtension

noncomputable section

open NumberField MvPolynomial Module
open scoped LaurentSeries

namespace ArithmeticCore.MilnorWood2.PlaneCurveHeights.GlobalHeightEstimates
open Genus2 FinitePlaceLogarithms

theorem finprod_pos {α : Type} {f : α → ℝ} (h : ∀ a, 0 < f a) : 0 < ∏ᶠ a, f a := by
  classical
  rw [finprod_def]
  split_ifs
  · exact Finset.prod_pos fun a _ => h a
  · exact one_pos

theorem log_height_eq_sum_places4 {K ι : Type} [Field K] [NumberField K] [Finite ι] (y : ι → K) (hy : y ≠ 0) :
    Height.logHeight y = ∑ v : InfinitePlace K, v.mult * Real.log (⨆ i, v (y i)) +
      ∑ᶠ v : FinitePlace K, Real.log (⨆ i, v (y i)) := by
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hy
  have hI : ∀ v : InfinitePlace K, 0 < ⨆ i, v (y i) := fun v =>
    lt_of_lt_of_le (v.pos_iff.mpr hj) (le_ciSup (f := fun i => v (y i)) (Set.finite_range _).bddAbove j)
  have hF : ∀ v : FinitePlace K, 0 < ⨆ i, v (y i) := fun v =>
    lt_of_lt_of_le (FinitePlace.pos_iff.mpr hj) (le_ciSup (f := fun i => v (y i)) (Set.finite_range _).bddAbove j)
  rw [Height.logHeight_eq_log_mulHeight, NumberField.mulHeight_eq hy,
    Real.log_mul (Finset.prod_pos fun v _ => pow_pos (hI v) _).ne' (finprod_pos hF).ne',
    Real.log_prod (fun v _ => (pow_pos (hI v) _).ne'), Real.log_finprod hF]
  simp [Real.log_pow]

theorem sum_log_places_eq_zero7 {K : Type} [Field K] [NumberField K] (D : K) (hD : D ≠ 0) :
    ∑ v : InfinitePlace K, v.mult * Real.log (v D) + ∑ᶠ v : FinitePlace K, Real.log (v D) = 0 := by
  have h := NumberField.prod_abs_eq_one hD
  have hI : ∀ v : InfinitePlace K, 0 < v D := fun v => v.pos_iff.mpr hD
  have hF : ∀ v : FinitePlace K, 0 < v D := fun v => FinitePlace.pos_iff.mpr hD
  have := congrArg Real.log h
  rw [Real.log_mul (Finset.prod_pos fun v _ => pow_pos (hI v) _).ne' (finprod_pos hF).ne',
    Real.log_prod (fun v _ => (pow_pos (hI v) _).ne'), Real.log_finprod hF, Real.log_one] at this
  simpa [Real.log_pow] using this

theorem nonarchimedean_intCast_le_one {K : Type} [Field K] (f : AbsoluteValue K ℝ) (hf : IsNonarchimedean f) (n : ℤ) :
    f n ≤ 1 := by
  have hEstimate20 : ∀ k : ℕ, f k ≤ 1 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      push_cast
      exact (hf _ _).trans (max_le ih (by simp))
  rcases n with k | k
  · simpa using hEstimate20 k
  · rw [Int.cast_negSucc, map_neg_eq_map]
    exact hEstimate20 _

def nonarchimedeanUnitBall {K : Type} [Field K] (f : AbsoluteValue K ℝ) (hf : IsNonarchimedean f) : Subring K where
  carrier := {t | f t ≤ 1}
  mul_mem' {a b} ha hb := by
    change f a ≤ 1 at ha
    change f b ≤ 1 at hb
    change f (a * b) ≤ 1
    rw [map_mul]
    calc f a * f b ≤ 1 * 1 := mul_le_mul ha hb (f.nonneg _) zero_le_one
      _ = 1 := one_mul 1
  one_mem' := by simp
  add_mem' {a b} ha hb := (hf a b).trans (max_le ha hb)
  zero_mem' := by simp
  neg_mem' {a} ha := by simpa using ha

theorem value_le_one_of_coeff_le_one {K : Type} [Field K] (f : AbsoluteValue K ℝ) (hf : IsNonarchimedean f)
    (Δ : MvPolynomial (Fin 3 →₀ ℕ) ℤ) (G : CoordDual K) (hG : ∀ m, f (G.coeff m) ≤ 1) : f (coeffInvariant Δ G) ≤ 1 := by
  change coeffInvariant Δ G ∈ nonarchimedeanUnitBall f hf
  unfold coeffInvariant
  induction Δ using MvPolynomial.induction_on with
  | C n => simpa using nonarchimedean_intCast_le_one f hf n
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | mul_X p i hp => simpa using mul_mem hp (hG i)

theorem value_commutes_with_map {K L : Type} [Field K] [Field L] (φ : K →+* L) (Δ : MvPolynomial (Fin 3 →₀ ℕ) ℤ)
    (G : CoordDual K) : coeffInvariant Δ (map φ G) = φ (coeffInvariant Δ G) := by
  unfold coeffInvariant
  induction Δ using MvPolynomial.induction_on with
  | C n => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => rw [map_mul, map_mul, aeval_X, aeval_X, hp, coeff_map, map_mul]

theorem isSmoothForm_map2 {K L : Type} [Field K] [Field L] (φ : K →+* L) (G : CoordDual K)
    (hs : DefinesSmoothPlaneCurve G) : DefinesSmoothPlaneCurve (map φ G) := by
  intro M _ ρ x h0 h1
  refine hs M (ρ.comp φ) x ?_ fun i => ?_
  · rwa [eval₂_map] at h0
  · have := h1 i
    rwa [pderiv_map, eval₂_map] at this

theorem exists_max_abs_coeff {K : Type} [Field K] (f : AbsoluteValue K ℝ) (G : CoordDual K) (hG : G ≠ 0) :
    ∃ m ∈ G.support, ∀ m', f (G.coeff m') ≤ f (G.coeff m) := by
  obtain ⟨m, hm, hmax⟩ := G.support.exists_max_image (fun m => f (G.coeff m))
    (Finset.nonempty_iff_ne_empty.mpr (by rwa [Ne, MvPolynomial.support_eq_empty]))
  refine ⟨m, hm, fun m' => ?_⟩
  by_cases h : m' ∈ G.support
  · exact hmax m' h
  · rw [MvPolynomial.notMem_support_iff.mp h, map_zero]
    exact f.nonneg _

theorem iSup_abs_coeff_eq_max {K : Type} [Field K] (f : AbsoluteValue K ℝ) (G : CoordDual K) (m : G.support)
    (hm : ∀ m', f (G.coeff m') ≤ f (G.coeff m)) : (⨆ m' : G.support, f (G.coeff m')) = f (G.coeff m) :=
  haveI : Nonempty G.support := ⟨m⟩
  le_antisymm (ciSup_le fun m' => hm m') (le_ciSup (f := fun m' : G.support => f (G.coeff m'))
    (Set.finite_range _).bddAbove m)

theorem eq_of_common_place_above {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    {w₁ w₂ : FinitePlace F} {v : FinitePlace E} (h₁ : v ∈ ArithmeticModel.four_point_height_bound E {w₁}) (h₂ : v ∈ ArithmeticModel.four_point_height_bound E {w₂}) :
    w₁ = w₂ := by
  obtain ⟨u₁, hu₁, e₁⟩ := h₁
  obtain ⟨secondVolume, hu₂, e₂⟩ := h₂
  rw [Set.mem_singleton_iff] at hu₁ hu₂
  subst hu₁ hu₂
  exact FinitePlace.maximalIdeal_injective (IsDedekindDomain.HeightOneSpectrum.ext (e₁.symm.trans e₂))

theorem finite_support_finsum_places_above {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E]
    [Algebra F E] (f : FinitePlace E → ℝ) (hf : (Function.support f).Finite) :
    (Function.support fun w : FinitePlace F => ∑ᶠ v ∈ ArithmeticModel.four_point_height_bound E {w}, f v).Finite := by
  refine (hf.biUnion fun v _ => Set.Subsingleton.finite (s := {w : FinitePlace F | v ∈ ArithmeticModel.four_point_height_bound E {w}})
    fun w₁ h₁ w₂ h₂ => eq_of_common_place_above h₁ h₂).subset ?_
  intro w hw
  by_contra h
  exact hw (finsum_mem_eq_zero_of_forall_eq_zero fun v hWitness => by_contra fun hNonzero => h (Set.mem_biUnion hNonzero hWitness))

theorem finsum_add_primeSum_le {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    (hPlaces4 : ArithmeticModel.FinitePlaceFacts) (q b : FinitePlace E → ℝ) (hq : (Function.support q).Finite)
    (hbs : (Function.support b).Finite) (D : FinitePlace F → F) (hD : ∀ w, D w ≠ 0) (hValLe34 : ∀ w : FinitePlace F, w (D w) ≤ 1)
    (hS2 : {w : FinitePlace F | w (D w) < 1}.Finite)
    (hb : ∀ w v, v ∈ ArithmeticModel.four_point_height_bound E {w} → b v = -Real.log (v (algebraMap F E (D w))))
    (hOrderBound15 : ∀ w v, v ∈ ArithmeticModel.four_point_height_bound E {w} → q v ≤ -Real.log (v (algebraMap F E (D w))) / 2)
    (hOrderNonpos3 : ∀ w v, v ∈ ArithmeticModel.four_point_height_bound E {w} → (∀ s t : F, w s < 1 → w t < 1 → D w ≠ s * t) → q v ≤ 0)
    (ε : ℝ) (hε : 0 ≤ ε) :
    ∑ᶠ v, q v + finrank F E * (1 + ε) * primeSum2 {w : FinitePlace F | w (D w) < 1} ≤ (1 + ε) * ∑ᶠ v, b v := by
  classical
  set WeightedMaximum := {w : FinitePlace F | w (D w) < 1}
  set K : ℝ := (finrank F E : ℝ)
  have hK : 0 ≤ K := Nat.cast_nonneg _
  have hFiniteBound3 : ∀ w : FinitePlace F, (ArithmeticModel.four_point_height_bound E {w}).Finite := fun w =>
    (hPlaces4.2.2.1 F E).2.1 {w} (Set.finite_singleton w)
  have hA : ∀ w : FinitePlace F, ∑ᶠ v ∈ ArithmeticModel.four_point_height_bound E {w}, q v ≤
      (if ∀ s t : F, w s < 1 → w t < 1 → D w ≠ s * t then 0 else K * (-Real.log (w (D w))) / 2) := by
    intro w
    split_ifs with hs
    · rw [finsum_mem_eq_finite_toFinset_sum _ (hFiniteBound3 w)]
      exact Finset.sum_nonpos fun v hWitness => hOrderNonpos3 w v ((hFiniteBound3 w).mem_toFinset.mp hWitness) hs
    · calc ∑ᶠ v ∈ ArithmeticModel.four_point_height_bound E {w}, q v
            ≤ ∑ᶠ v ∈ ArithmeticModel.four_point_height_bound E {w}, -Real.log (v (algebraMap F E (D w))) / 2 := by
            rw [finsum_mem_eq_finite_toFinset_sum _ (hFiniteBound3 w), finsum_mem_eq_finite_toFinset_sum _ (hFiniteBound3 w)]
            exact Finset.sum_le_sum fun v hWitness => hOrderBound15 w v ((hFiniteBound3 w).mem_toFinset.mp hWitness)
        _ = K * (-Real.log (w (D w))) / 2 := by
            rw [finsum_mem_eq_finite_toFinset_sum _ (hFiniteBound3 w), ← Finset.sum_div, Finset.sum_neg_distrib,
              ← finsum_mem_eq_finite_toFinset_sum _ (hFiniteBound3 w), finsum_log_places_above]
            ring
  have hB : ∀ w : FinitePlace F, ∑ᶠ v ∈ ArithmeticModel.four_point_height_bound E {w}, b v = K * (-Real.log (w (D w))) := by
    intro w
    rw [finsum_mem_congr rfl fun v hWitness => hb w v hWitness, finsum_mem_eq_finite_toFinset_sum _ (hFiniteBound3 w),
      Finset.sum_neg_distrib, ← finsum_mem_eq_finite_toFinset_sum _ (hFiniteBound3 w), finsum_log_places_above]
    ring
  have hP : primeSum2 WeightedMaximum = ∑ᶠ w, WeightedMaximum.indicator (fun w => Real.log (Ideal.absNorm w.maximalIdeal.asIdeal)) w :=
    finsum_mem_def _ _
  have hIs : (Function.support fun w => WeightedMaximum.indicator
      (fun w : FinitePlace F => Real.log (Ideal.absNorm w.maximalIdeal.asIdeal)) w).Finite :=
    hS2.subset fun w hw => by_contra fun h => hw (Set.indicator_of_notMem h _)
  have hBase4 : ∀ w, w ∉ WeightedMaximum → w (D w) = 1 := fun w hw => le_antisymm (hValLe34 w) (not_lt.mp hw)
  rw [finsum_eq_finsum_places_above (F := F) hPlaces4 q hq, finsum_eq_finsum_places_above (F := F) hPlaces4 b hbs, finsum_congr hB, hP, mul_finsum,
    mul_finsum, ← finsum_add_distrib (finite_support_finsum_places_above (F := F) q hq)]
  · refine finsum_le_finsum ?_ ?_ fun w => ?_
    · refine ((finite_support_finsum_places_above (F := F) q hq).union hIs).subset ?_
      intro w hw
      by_contra h
      simp only [Set.mem_union, not_or, Function.mem_support, not_not] at h
      simp [h.1, h.2] at hw
    · refine hS2.subset fun w hw => ?_
      by_contra h
      simp [hBase4 w h] at hw
    · have hL : 0 ≤ -Real.log (w (D w)) := neg_nonneg.mpr (Real.log_nonpos (w.1.nonneg _) (hValLe34 w))
      by_cases hw : w ∈ WeightedMaximum
      · rw [Set.indicator_of_mem hw]
        have hn := log_abs_norm_le_neg_log_place w (D w) (hD w) hw
        refine (add_le_add_left (hA w) _).trans ?_
        split_ifs with hs
        · nlinarith [mul_nonneg hK hε]
        · push Not at hs
          obtain ⟨s, t, hs1, htLower, hst⟩ := hs
          have hs0 : s ≠ 0 := by rintro rfl; exact hD w (by simp [hst])
          have hPos12 : t ≠ 0 := by rintro rfl; exact hD w (by simp [hst])
          have h2 := two_log_norm_le_neg_log_mul w s t hs0 hPos12 hs1 htLower
          rw [← hst] at h2
          nlinarith [mul_nonneg hK hε, mul_nonneg (mul_nonneg hK hε) hL, mul_nonneg hK hL]
      · rw [Set.indicator_of_notMem hw, hBase4 w hw, Real.log_one, neg_zero, mul_zero, mul_zero, mul_zero, add_zero]
        refine (hA w).trans ?_
        rw [ite_eq_left_iff.mpr (fun h => absurd ?_ h)]
        intro s t hs ht hst
        have := hBase4 w hw
        rw [hst, map_mul] at this
        have h0 : (0 : ℝ) ≤ w s := w.1.nonneg s
        nlinarith [mul_le_mul_of_nonneg_left ht.le h0]
  · exact hIs.subset (Function.support_mul_subset_right _ _)

theorem finite_support_log_sup_finite_places {K ι : Type} [Field K] [NumberField K] [Finite ι] (y : ι → K)
    (hy : y ≠ 0) : (Function.support fun v : FinitePlace K => Real.log (⨆ i, v (y i))).Finite := by
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hy
  have : Nonempty ι := ⟨j⟩
  have hfin : (⋃ i ∈ {i | y i ≠ 0}, Function.mulSupport fun v : FinitePlace K => v (y i)).Finite :=
    Set.Finite.biUnion (Set.toFinite _) fun i hi => FinitePlace.hasFiniteMulSupport hi
  refine hfin.subset fun v hWitness => ?_
  by_contra h
  have key : ∀ i, y i ≠ 0 → v (y i) = 1 := fun i hi => by
    by_contra hNonzero
    exact h (Set.mem_biUnion hi hNonzero)
  have h1 : (⨆ i, v (y i)) = 1 := by
    refine le_antisymm (ciSup_le fun i => ?_) ((key j hj).symm.le.trans
      (le_ciSup (f := fun i => v (y i)) (Set.finite_range _).bddAbove j))
    by_cases hi : y i = 0
    · simp [hi]
    · exact (key i hi).le
  exact hWitness (by simp [h1])

theorem log_bound_of_sq_mul_le {M P A V C : ℝ} (k N : ℕ) (hM : 0 < M) (hP : 0 < P) (hA : 0 < A) (hV : 0 < V)
    (h : (M ^ k * P / A) ^ 2 * (A ^ N * V) ≤ C) :
    k * Real.log M + Real.log P - Real.log A ≤ (-(N * Real.log A + Real.log V) + Real.log C) / 2 := by
  have := Real.log_le_log (by positivity) h
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_mul (by positivity) hV.ne',
    Real.log_pow, Real.log_div (by positivity) hA.ne', Real.log_mul (by positivity) hP.ne', Real.log_pow] at this
  push_cast at this
  linarith

theorem log_nonpos_of_pow_mul_div_le_one {M P A : ℝ} (k : ℕ) (hM : 0 < M) (hP : 0 < P) (hA : 0 < A)
    (h : M ^ k * P / A ≤ 1) : k * Real.log M + Real.log P - Real.log A ≤ 0 := by
  have := Real.log_nonpos (by positivity) h
  rw [Real.log_div (by positivity) hA.ne', Real.log_mul (by positivity) hP.ne', Real.log_pow] at this
  linarith

theorem primeSum_union_le {F : Type} [Field F] [NumberField F] (hPlaces4 : ArithmeticModel.FinitePlaceFacts)
    {A B : Set (FinitePlace F)} (hA : A.Finite) (hB : B.Finite) : primeSum2 (A ∪ B) ≤ primeSum2 A + primeSum2 B := by
  have h := finsum_mem_union_inter (f := fun w : FinitePlace F => Real.log (Ideal.absNorm w.maximalIdeal.asIdeal))
    hA hB
  have h0 := (hPlaces4.1 F (A ∩ B) A).1
  unfold primeSum2 at h0 ⊢
  linarith

theorem weighted_error_sum_le (coeffA7 coeffB9 L s errTerm10 ε logTerm8 d : ℝ) (hNonneg71 : 0 ≤ coeffB9) (a1 : ε * (coeffA7 * L) ≤ coeffA7 * L)
    (a2 : ε * errTerm10 ≤ errTerm10) (a3 : coeffA7 * L ≤ coeffB9 * (7 / 10)) (hLogLe68 : coeffB9 * L ≤ coeffB9 * (7 / 10)) (hLogLe67 : logTerm8 ≤ d)
    (hLinearLe : d ≤ coeffB9 / 4) (hLogLe27 : errTerm10 ≤ s) :
    coeffA7 * L / 2 + ε * (coeffA7 * L) + logTerm8 + coeffB9 * L / 2 + errTerm10 + ε * errTerm10 ≤ 2 * coeffB9 + 2 * s := by
  linarith

theorem log_error_le_degree_pow_add (δ : ℕ) (hδ : 3 ≤ δ) (ε : ℝ) (hEpsLe13 : ε ≤ 1) (s : ℝ) (hs : 1 ≤ s) :
    (1 / 2 + ε) * Real.log (2 ^ (3 * δ) ^ 5) + Real.log ((10 ^ 4 * (δ : ℝ)) ^ 2 * 2 ^ (3 * δ) ^ 7) / 2 +
      (1 + ε) * Real.log s ≤ 2 * (3 * (δ : ℝ)) ^ 7 + 2 * s := by
  have hThreeLe11 : (3 : ℝ) ≤ δ := by exact_mod_cast hδ
  have hL : Real.log (2 ^ (3 * δ) ^ 5 : ℝ) = ((3 * (δ : ℝ)) ^ 5) * Real.log 2 := by
    rw [Real.log_pow]; push_cast; ring
  have hC : Real.log ((10 ^ 4 * (δ : ℝ)) ^ 2 * 2 ^ (3 * δ) ^ 7) =
      2 * Real.log (10 ^ 4 * (δ : ℝ)) + (3 * (δ : ℝ)) ^ 7 * Real.log 2 := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]; push_cast; ring
  have hLogTwo3 : Real.log 2 < 7 / 10 := by have := Real.log_two_lt_d9; norm_num at this; linarith
  have hLogNonneg4 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hLogLe27 : Real.log s ≤ s := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have hLogSNonneg : 0 ≤ Real.log s := Real.log_nonneg hs
  have hLogLe67 : Real.log (10 ^ 4 * (δ : ℝ)) ≤ 10 ^ 4 * δ :=
    (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
  have hu : (9 : ℝ) ≤ 3 * δ := by linarith
  have hU9 : (9 : ℝ) ^ 6 ≤ (3 * (δ : ℝ)) ^ 6 := pow_le_pow_left₀ (by norm_num) hu 6
  have hPowLe29 : (3 * (δ : ℝ)) ^ 5 ≤ (3 * (δ : ℝ)) ^ 7 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have hLinearLe : 10 ^ 4 * (δ : ℝ) ≤ (3 * (δ : ℝ)) ^ 7 / 4 := by
    have h7 : (3 * (δ : ℝ)) ^ 7 = (3 * (δ : ℝ)) ^ 6 * (3 * δ) := by ring
    rw [h7]
    nlinarith
  rw [hL, hC]
  have hFifth : 0 ≤ (3 * (δ : ℝ)) ^ 5 := by positivity
  have hNonneg71 : 0 ≤ (3 * (δ : ℝ)) ^ 7 := by positivity
  clear hL hC hU9
  generalize (3 * (δ : ℝ)) ^ 5 = coeffA7 at *
  generalize (3 * (δ : ℝ)) ^ 7 = coeffB9 at *
  have a1 : ε * (coeffA7 * Real.log 2) ≤ coeffA7 * Real.log 2 := by
    nlinarith [mul_nonneg hFifth hLogNonneg4.le]
  have a2 : ε * Real.log s ≤ Real.log s := by nlinarith
  have a3 : coeffA7 * Real.log 2 ≤ coeffB9 * (7 / 10) := by nlinarith [mul_le_mul_of_nonneg_right hPowLe29 hLogNonneg4.le]
  have hLogLe68 : coeffB9 * Real.log 2 ≤ coeffB9 * (7 / 10) := mul_le_mul_of_nonneg_left hLogTwo3.le (by positivity)
  have e : (1 / 2 + ε) * (coeffA7 * Real.log 2) + (2 * Real.log (10 ^ 4 * (δ : ℝ)) + coeffB9 * Real.log 2) / 2 +
      (1 + ε) * Real.log s = coeffA7 * Real.log 2 / 2 + ε * (coeffA7 * Real.log 2) + Real.log (10 ^ 4 * (δ : ℝ)) +
      coeffB9 * Real.log 2 / 2 + Real.log s + ε * Real.log s := by ring
  rw [e]
  exact weighted_error_sum_le coeffA7 coeffB9 (Real.log 2) s (Real.log s) ε _ _ hNonneg71 a1 a2 a3 hLogLe68 hLogLe67 hLinearLe hLogLe27

theorem height_bound_of_split_estimates2 (δ r : ℕ) (hδ : 3 ≤ δ) (ε B : ℝ) (hε0 : 0 ≤ ε) (hEpsLe13 : ε ≤ 1) (s : ℝ) (hs : 1 ≤ s)
    (hx hg ld degTerm : ℝ) (hLdNonneg4 : 0 ≤ ld) (hBaseNonneg4 : 0 ≤ degTerm) (hDegreeLeR : degTerm ≤ r)
    (h1 : ((δ : ℝ) - 3) * hx + hg ≤ (1 + ε) * (3 * ((δ : ℝ) - 1) ^ 2) * hg +
      degTerm * ((1 / 2 + ε) * Real.log (2 ^ (3 * δ) ^ 5) + Real.log ((10 ^ 4 * (δ : ℝ)) ^ 2 * 2 ^ (3 * δ) ^ 7) / 2) +
      (1 + ε) * (degTerm * Real.log s + ld) + B) :
    ((δ : ℝ) - 3) * hx ≤ (3 * ((δ : ℝ) - 1) ^ 2 - 1 + 3 * ((δ : ℝ) - 1) ^ 2 * ε) * hg +
      (1 + 3 * ((δ : ℝ) - 1) ^ 2 * ε) * ld + (max B 0 + r * (2 * (3 * (δ : ℝ)) ^ 7 + 2 * s)) := by
  have hX := log_error_le_degree_pow_add δ hδ ε hEpsLe13 s hs
  have hYNonneg : 0 ≤ 2 * (3 * (δ : ℝ)) ^ 7 + 2 * s := by positivity
  have hFirstProduct := mul_le_mul_of_nonneg_left hX hBaseNonneg4
  have hSecondProduct := mul_le_mul_of_nonneg_right hDegreeLeR hYNonneg
  have hThreeLe11 : (3 : ℝ) ≤ δ := by exact_mod_cast hδ
  have hsq : (1 : ℝ) ≤ 3 * ((δ : ℝ) - 1) ^ 2 := by nlinarith
  have hDeltaLe4 : ε * ld ≤ 3 * ((δ : ℝ) - 1) ^ 2 * ε * ld := by
    have := mul_le_mul_of_nonneg_right hsq (mul_nonneg hε0 hLdNonneg4)
    linarith
  have fourCoordinateTensor : B ≤ max B 0 := le_max_left _ _
  ring_nf at h1 hFirstProduct hSecondProduct hDeltaLe4 ⊢
  linarith

end ArithmeticCore.MilnorWood2.PlaneCurveHeights.GlobalHeightEstimates
