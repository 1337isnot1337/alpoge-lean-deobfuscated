/- Reading edition
P.M34405 · Many algebraic integers of bounded house

Write c for idealApproximationConstant F, which is 2d²·e^L. The theorem says that for R ≥ 0
at least (R/(4c))^d algebraic integers of F have house at most R.

The approximation theorem of P.M24622, for the ideal (1) and all weights equal to 1, says
that every point of the mixed embedding space ℝ^r × ℂ^s is within c of an algebraic
integer at every infinite place (source lines 72–75). Suppose R ≥ 2c and take a point x of
size below R − c at every place. An algebraic integer u within c of x has house at most R
(lines 76–85), and x lies in the box of radius 2c around u (lines 86–90). So the box of
radius R − c is covered by boxes of radius 2c, one for each algebraic integer of house at
most R.

A box of radius ρ has volume ρ^d times a positive constant of F (lines 56–58). Comparing
volumes gives (R − c)^d ≤ (number of integers)·(2c)^d (lines 91–102). Finally
(R − c)/(2c) ≥ R/(4c), because R ≥ 2c (lines 108–117). For R < 2c the claimed bound is at
most 1, and the integer 0 is enough (lines 118–126).
-/

import P.NumberFields.T.TraceApproximationCountingAssemblyPart2
import P.NumberFields.W.WeightedFractionalIdealApproximation

noncomputable section
namespace ArithmeticCore.NumberFields
open NumberField Module NumberField.InfinitePlace NumberField.mixedEmbedding MeasureTheory
open scoped NNReal ENNReal

variable {F : Type} [Field F] [NumberField F]

private lemma ideal_approximation_constant_pos : 0 < idealApproximationConstant F := by
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  unfold idealApproximationConstant
  exact mul_pos (mul_pos two_pos (pow_pos hd 2)) (Real.exp_pos _)

private lemma house_le_of_places_le3 {x : F} {R : ℝ} (hR : 0 ≤ R)
    (h : ∀ w : InfinitePlace F, w x ≤ R) : house x ≤ R := by
  unfold house
  refine (pi_norm_le_iff_of_nonneg hR).2 fun φ => ?_
  rw [canonicalEmbedding.apply_at]
  exact h (InfinitePlace.mk φ)

private lemma finite_integers_of_house_le2 (R : ℝ) : {x : 𝓞 F | house (x : F) ≤ R}.Finite := by
  refine ((Embeddings.finite_of_norm_le F ℂ R).preimage
    (RingOfIntegers.coe_injective.injOn)).subset fun x hx => ?_
  exact ⟨RingOfIntegers.isIntegral_coe x, fun φ => (norm_embedding_le_house _ φ).trans hx⟩

omit [NumberField F] in
private lemma norm_at_place_le_add_sub (w : InfinitePlace F) (x y : mixedSpace F) :
    normAtPlace w y ≤ normAtPlace w x + normAtPlace w (x - y) := by
  rcases isReal_or_isComplex w with hw | hw
  · simp only [normAtPlace_apply_of_isReal hw, Prod.fst_sub, Pi.sub_apply]
    simpa using norm_sub_le (x.1 ⟨w, hw⟩) (x.1 ⟨w, hw⟩ - y.1 ⟨w, hw⟩)
  · simp only [normAtPlace_apply_of_isComplex hw, Prod.snd_sub, Pi.sub_apply]
    simpa using norm_sub_le (x.2 ⟨w, hw⟩) (x.2 ⟨w, hw⟩ - y.2 ⟨w, hw⟩)

omit [NumberField F] in
private lemma norm_at_place_lt_of_mem_convex_body {ρ : ℝ≥0} {x : mixedSpace F}
    (hx : x ∈ convexBodyLT F fun _ => ρ) (w : InfinitePlace F) : normAtPlace w x < ρ := by
  rcases isReal_or_isComplex w with hw | hw
  · rw [normAtPlace_apply_of_isReal hw]
    simpa using Set.mem_univ_pi.1 hx.1 ⟨w, hw⟩
  · rw [normAtPlace_apply_of_isComplex hw]
    simpa using Set.mem_univ_pi.1 hx.2 ⟨w, hw⟩

omit [NumberField F] in
private lemma mem_convex_body_of_places_lt {ρ : ℝ≥0} {x : mixedSpace F}
    (h : ∀ w : InfinitePlace F, normAtPlace w x < ρ) : x ∈ convexBodyLT F fun _ => ρ := by
  refine ⟨Set.mem_univ_pi.2 fun w => ?_, Set.mem_univ_pi.2 fun w => ?_⟩
  · rw [mem_ball_zero_iff, ← normAtPlace_apply_of_isReal w.2]
    exact h w.1
  · rw [mem_ball_zero_iff, ← normAtPlace_apply_of_isComplex w.2]
    exact h w.1

open scoped Classical in
private lemma volume_constant_radius_convex_body (ρ : ℝ≥0) :
    volume (convexBodyLT F fun _ => ρ) = convexBodyLTFactor F * (ρ : ℝ≥0∞) ^ finrank ℚ F := by
  rw [convexBodyLT_volume, Finset.prod_pow_eq_pow_sum, sum_mult_eq, ENNReal.coe_pow]

private lemma volume_le_house_count_mul_volume {R : ℝ} (hR : 2 * idealApproximationConstant F ≤ R) :
    (R - idealApproximationConstant F) ^ finrank ℚ F ≤
      ({x : 𝓞 F | house (x : F) ≤ R}.ncard : ℝ) * (2 * idealApproximationConstant F) ^ finrank ℚ F := by
  classical
  have hμ : 0 < idealApproximationConstant F := ideal_approximation_constant_pos
  have hfin := finite_integers_of_house_le2 (F := F) R
  set T := hfin.toFinset
  set a : ℝ≥0 := ⟨R - idealApproximationConstant F, by linarith⟩
  set b : ℝ≥0 := ⟨2 * idealApproximationConstant F, by linarith⟩
  have hcover : (convexBodyLT F fun _ => a) ⊆ ⋃ u ∈ T,
      (· + -mixedEmbedding F (u : F)) ⁻¹' convexBodyLT F fun _ => b := by
    intro x hx
    obtain ⟨u, hu, hxu⟩ := fractional_ideal_approximation F 1 (fun _ => 1) one_ne_zero (fun _ => one_pos)
      (by simp) x
    obtain ⟨v, rfl⟩ := (FractionalIdeal.mem_one_iff _).1 hu
    simp only [mul_one] at hxu
    refine Set.mem_biUnion (x := v) ?_ ?_
    · rw [Finset.mem_coe, Set.Finite.mem_toFinset]
      change house (v : F) ≤ R
      refine house_le_of_places_le3 (by linarith) fun w => ?_
      have h1 := norm_at_place_le_add_sub w x (mixedEmbedding F (algebraMap (𝓞 F) F v))
      have h2 : normAtPlace w x < R - idealApproximationConstant F := norm_at_place_lt_of_mem_convex_body hx w
      rw [normAtPlace_apply] at h1
      have h3 := hxu w
      rw [RingOfIntegers.coe_eq_algebraMap]
      linarith
    · rw [Set.mem_preimage, ← sub_eq_add_neg]
      refine mem_convex_body_of_places_lt fun w => ?_
      change normAtPlace w _ < 2 * idealApproximationConstant F
      rw [← RingOfIntegers.coe_eq_algebraMap] at hxu
      linarith [hxu w]
  have hvol := (measure_mono (μ := volume) hcover).trans (measure_biUnion_finset_le T _)
  simp only [measure_preimage_add_right, volume_constant_radius_convex_body, Finset.sum_const, nsmul_eq_mul] at hvol
  rw [mul_left_comm] at hvol
  have hnn : convexBodyLTFactor F * a ^ finrank ℚ F ≤
      convexBodyLTFactor F * ((T.card : ℝ≥0) * b ^ finrank ℚ F) := by
    exact_mod_cast hvol
  have hc0 : 0 < convexBodyLTFactor F := pos_iff_ne_zero.2 (convexBodyLTFactor_ne_zero (K := F))
  have hle' := le_of_mul_le_mul_left hnn hc0
  have ha : (a : ℝ) = R - idealApproximationConstant F := rfl
  have hb : (b : ℝ) = 2 * idealApproximationConstant F := rfl
  rw [Set.ncard_eq_toFinset_card _ hfin, ← ha, ← hb]
  exact_mod_cast hle'

theorem house_count_lower_bound_by_volume : houseBallCardLowerBound := by
  intro F _ _ R hR
  have hμ : 0 < idealApproximationConstant F := ideal_approximation_constant_pos
  by_cases h2 : 2 * idealApproximationConstant F ≤ R
  · have key := volume_le_house_count_mul_volume h2
    calc (R / (4 * idealApproximationConstant F)) ^ finrank ℚ F
        ≤ ((R - idealApproximationConstant F) / (2 * idealApproximationConstant F)) ^ finrank ℚ F := by
          refine pow_le_pow_left₀ (by positivity) ?_ _
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith
      _ = (R - idealApproximationConstant F) ^ finrank ℚ F / (2 * idealApproximationConstant F) ^ finrank ℚ F := div_pow _ _ _
      _ ≤ _ := by
          rw [div_le_iff₀ (by positivity)]
          exact key
  · have h0 : (0 : 𝓞 F) ∈ {x : 𝓞 F | house (x : F) ≤ R} := by
      simpa [house] using hR
    have hn : 0 < {x : 𝓞 F | house (x : F) ≤ R}.ncard :=
      Set.ncard_pos (finite_integers_of_house_le2 R) |>.2 ⟨0, h0⟩
    calc (R / (4 * idealApproximationConstant F)) ^ finrank ℚ F ≤ 1 := by
          refine pow_le_one₀ (by positivity) ?_
          rw [div_le_one (by positivity)]
          linarith
      _ ≤ _ := by exact_mod_cast hn

theorem house_count_lower_bound : houseBallCardLowerBound := house_count_lower_bound_by_volume

end ArithmeticCore.NumberFields
