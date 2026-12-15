/- Reading edition
Uses explicit logarithm estimates for the family with t ≥ 13 and a numerical contradiction
lemma to show no height bound with leading constant below 1 holds in genus two.
-/

import P.GeometricBounds.H.HyperellipticHeightSharpnessAssembly

noncomputable section

namespace ArithmeticCore.MilnorWood2.Algebra3

open NumberField Module Polynomial MeasureTheory Height IntermediateField
open scoped LaurentSeries ENNReal Real
open ArithmeticCore.MilnorWood2.Field ArithmeticCore.MilnorWood2.Genus2

namespace RootsHeightSharp

lemma finite_place_int_cast_le_one10 {F : Type} [Field F] [NumberField F] (w : FinitePlace F) (n : ℤ) :
    w (n : F) ≤ 1 :=
  IsNonarchimedean.apply_intCast_le_one (f := w) (by simp) (map_one w) (map_neg_eq_map w)
    (fun x y => w.add_le x y)

lemma finite_place_eq_one_of_int_mul_eq_one2 {F : Type} [Field F] [NumberField F] (w : FinitePlace F) (m n : ℤ)
    (h : w ((m * n : ℤ) : F) = 1) : w (m : F) = 1 ∧ w (n : F) = 1 := by
  have hm := finite_place_int_cast_le_one10 w m
  have hn := finite_place_int_cast_le_one10 w n
  have h0 : 0 ≤ w (m : F) := apply_nonneg w _
  have h1 : 0 ≤ w (n : F) := apply_nonneg w _
  rw [Int.cast_mul, map_mul] at h
  constructor <;> nlinarith

lemma map_sextic_family2 {Λ Λ' : Type} [CommRing Λ] [CommRing Λ'] (f : Λ →+* Λ') (t : Λ) :
    (sexticFamily t).map f = sexticFamily (f t) := by
  simp [sexticFamily, Polynomial.map_mul, Polynomial.map_add, Polynomial.map_sub]

lemma rat_infinite_place_mult_eq_one (v : InfinitePlace ℚ) : v.mult = 1 := by
  rw [Subsingleton.elim v Rat.infinitePlace]
  exact Rat.isReal_infinitePlace.mult_eq_one

lemma valuation_param_eq_one_of_ratio_lt_one {L : Type} [Field L] [Algebra ℚ L] (O : ValuationSubring L) (t : ℕ) (ht : 13 ≤ t)
    (a : ℚ) (ha : a = (3 * (t : ℚ) ^ 2 + 6 * t - 1) / (4 * ((t : ℚ) ^ 2 - 1)))
    (hWitness : O.valuation (algebraMap ℚ L a) < 1) : O.valuation ((t : ℤ) : L) = 1 := by
  have hDenomNe : ((t : ℚ) ^ 2 - 1) ≠ 0 := by
    have : (13 : ℚ) ≤ t := by exact_mod_cast ht
    nlinarith
  have key : a * (4 * ((t : ℚ) ^ 2 - 1)) = 3 * (t : ℚ) ^ 2 + 6 * t - 1 := by
    rw [ha]; field_simp
  have hEqA : algebraMap ℚ L a * (4 * ((t : L) ^ 2 - 1)) = (t : L) * (3 * t + 6) - 1 := by
    have := congrArg (algebraMap ℚ L) key
    simp only [map_mul, map_sub, map_add, map_pow, map_natCast, map_ofNat, map_one] at this
    rw [this]; ring
  have hmem : ∀ n : ℤ, (n : L) ∈ O := fun n => intCast_mem O n
  have hValLeOne : O.valuation (t : L) ≤ 1 := (O.valuation_le_one_iff _).2 (by exact_mod_cast hmem t)
  rw [Int.cast_natCast]
  by_contra hNonzero
  have hValLtOne : O.valuation (t : L) < 1 := lt_of_le_of_ne hValLeOne hNonzero
  have hs : O.valuation (3 * (t : L) + 6) ≤ 1 := (O.valuation_le_one_iff _).2 (by
    have : (3 * (t : L) + 6) = ((3 * (t : ℤ) + 6 : ℤ) : L) := by push_cast; ring
    rw [this]; exact hmem _)
  have hq : O.valuation (4 * ((t : L) ^ 2 - 1)) ≤ 1 := (O.valuation_le_one_iff _).2 (by
    have : 4 * ((t : L) ^ 2 - 1) = ((4 * ((t : ℤ) ^ 2 - 1) : ℤ) : L) := by push_cast; ring
    rw [this]; exact hmem _)
  have h1 : O.valuation ((t : L) * (3 * t + 6)) < 1 := by
    rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right' hs) hValLtOne
  have h2 : O.valuation ((t : L) * (3 * t + 6) - 1) = 1 := by
    rw [Valuation.map_sub_eq_of_lt_right _ (by rwa [Valuation.map_one]), Valuation.map_one]
  have h3 : O.valuation (algebraMap ℚ L a * (4 * ((t : L) ^ 2 - 1))) < 1 := by
    rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right' hq) hWitness
  rw [hEqA, h2] at h3
  exact lt_irrefl _ h3

lemma cubic_product_pos_and_log_le {t : ℝ} (ht : 13 ≤ t) : 0 < (t + 1) * (3 * t - 1) * (t - 3) ∧
    Real.log ((t + 1) * (3 * t - 1) * (t - 3)) ≤ Real.log 6 + 3 * Real.log t := by
  have h0 : 0 < (t + 1) * (3 * t - 1) * (t - 3) := by
    apply mul_pos (mul_pos _ _) _ <;> linarith
  refine ⟨h0, ?_⟩
  have e1 : (t + 1) * (3 * t - 1) ≤ 6 * t ^ 2 := by nlinarith
  have e2 : (t + 1) * (3 * t - 1) * (t - 3) ≤ 6 * t ^ 3 := by
    have := mul_le_mul e1 (by linarith : t - 3 ≤ t) (by linarith) (by positivity)
    linarith [show 6 * t ^ 2 * t = 6 * t ^ 3 by ring]
  calc Real.log ((t + 1) * (3 * t - 1) * (t - 3)) ≤ Real.log (6 * t ^ 3) := Real.log_le_log h0 e2
    _ = Real.log 6 + 3 * Real.log t := by
      rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]; push_cast; ring

lemma false_of_incompatible_height_bounds2 {a ap K C0 B L height8 : ℝ} (hap : ap = max a 0) (hHeightNonneg23 : 0 ≤ height8)
    (hps : height8 ≤ K + 3 * L) (hStrict6 : C0 + ap * K + B < 3 * (1 - ap) * L)
    (hLower40 : 3 * L - C0 ≤ a * height8 + B) : False := by
  have hApNonneg2 : 0 ≤ ap := hap ▸ le_max_right _ _
  have hBoundMul : a * height8 ≤ ap * (K + 3 * L) :=
    calc a * height8 ≤ ap * height8 := mul_le_mul_of_nonneg_right (hap ▸ le_max_left _ _) hHeightNonneg23
      _ ≤ ap * (K + 3 * L) := mul_le_mul_of_nonneg_left hps hApNonneg2
  nlinarith

end RootsHeightSharp

theorem sharp_roots_height_holds : FirstSharpnessFromSexticFamily := by
  intro hPBound hEntropyB hFBound hFAux hStep hFP a ha b B hF
  obtain ⟨R, hRSpec, hRBound2⟩ := hFAux
  obtain ⟨c, t₀, hc0, hMass⟩ := hStep
  set ap := max a 0 with hap
  have hapLt : ap < 1 := max_lt ha one_pos
  have hApNonneg2 : 0 ≤ ap := le_max_right _ _
  set K : ℝ := Real.log (small 2) + Real.log 6 with hK
  set C0 : ℝ := 5 + Real.log R + Real.log c + Real.log 8 with hCNonneg
  have hLogPos : 0 < Real.log 13 := Real.log_pos (by norm_num)
  have hden : 0 < 3 * (1 - ap) * Real.log 13 := by
    have : 0 < 1 - ap := by linarith
    positivity
  obtain ⟨j₁, hj₁⟩ := exists_nat_gt ((C0 + ap * K + B) / (3 * (1 - ap) * Real.log 13))
  obtain ⟨j, hj⟩ : ∃ j : ℕ, j = j₁ + t₀ + 1 := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t : ℕ, t = 13 ^ j := ⟨_, rfl⟩
  have hjLt : j < t := by rw [ht]; exact Nat.lt_pow_self (by norm_num)
  have htGe : 13 ≤ t := by rw [ht]; exact Nat.le_self_pow (by omega) 13
  have hT0Le : t₀ ≤ t := by omega
  have hLogT : Real.log t = j * Real.log 13 := by rw [ht]; push_cast; rw [Real.log_pow]
  have hStrict6 : C0 + ap * K + B < 3 * (1 - ap) * Real.log t := by
    rw [div_lt_iff₀ hden] at hj₁
    rw [hLogT]
    have : (j₁ : ℝ) ≤ j := by rw [hj]; push_cast; linarith
    nlinarith
  have htMod : ((t : ℕ) : ℤ) % 12 = 1 := by
    have h := Int.ModEq.pow j (show (13 : ℤ) ≡ 1 [ZMOD 12] by decide)
    rw [one_pow] at h
    rw [ht]; push_cast; exact h
  set a' : ℚ := (3 * (t : ℚ) ^ 2 + 6 * t - 1) / (4 * ((t : ℚ) ^ 2 - 1)) with ha'
  obtain ⟨⟨b', hbNe, hb'⟩, habs, hValBound, hHeightBound⟩ := hFP t a' htGe rfl
  have htInt : (13 : ℤ) ≤ t := by exact_mod_cast htGe
  set M : ℤ := ((t : ℤ) + 1) * (3 * t - 1) * (t - 3) with hM
  have hMPos : 0 < M := mul_pos (mul_pos (by omega) (by omega)) (by omega)
  set N : ℤ := 6 * ((t : ℤ) * M) with hN
  set n : ℤ := (small 2 : ℤ) * M with hn
  have hs0 : 0 < small 2 := Nat.factorial_pos _
  have hNNe : N ≠ 0 := mul_ne_zero (by norm_num) (mul_ne_zero (by omega) hMPos.ne')
  have hnNe : n ≠ 0 := mul_ne_zero (by exact_mod_cast hs0.ne') hMPos.ne'
  have hTwoBound5 : HasGoodHyperellipticReductionAwayFrom (1 + 1) (sexticFamily (t : ℤ)) N := by
    intro κ _ hKappa
    rw [RootsHeightSharp.map_sextic_family2]
    simp only [hN, hM, Int.cast_mul, Int.cast_ofNat, Int.cast_add, Int.cast_sub, Int.cast_one,
      Int.cast_natCast] at hKappa
    obtain ⟨h2Ne, hp⟩ := mul_ne_zero_iff.1 hKappa
    simp only [eq_intCast, Int.cast_natCast]
    exact (hFBound κ (t : κ) h2Ne).1 (by rw [show (t : κ) * (t + 1) * (3 * t - 1) * (t - 3) =
      (t : κ) * ((t + 1) * (3 * t -          1) * (t - 3)) by ring]; exact hp)
  obtain ⟨S, hS, hS0, hSSpec⟩ := hPBound ℚ n hnNe
  have hp : ∀ v : InfinitePlace ℚ, (C ((t : ℚ) / c) * (X - 1)).natDegree ≤ 1 ∧
      (C ((t : ℚ) / c) * (X - 1)).eval a' ≠ 0 ∧ ∀ σ : ℚ →+* ℂ, InfinitePlace.mk σ = v →
        4 * mass2 ((C ((t : ℚ) / c) * (X - 1)).map σ) ((sexticFamily (t : ℤ)).map (Int.castRingHom ℂ))
          ≤ 1 := by
    intro v
    refine ⟨by compute_degree!, ?_, fun σ _ => ?_⟩
    · simp only [eval_mul, eval_C, eval_sub, eval_X, eval_one]
      refine mul_ne_zero (div_ne_zero (by positivity) (by exact_mod_cast hc0)) fun h => ?_
      rw [h, abs_zero] at hValBound
      norm_num at hValBound
    · rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_sub, Polynomial.map_X,
        Polynomial.map_one, RootsHeightSharp.map_sextic_family2]
      simp only [map_div₀, map_natCast]
      exact hMass t hT0Le
  have hDerivClaim : ∀ (L : Type) [Field L] [Algebra ℚ L] (D : Derivation ℤ L L)
      (O : ValuationSubring L) (x y : L), y ≠ 0 → y ^ 2 = aeval x (sexticFamily (t : ℤ)) →
        HasLogDerivativeValuationBound O D x y (R * x ^ 1 / y * D x) ∧
          (O.valuation (algebraMap ℚ L a') < 1 → HasLogDerivativeValuationBound O D x y (R / y * D x)) := by
    intro L _ _ D O x y hy hxy
    have h := hRBound2 (t : ℤ) L D O x y htMod hy hxy
    exact ⟨by simpa only [pow_one] using h.1, fun hWitness => h.2 (RootsHeightSharp.valuation_param_eq_one_of_ratio_lt_one O t htGe a' rfl hWitness)⟩
  obtain ⟨A, hA, hASpec, hLower40⟩ := hEntropyB ℚ 1 R (sexticFamily (t : ℤ)) N a' b'
    (fun _ => C ((t : ℚ) / c) * (X - 1)) hNNe hRSpec hTwoBound5 hbNe hb' hp hDerivClaim
  have hS' : ∀ w ∉ S, HasSmoothIntegralModel 2 A w.1 := by
    intro w hw
    obtain ⟨hPlaceOneLeft, hPlaceOneRight⟩ := RootsHeightSharp.finite_place_eq_one_of_int_mul_eq_one2 w (small 2) M (hS w hw)
    have hPlaceCopy := hPlaceOneLeft
    have h78Dvd : 78 ∣ small 2 := by
      unfold small; exact Nat.dvd_factorial (by norm_num) (by norm_num)
    obtain ⟨q, hq⟩ : (78 : ℤ) ∣ (small 2 : ℤ) := by exact_mod_cast h78Dvd
    rw [hq] at hPlaceOneLeft
    have hPosDiv := (RootsHeightSharp.finite_place_eq_one_of_int_mul_eq_one2 w 78 q hPlaceOneLeft).1
    have hPlace6 := RootsHeightSharp.finite_place_eq_one_of_int_mul_eq_one2 w 6 13 (by norm_num at hPosDiv ⊢; exact hPosDiv)
    have htOne : w (((t : ℕ) : ℤ) : ℚ) = 1 := by
      have h13 := hPlace6.2
      rw [ht]; push_cast; rw [map_pow]; norm_num at h13; rw [h13, one_pow]
    have hN1 : w ((N : ℤ) : ℚ) = 1 := by
      show w (((6 * ((t : ℤ) * M)) : ℤ) : ℚ) = 1
      rw [Int.cast_mul, Int.cast_mul, map_mul, map_mul, hPlace6.1, htOne, hPlaceOneRight]; norm_num
    rw [Int.cast_natCast] at hPlaceCopy
    exact hASpec w hN1 hPlaceCopy
  have hFApplied := @hF ℚ ℚ _ _ _ _ (Algebra.id ℚ) (by simp) A S hA hS' 1 one_pos
  have hb := hLower40 _ hFApplied
  simp only [Nat.cast_one, one_mul, Module.finrank_self, Rat.numberField_discr, Int.cast_one,
    abs_one, Real.log_one, mul_zero, add_zero, Fintype.sum_unique, RootsHeightSharp.rat_infinite_place_mult_eq_one,
    Rat.infinitePlace_apply, eval_mul, eval_C, eval_sub, eval_X, eval_one] at hb
  have hc : (0 : ℝ) < c := by exact_mod_cast Nat.pos_of_ne_zero hc0
  have htReal : (13 : ℝ) ≤ t := by exact_mod_cast htGe
  have htPos : (0 : ℝ) < t := by linarith only [htReal]
  have hPosLogA : log⁺ ((|a'| : ℚ) : ℝ) = 0 := (Real.posLog_eq_zero_iff _).2 (by
    rw [Rat.cast_abs, abs_abs]; exact_mod_cast habs)
  have hlg : Real.log t - (Real.log 8 + Real.log c) ≤
      Real.log ((|(t : ℚ) / c * (a' - 1)| : ℚ) : ℝ) := by
    have hEighth : ((1 / 8 : ℚ) : ℝ) ≤ ((|a' - 1| : ℚ) : ℝ) := Rat.cast_le.2 hValBound
    have hx : (t : ℝ) / (8 * c) ≤ ((|(t : ℚ) / c * (a' - 1)| : ℚ) : ℝ) := by
      rw [show (|(t : ℚ) / c * (a' - 1)| : ℚ) = t / c * |a' - 1| by
        rw [abs_mul, abs_of_pos (by positivity : (0 : ℚ) < t / c)]]
      push_cast at hEighth ⊢
      calc (t : ℝ) / (8 * c) = t / c * (1 / 8) := by field_simp
        _ ≤ t / c * |(a' : ℝ) - 1| := by gcongr
    have := Real.log_le_log (by positivity) hx
    rwa [Real.log_div htPos.ne' (by positivity), Real.log_mul (by norm_num) hc.ne'] at this
  have hSmallPos : (0 : ℝ) < small 2 := by exact_mod_cast hs0
  have hnR : ((n : ℤ) : ℝ) = (small 2 : ℝ) * (((t : ℝ) + 1) * (3 * t - 1) * (t - 3)) := by
    show ((((small 2 : ℕ) : ℤ) * (((t : ℤ) + 1) * (3 * t - 1) * (t - 3)) : ℤ) : ℝ) = _
    push_cast; ring
  obtain ⟨hLogCubic, hLogCubicBound⟩ := RootsHeightSharp.cubic_product_pos_and_log_le htReal
  have hps : primeSum2 (S : Set (FinitePlace ℚ)) ≤ K + 3 * Real.log t := by
    have h := hSSpec
    rw [Module.finrank_self, Nat.cast_one, one_mul, hnR, abs_of_pos (mul_pos hSmallPos hLogCubic),
      Real.log_mul hSmallPos.ne' hLogCubic.ne'] at h
    rw [hK]; linarith only [h, hLogCubicBound]
  rw [hPosLogA, sub_zero] at hb
  exact RootsHeightSharp.false_of_incompatible_height_bounds2 hap hS0 hps hStrict6
    (by linarith only [hb, hHeightBound, hlg, hCNonneg])

end ArithmeticCore.MilnorWood2.Algebra3
