/- Reading edition
Combines integral scaling, archimedean size estimates and height comparisons for rescaled
cone coordinates to assemble an archimedean chart with bounded log heights of its
generator and auxiliary values.
-/

module
public import P.AbelianHeights.H.HeightEstimateToolkit

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open MvPolynomial NumberField Height Module

private lemma scaled_chart_coordinate_bounds (𝒞 : Cone) {L L' : Type} [Field L] [Field L'] [NumberField L']
    [Algebra L L'] (t : 𝒞.θ → L) (y : 𝒞.η → L') {s₀ : L} {H B absThetaBound : ℝ}
    (hB : 0 ≤ B) (hLc : 0 ≤ absThetaBound) (hH : B < H) {N : ℕ} (hNPos24 : 0 < N) (hN1 : Real.exp H ≤ N)
    (hN2 : (N : ℝ) ≤ Real.exp (H + 1)) (hint : ∀ a, IsIntegral ℤ (s₀ * t a))
    (hIntegral75 : ∀ j, IsIntegral ℤ (algebraMap L L' s₀ ^ 𝒞.wt j * y j))
    (hPlaceSpec2 : ∀ φ : L →+* ℂ, ∃ a, H - B ≤ Real.log ‖φ (s₀ * t a)‖ ∧
      ∀ a', Real.log ‖φ (s₀ * t a')‖ ≤ H + B)
    (hy : ∀ (φ : L' →+* ℂ) j, ‖φ (y j)‖ ≤
      Real.exp absThetaBound * (⨆ a, ‖φ (algebraMap L L' (t a))‖) ^ 𝒞.wt j) :
    (∀ v, IsIntegral ℤ (𝒞.scaledCoordinates s₀ t y v)) ∧
    (∀ (φ : L' →+* ℂ) v, ‖φ (𝒞.scaledCoordinates s₀ t y v)‖ ≤
      Real.exp (absThetaBound + (H + B) * (1 + ∑ j, (𝒞.wt j : ℝ)))) ∧
    (∀ v, 𝒞.scaledCoordinates (s₀ / N) t y v = 𝒞.scaledCoordinates s₀ t y v / (N : L') ^ 𝒞.lossWeight v) ∧
    (∀ φ : L' →+* ℂ, (∃ a, Real.exp (-(B + 1)) ≤ ‖φ (𝒞.scaledCoordinates (s₀ / N) t y (Sum.inl a))‖) ∧
      ∀ v, ‖φ (𝒞.scaledCoordinates (s₀ / N) t y v)‖ ≤ Real.exp (absThetaBound + B * (1 + ∑ j, (𝒞.wt j : ℝ)))) ∧
    ∀ v, logHeight₁ (𝒞.scaledCoordinates (s₀ / N) t y v) ≤
      finrank ℚ L' * (absThetaBound + (H + B) * (1 + ∑ j, (𝒞.wt j : ℝ)) +
        (1 + ∑ j, (𝒞.wt j : ℝ)) * (H + 1)) := by
  classical
  have hHBNonneg : 0 ≤ H + B := by linarith
  have hNCast : (0 : ℝ) < N := by exact_mod_cast hNPos24
  have hw0 : (0 : ℝ) ≤ ∑ j, (𝒞.wt j : ℝ) := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  have hNormLe47 : ∀ (φ : L' →+* ℂ) a, ‖φ (algebraMap L L' (s₀ * t a))‖ ≤ Real.exp (H + B) := by
    intro φ a
    obtain ⟨-, _, h⟩ := hPlaceSpec2 (φ.comp (algebraMap L L'))
    exact norm_le_exp_of_log_le (h a)
  have hxt : ∀ (φ : L' →+* ℂ) v,
      ‖φ (𝒞.scaledCoordinates s₀ t y v)‖ ≤ Real.exp (absThetaBound + (H + B) * 𝒞.lossWeight v) := by
    intro φ v
    rcases v with a | j
    · simp only [Cone.scaledCoordinates, Sum.elim_inl, Cone.lossWeight, Nat.cast_one, mul_one]
      exact (hNormLe47 φ a).trans (Real.exp_le_exp.mpr (by linarith))
    · simp only [Cone.scaledCoordinates, Sum.elim_inr, Cone.lossWeight, map_mul, map_pow, norm_mul,
        norm_pow]
      have hSupNonneg : 0 ≤ ⨆ a, ‖φ (algebraMap L L' (t a))‖ :=
        Real.iSup_nonneg fun _ => norm_nonneg _
      have hsup : ‖φ (algebraMap L L' s₀)‖ * (⨆ a, ‖φ (algebraMap L L' (t a))‖) ≤
          Real.exp (H + B) := by
        rw [Real.mul_iSup_of_nonneg (norm_nonneg _)]
        refine Real.iSup_le (fun a => ?_) (Real.exp_pos _).le
        have := hNormLe47 φ a
        rwa [map_mul, map_mul, norm_mul] at this
      calc ‖φ (algebraMap L L' s₀)‖ ^ 𝒞.wt j * ‖φ (y j)‖
          ≤ ‖φ (algebraMap L L' s₀)‖ ^ 𝒞.wt j *
              (Real.exp absThetaBound * (⨆ a, ‖φ (algebraMap L L' (t a))‖) ^ 𝒞.wt j) :=
            mul_le_mul_of_nonneg_left (hy φ j) (by positivity)
        _ = Real.exp absThetaBound *
              (‖φ (algebraMap L L' s₀)‖ * ⨆ a, ‖φ (algebraMap L L' (t a))‖) ^ 𝒞.wt j := by
            ring
        _ ≤ Real.exp absThetaBound * Real.exp (H + B) ^ 𝒞.wt j := by
            gcongr
        _ = Real.exp (absThetaBound + (H + B) * 𝒞.wt j) := by
            rw [← Real.exp_nat_mul, ← Real.exp_add]
            congr 1
            ring
  have hInnerDivN : ∀ v, 𝒞.scaledCoordinates (s₀ / N) t y v =
      𝒞.scaledCoordinates s₀ t y v / (N : L') ^ 𝒞.lossWeight v := by
    rintro (a | j)
    · simp only [Cone.scaledCoordinates, Sum.elim_inl, Cone.lossWeight, pow_one, map_mul, map_div₀,
        map_natCast]
      ring
    · simp only [Cone.scaledCoordinates, Sum.elim_inr, Cone.lossWeight, map_div₀, map_natCast, div_pow]
      ring
  have hExpLeNPow : ∀ v, Real.exp (H * 𝒞.lossWeight v) ≤ (N : ℝ) ^ 𝒞.lossWeight v := by
    intro v
    rw [mul_comm, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Real.exp_pos _).le hN1 _
  have hInnerNormBound : ∀ (φ : L' →+* ℂ) v,
      ‖φ (𝒞.scaledCoordinates s₀ t y v)‖ ≤ Real.exp (absThetaBound + (H + B) * (1 + ∑ j, (𝒞.wt j : ℝ))) := by
    intro φ v
    refine (hxt φ v).trans (Real.exp_le_exp.mpr ?_)
    have := lossWeight_le_one_add_sum 𝒞 v
    nlinarith
  have hInnerIntegral : ∀ v, IsIntegral ℤ (𝒞.scaledCoordinates s₀ t y v) := by
    rintro (a | j)
    · simp only [Cone.scaledCoordinates, Sum.elim_inl]
      exact (hint a).map (algebraMap L L').toIntAlgHom
    · simpa [Cone.scaledCoordinates] using hIntegral75 j
  refine ⟨hInnerIntegral, hInnerNormBound, hInnerDivN, fun φ => ⟨?_, fun v => ?_⟩, fun v => ?_⟩
  · obtain ⟨a, ha, -⟩ := hPlaceSpec2 (φ.comp (algebraMap L L'))
    refine ⟨a, ?_⟩
    rw [hInnerDivN]
    simp only [Cone.scaledCoordinates, Sum.elim_inl, Cone.lossWeight, pow_one, map_div₀, map_natCast,
      norm_div, Complex.norm_natCast]
    have h1 : Real.exp (H - B) ≤ ‖φ (algebraMap L L' (s₀ * t a))‖ :=
      exp_le_norm_of_le_log (by linarith) ha
    rw [le_div_iff₀ hNCast]
    calc Real.exp (-(B + 1)) * N ≤ Real.exp (-(B + 1)) * Real.exp (H + 1) := by gcongr
      _ = Real.exp (H - B) := by rw [← Real.exp_add]; congr 1; ring
      _ ≤ _ := h1
  · rw [hInnerDivN, map_div₀, map_pow, map_natCast, norm_div, norm_pow, Complex.norm_natCast,
      div_le_iff₀ (by positivity)]
    calc ‖φ (𝒞.scaledCoordinates s₀ t y v)‖ ≤ Real.exp (absThetaBound + (H + B) * 𝒞.lossWeight v) := hxt φ v
      _ = Real.exp (absThetaBound + B * 𝒞.lossWeight v) * Real.exp (H * 𝒞.lossWeight v) := by
          rw [← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp (absThetaBound + B * (1 + ∑ j, (𝒞.wt j : ℝ))) * (N : ℝ) ^ 𝒞.lossWeight v := by
          gcongr
          · exact lossWeight_le_one_add_sum 𝒞 v
          · exact hExpLeNPow v
  · rw [hInnerDivN, div_eq_mul_inv]
    have hLogNLe5 : Real.log N ≤ H + 1 := by
      rw [Real.log_le_iff_le_exp hNCast]
      exact hN2
    have hLogNNonneg : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast hNPos24)
    have hW := lossWeight_le_one_add_sum 𝒞 v
    have h1 := logHeight_le_of_integral_bound (hInnerIntegral v)
      (by positivity : (0 : ℝ) ≤ absThetaBound + (H + B) * (1 + ∑ j, (𝒞.wt j : ℝ))) (hInnerNormBound · v)
    have h2 : logHeight₁ (((N : L') ^ 𝒞.lossWeight v)⁻¹) ≤
        (1 + ∑ j, (𝒞.wt j : ℝ)) * (finrank ℚ L' * (H + 1)) := by
      rw [logHeight₁_inv, logHeight₁_pow]
      have h3 := log_height_nat_cast_le_of_ne_zero (K := L') N hNPos24.ne'
      have hd : (0 : ℝ) ≤ finrank ℚ L' := Nat.cast_nonneg _
      have h4 : logHeight₁ (N : L') ≤ finrank ℚ L' * (H + 1) :=
        h3.trans (mul_le_mul_of_nonneg_left hLogNLe5 hd)
      exact mul_le_mul hW h4 (zero_le_logHeight₁ _) (by linarith)
    calc logHeight₁ (𝒞.scaledCoordinates s₀ t y v * ((N : L') ^ 𝒞.lossWeight v)⁻¹)
        ≤ logHeight₁ (𝒞.scaledCoordinates s₀ t y v) + logHeight₁ (((N : L') ^ 𝒞.lossWeight v)⁻¹) :=
          logHeight₁_mul_le _ _
      _ ≤ _ := by nlinarith

private lemma log_height_one_pair_eq_log_height_one {K : Type} [Field K] [NumberField K] (x : K) :
    logHeight ![(1 : K), x] = logHeight₁ x := by
  rw [logHeight_swap, logHeight₁_eq_logHeight]

private lemma exists_coefficients_with_log_height_bound {L' : Type} [Field L'] [NumberField L'] {ι : Type}
    [Fintype ι] (g : ℕ)
    (u : ι → L') {s' : L'} (hs' : s' ≠ 0) {H' B' bu coeff13 : ℝ} (hB' : 0 ≤ B') (hOneLeH3 : B' < H')
    {N : ℕ} (hNPos24 : 0 < N) (hN1 : Real.exp H' ≤ N) (hN2 : (N : ℝ) ≤ Real.exp (H' + 1))
    (hint : ∀ f, IsIntegral ℤ (s' * u f))
    (hPlaceSpec2 : ∀ φ : L' →+* ℂ, ∃ f, H' - B' ≤ Real.log ‖φ (s' * u f)‖ ∧
      ∀ f', Real.log ‖φ (s' * u f')‖ ≤ H' + B')
    (hHeightLe43 : ∀ f, logHeight₁ (u f) ≤ finrank ℚ L' * bu)
    (hLiouville2 : ∀ (ω : ι → L') (B : ℝ), (∀ φ : L' →+* ℂ, ∃ f, Real.exp (-B) ≤ ‖φ (ω f)‖) →
      (∀ (φ : L' →+* ℂ) f, ‖φ (ω f)‖ ≤ Real.exp B) →
      ∃ A : ι → L', ∑ f, A f * ω f ^ g = 1 ∧
        (∀ (φ : L' →+* ℂ) f, ‖φ (A f)‖ ≤ Real.exp (coeff13 * (B + 1))) ∧
        ∀ f, logHeight ![(1 : L'), A f] ≤ coeff13 * (∑ f', logHeight ![(1 : L'), ω f'] +
          Real.log |(discr L' : ℝ)| + finrank ℚ L' * (B + 1))) :
    ∃ (G : L') (A : ι → L'), G ≠ 0 ∧ ∑ f, A f * u f ^ g = G ^ g ∧
      (∀ φ : L' →+* ℂ, (∃ f, Real.exp (-(B' + 1)) ≤ ‖φ (u f / G)‖) ∧
        ∀ f, ‖φ (u f / G)‖ ≤ Real.exp B') ∧
      (∀ (φ : L' →+* ℂ) f, ‖φ (A f)‖ ≤ Real.exp (|coeff13| * (B' + 2))) ∧
      logHeight ![(1 : L'), G] ≤ finrank ℚ L' * (2 * H' + B' + 1 + bu) ∧
      ∀ f, logHeight ![(1 : L'), A f] ≤
        |coeff13| * (Fintype.card ι * (finrank ℚ L' * (2 * H' + B' + 1)) +
          Real.log |(discr L' : ℝ)| + finrank ℚ L' * (B' + 2)) := by
  classical
  have hNCast : (N : L') ≠ 0 := by exact_mod_cast hNPos24.ne'
  have hNPos : (0 : ℝ) < N := by exact_mod_cast hNPos24
  have hLogNLe5 : Real.log N ≤ H' + 1 := by
    rw [Real.log_le_iff_le_exp hNPos]; exact hN2
  set G : L' := (N : L') / s' with hG
  have hGNe : G ≠ 0 := div_ne_zero hNCast hs'
  have hω : ∀ f, u f / G = s' * u f / N := by
    intro f; rw [hG]; field_simp
  have hnorm : ∀ (φ : L' →+* ℂ) f, ‖φ (u f / G)‖ = ‖φ (s' * u f)‖ / N := by
    intro φ f; rw [hω, map_div₀, norm_div, map_natCast, Complex.norm_natCast]
  have hNormLe47 : ∀ (φ : L' →+* ℂ) f, ‖φ (u f / G)‖ ≤ Real.exp B' := by
    intro φ f
    obtain ⟨_, _, h2⟩ := hPlaceSpec2 φ
    rw [hnorm, div_le_iff₀ hNPos]
    calc ‖φ (s' * u f)‖ ≤ Real.exp (H' + B') := norm_le_exp_of_log_le (h2 f)
      _ = Real.exp B' * Real.exp H' := by rw [← Real.exp_add]; ring_nf
      _ ≤ Real.exp B' * N := by gcongr
  have hNormLower : ∀ φ : L' →+* ℂ, ∃ f, Real.exp (-(B' + 1)) ≤ ‖φ (u f / G)‖ := by
    intro φ
    obtain ⟨f, h1, _⟩ := hPlaceSpec2 φ
    refine ⟨f, ?_⟩
    rw [hnorm, le_div_iff₀ hNPos]
    calc Real.exp (-(B' + 1)) * N ≤ Real.exp (-(B' + 1)) * Real.exp (H' + 1) := by gcongr
      _ = Real.exp (H' - B') := by rw [← Real.exp_add]; ring_nf
      _ ≤ ‖φ (s' * u f)‖ := exp_le_norm_of_le_log (by linarith) h1
  obtain ⟨A, hA1, hA2, hAProp⟩ := hLiouville2 (fun f => u f / G) (B' + 1) (fun φ => by simpa using hNormLower φ)
    (fun φ f => (hNormLe47 φ f).trans (Real.exp_le_exp.mpr (by linarith)))
  have hn : (0 : ℝ) ≤ finrank ℚ L' := Nat.cast_nonneg _
  have hhN : logHeight₁ (N : L') ≤ finrank ℚ L' * (H' + 1) :=
    (log_height_nat_cast_le_of_ne_zero N hNPos24.ne').trans (mul_le_mul_of_nonneg_left hLogNLe5 hn)
  have hHeightSU : ∀ f, logHeight₁ (s' * u f) ≤ finrank ℚ L' * (H' + B') := by
    intro f
    refine logHeight_le_of_integral_bound (hint f) (by linarith) fun φ => ?_
    obtain ⟨_, _, h2⟩ := hPlaceSpec2 φ
    exact norm_le_exp_of_log_le (h2 f)
  have hHeightQuot : ∀ f, logHeight₁ (u f / G) ≤ finrank ℚ L' * (2 * H' + B' + 1) := by
    intro f
    rw [hω, div_eq_mul_inv]
    calc logHeight₁ (s' * u f * (N : L')⁻¹)
        ≤ logHeight₁ (s' * u f) + logHeight₁ ((N : L')⁻¹) := logHeight₁_mul_le _ _
      _ = logHeight₁ (s' * u f) + logHeight₁ (N : L') := by rw [logHeight₁_inv]
      _ ≤ finrank ℚ L' * (H' + B') + finrank ℚ L' * (H' + 1) := add_le_add (hHeightSU f) hhN
      _ = finrank ℚ L' * (2 * H' + B' + 1) := by ring
  have hdisc : 0 ≤ Real.log |(discr L' : ℝ)| := by
    apply Real.log_nonneg
    have h0 := NumberField.discr_ne_zero L'
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs h0
  refine ⟨G, A, hGNe, ?_, fun φ => ⟨hNormLower φ, hNormLe47 φ⟩, ?_, ?_, ?_⟩
  · have hu' : ∀ f, u f = G * (u f / G) := fun f => by field_simp
    calc ∑ f, A f * u f ^ g = ∑ f, G ^ g * (A f * (u f / G) ^ g) := by
          refine Finset.sum_congr rfl fun f _ => ?_
          conv_lhs => rw [hu' f]
          ring
      _ = G ^ g := by rw [← Finset.mul_sum, hA1, mul_one]
  · intro φ f
    refine (hA2 φ f).trans (Real.exp_le_exp.mpr ?_)
    have : coeff13 * (B' + 1 + 1) ≤ |coeff13| * (B' + 1 + 1) :=
      mul_le_mul_of_nonneg_right (le_abs_self _) (by linarith)
    linarith
  · rw [log_height_one_pair_eq_log_height_one]
    let φ₀ : L' →+* ℂ := (Classical.arbitrary (InfinitePlace L')).embedding
    obtain ⟨f, h1, _⟩ := hPlaceSpec2 φ₀
    have hSUNe : s' * u f ≠ 0 := by
      intro h0
      rw [h0, map_zero, norm_zero, Real.log_zero] at h1
      linarith
    have huf : u f ≠ 0 := right_ne_zero_of_mul hSUNe
    have hHeightS : logHeight₁ s' ≤ finrank ℚ L' * (H' + B') + finrank ℚ L' * bu := by
      calc logHeight₁ s' = logHeight₁ (s' * u f * (u f)⁻¹) := by
            rw [mul_assoc, mul_inv_cancel₀ huf, mul_one]
        _ ≤ logHeight₁ (s' * u f) + logHeight₁ (u f)⁻¹ := logHeight₁_mul_le _ _
        _ = logHeight₁ (s' * u f) + logHeight₁ (u f) := by rw [logHeight₁_inv]
        _ ≤ _ := add_le_add (hHeightSU f) (hHeightLe43 f)
    calc logHeight₁ G = logHeight₁ ((N : L') * s'⁻¹) := by rw [hG, div_eq_mul_inv]
      _ ≤ logHeight₁ (N : L') + logHeight₁ s'⁻¹ := logHeight₁_mul_le _ _
      _ = logHeight₁ (N : L') + logHeight₁ s' := by rw [logHeight₁_inv]
      _ ≤ finrank ℚ L' * (H' + 1) + (finrank ℚ L' * (H' + B') + finrank ℚ L' * bu) :=
          add_le_add hhN hHeightS
      _ = finrank ℚ L' * (2 * H' + B' + 1 + bu) := by ring
  · intro f
    have hsum : ∑ f', logHeight ![(1 : L'), u f' / G] ≤
        Fintype.card ι * (finrank ℚ L' * (2 * H' + B' + 1)) := by
      simp_rw [log_height_one_pair_eq_log_height_one]
      calc ∑ f', logHeight₁ (u f' / G) ≤ ∑ _f' : ι, finrank ℚ L' * (2 * H' + B' + 1) :=
            Finset.sum_le_sum fun f' _ => hHeightQuot f'
        _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hs0 : 0 ≤ ∑ f', logHeight ![(1 : L'), u f' / G] :=
      Finset.sum_nonneg fun f' _ => logHeight_nonneg _
    have hSumNonneg : 0 ≤ ∑ f', logHeight ![(1 : L'), u f' / G] + Real.log |(discr L' : ℝ)| +
        finrank ℚ L' * (B' + 1 + 1) := by
      have : 0 ≤ (finrank ℚ L' : ℝ) * (B' + 1 + 1) := mul_nonneg hn (by linarith)
      linarith
    calc logHeight ![(1 : L'), A f] ≤ coeff13 * (∑ f', logHeight ![(1 : L'), u f' / G] +
          Real.log |(discr L' : ℝ)| + finrank ℚ L' * (B' + 1 + 1)) := hAProp f
      _ ≤ |coeff13| * (∑ f', logHeight ![(1 : L'), u f' / G] +
          Real.log |(discr L' : ℝ)| + finrank ℚ L' * (B' + 1 + 1)) :=
          mul_le_mul_of_nonneg_right (le_abs_self _) hSumNonneg
      _ ≤ _ := by
          apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
          have : (finrank ℚ L' : ℝ) * (B' + 1 + 1) = finrank ℚ L' * (B' + 2) := by ring
          linarith

theorem archimedean_chart_from_estimates : ArchimedeanChartFromEstimates := by
  intro hExistsCP hBS hLiouville2 hLogLeS hGEq 𝒞 g d K a₀ α
  obtain ⟨CP, hCP⟩ := hExistsCP d
  obtain ⟨cTheta, hCB⟩ := hBS d 𝒞.θ
  obtain ⟨cPhi, hCPhi⟩ := hBS d 𝒞.Φ
  obtain ⟨coeff13, hPairCB⟩ := hLiouville2 d g 𝒞.Φ
  obtain ⟨logConst, hLog⟩ := hLogLeS 𝒞
  obtain ⟨curveConst, hCD⟩ := hGEq 𝒞 d
  obtain ⟨P, hPDef⟩ : ∃ P : ℝ, P = |CP| := ⟨_, rfl⟩
  obtain ⟨B, hBDef⟩ : ∃ B : ℝ, B = |cTheta| := ⟨_, rfl⟩
  obtain ⟨B', hBPrimeDef⟩ : ∃ B' : ℝ, B' = |cPhi| := ⟨_, rfl⟩
  obtain ⟨Z, hZDef⟩ : ∃ Z : ℝ, Z = |coeff13| := ⟨_, rfl⟩
  obtain ⟨absThetaBound, hAbsMulDef⟩ : ∃ absThetaBound : ℝ, absThetaBound = |logConst| := ⟨_, rfl⟩
  obtain ⟨weightSum, hWeightSumDef⟩ : ∃ weightSum : ℝ, weightSum = 1 + ∑ j, (𝒞.wt j : ℝ) := ⟨_, rfl⟩
  obtain ⟨k, hKDef⟩ : ∃ k : ℝ, k = (𝒞.k₁ : ℝ) := ⟨_, rfl⟩
  obtain ⟨coeffSum, hCoeffSumDef⟩ : ∃ coeffSum : ℝ, coeffSum = ∑ f, ∑ e ∈ (𝒞.W f).support, |((𝒞.W f).coeff e : ℝ)| :=
    ⟨_, rfl⟩
  obtain ⟨degreeSum, hDegreeSumDef⟩ : ∃ degreeSum : ℕ, degreeSum = ∑ f, (𝒞.W f).totalDegree := ⟨_, rfl⟩
  obtain ⟨kernelBound, hInnerBoundDef⟩ : ∃ kernelBound : ℝ, kernelBound = absThetaBound + B * weightSum := ⟨_, rfl⟩
  obtain ⟨curveCriterion, hCurveCriterionDef⟩ : ∃ curveCriterion : ℝ, curveCriterion = Real.log (coeffSum + 1) + kernelBound * degreeSum := ⟨_, rfl⟩
  obtain ⟨Δ, hDelta⟩ : ∃ Δ : ℝ, Δ = d * (|K| + |curveConst|) := ⟨_, rfl⟩
  obtain ⟨C₁, hCOneDef⟩ : ∃ C₁ : ℝ, C₁ = (P + B + 1) * (Δ + d + 1) + 1 := ⟨_, rfl⟩
  obtain ⟨C₂, hCTwoDef⟩ : ∃ C₂ : ℝ, C₂ = B' * (d * (C₁ * k + k + curveCriterion) + Δ + 1) + B' + 1 :=
    ⟨_, rfl⟩
  have hP0 : 0 ≤ P := hPDef ▸ abs_nonneg _
  have hB0 : 0 ≤ B := hBDef ▸ abs_nonneg _
  have hBPrimeNonneg : 0 ≤ B' := hBPrimeDef ▸ abs_nonneg _
  have hZNonneg : 0 ≤ Z := hZDef ▸ abs_nonneg _
  have hPadNonneg : 0 ≤ absThetaBound := hAbsMulDef ▸ abs_nonneg _
  have hWeightSumGeOne : 1 ≤ weightSum := by
    have : (0 : ℝ) ≤ ∑ j, (𝒞.wt j : ℝ) := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
    rw [hWeightSumDef]; linarith
  have hKNonneg : 0 ≤ k := hKDef ▸ Nat.cast_nonneg _
  have hCoeffSumNonneg : 0 ≤ coeffSum :=
    hCoeffSumDef ▸ Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hKernelNonneg : 0 ≤ kernelBound := by rw [hInnerBoundDef]; positivity
  have hCriterionNonneg : 0 ≤ curveCriterion := by
    have := Real.log_nonneg (show (1 : ℝ) ≤ coeffSum + 1 by linarith)
    rw [hCurveCriterionDef]; positivity
  have hDNonneg : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  have hDeltaNonneg : 0 ≤ Δ := by rw [hDelta]; positivity
  have hC₁ : P + B + 2 ≤ C₁ := by
    have : (P + B + 1) * 1 ≤ (P + B + 1) * (Δ + d + 1) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    rw [hCOneDef]; linarith
  have hC₂ : B' + 1 ≤ C₂ := by
    have : 0 ≤ B' * (d * (C₁ * k + k + curveCriterion) + Δ + 1) := by
      have : 0 ≤ C₁ * k := mul_nonneg (by linarith) hKNonneg
      positivity
    rw [hCTwoDef]; linarith
  obtain ⟨C, hCDef⟩ : ∃ C : ℝ, C = (P + 1) + (kernelBound + B + 1) + (B' + 1) + Z * (B' + 2) +
    (2 * C₁ + P + 1) + (kernelBound + weightSum + 2 * weightSum * C₁) + (2 * C₂ + B' + 1 + 2 * k * C₁ + 2 * k + curveCriterion) +
    Z * (Fintype.card 𝒞.Φ * (2 * C₂ + B' + 1) + Δ + B' + 2) := ⟨_, rfl⟩
  have hZMulNonneg : 0 ≤ Z * (B' + 2) := by positivity
  have hZCardNonneg : 0 ≤ Z * (Fintype.card 𝒞.Φ * (2 * C₂ + B' + 1) + Δ + B' + 2) := by
    have : 0 ≤ C₂ := by linarith
    positivity
  have hWeightCOneNonneg : 0 ≤ 2 * weightSum * C₁ := by
    have : 0 ≤ C₁ := by linarith
    positivity
  have hKCOneNonneg : 0 ≤ 2 * k * C₁ := by
    have : 0 ≤ C₁ := by linarith
    positivity
  have hCBounds : P + 1 ≤ C ∧ kernelBound + B + 1 ≤ C ∧ B' + 1 ≤ C ∧ Z * (B' + 2) ≤ C ∧
      2 * C₁ + P + 1 ≤ C ∧ kernelBound + weightSum + 2 * weightSum * C₁ ≤ C ∧
      2 * C₂ + B' + 1 + 2 * k * C₁ + 2 * k + curveCriterion ≤ C ∧
      Z * (Fintype.card 𝒞.Φ * (2 * C₂ + B' + 1) + Δ + B' + 2) ≤ C := by
    have hCOneNonneg : 0 ≤ C₁ := by linarith only [hC₁, hP0, hB0]
    have hCTwoNonneg : 0 ≤ C₂ := by linarith only [hC₂, hBPrimeNonneg]
    rw [hCDef]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      linarith only [hP0, hB0, hBPrimeNonneg, hZMulNonneg, hZCardNonneg, hCOneNonneg, hCTwoNonneg, hWeightCOneNonneg, hKCOneNonneg, hKernelNonneg, hCriterionNonneg, hWeightSumGeOne, hKNonneg]
  obtain ⟨hPAddOneLeC, hKernelLeC, hBPrimeAddOneLeC, hZMulLeC, hRateEq, hAuxLeC, hLargeBound, hCA⟩ := hCBounds
  have hCPLeP : CP ≤ P := hPDef ▸ le_abs_self CP
  have hDeductionLeB : cTheta ≤ B := hBDef ▸ le_abs_self cTheta
  have hCPhiLeBPrime : cPhi ≤ B' := hBPrimeDef ▸ le_abs_self cPhi
  have hUniformLePad : logConst ≤ absThetaBound := hAbsMulDef ▸ le_abs_self logConst
  have hKernelEq : absThetaBound + B * (1 + ∑ j, (𝒞.wt j : ℝ)) = kernelBound := by rw [hInnerBoundDef, hWeightSumDef]
  refine ⟨C, ?_⟩
  intro L L' _ _ _ _ _ t y hData
  obtain ⟨hFinrankLPrimeLe, hgen, hrel, -, hRelSpec, ⟨f₀, hf₀⟩, hdisc⟩ := hData
  have hFinrankLGeOne : (1 : ℝ) ≤ finrank ℚ L := by exact_mod_cast (Module.finrank_pos : 0 < finrank ℚ L)
  have hFinrankLPrimeGeOne : (1 : ℝ) ≤ finrank ℚ L' := by
    exact_mod_cast (Module.finrank_pos : 0 < finrank ℚ L')
  have hFinrankLPrimeLeD : (finrank ℚ L' : ℝ) ≤ d := by exact_mod_cast hFinrankLPrimeLe
  have hHeightRatioNonneg : 0 ≤ normalizedLogHeight3 t := div_nonneg (logHeight_nonneg _) (Nat.cast_nonneg _)
  obtain ⟨T, hTDef⟩ : ∃ T : ℝ, T = normalizedLogHeight3 t + 1 := ⟨_, rfl⟩
  rw [← hTDef]
  rw [← hTDef] at hdisc
  have hTGeOne : 1 ≤ T := by linarith only [hHeightRatioNonneg, hTDef]
  have hHeightEq : logHeight t + finrank ℚ L = finrank ℚ L * T := by
    rw [hTDef, normalizedLogHeight3]
    field_simp
  obtain ⟨hRankL, hDL, hDiscEq⟩ := discriminant_bounds_of_tower hFinrankLPrimeLe hTGeOne hHeightEq hdisc (hCD L L' hFinrankLPrimeLe t y hgen hrel)
  rw [← hDelta] at hDL hDiscEq
  have hFinrankLLeD : (finrank ℚ L : ℝ) ≤ d := by exact_mod_cast hRankL
  have hLogHeightLe : logHeight t ≤ d * T := by
    have := mul_le_mul_of_nonneg_right hFinrankLLeD (by linarith only [hTGeOne] : (0 : ℝ) ≤ T)
    linarith only [this, hHeightEq, hFinrankLGeOne]
  have hLogDiscrL : 0 ≤ Real.log |(discr L : ℝ)| := Real.log_nonneg (by
    have := NumberField.discr_ne_zero L
    exact_mod_cast Int.one_le_abs this)
  have hLogDiscrLPrime : 0 ≤ Real.log |(discr L' : ℝ)| := Real.log_nonneg (by
    have := NumberField.discr_ne_zero L'
    exact_mod_cast Int.one_le_abs this)
  obtain ⟨H, hHDef⟩ : ∃ H : ℝ, H = C₁ * T := ⟨_, rfl⟩
  have hCOneLeH : C₁ ≤ H := by
    have := mul_le_mul_of_nonneg_left hTGeOne (show 0 ≤ C₁ by linarith only [hC₁, hP0, hB0])
    rw [hHDef]; linarith only [this]
  have hPBTwoLeH : P + B + 2 ≤ H := hC₁.trans hCOneLeH
  have hHNonneg : 0 ≤ H := by linarith only [hPBTwoLeH, hP0, hB0]
  have hPMulLeCOne : P * (Δ + 1) ≤ C₁ := by
    have : 0 ≤ P * d + (B + 1) * (Δ + d + 1) := by positivity
    rw [hCOneDef]; linarith only [this]
  have hBMulLeCOne : B * (d + Δ + 1) ≤ C₁ := by
    have : 0 ≤ (P + 1) * (Δ + d + 1) := by positivity
    rw [hCOneDef]; linarith only [this]
  have hCPMulLeH : ∀ D : ℝ, 0 ≤ D → D ≤ Δ * T → CP * (D + 1) ≤ H := by
    intro D hD0 hD
    calc CP * (D + 1) ≤ P * (D + 1) := mul_le_mul_of_nonneg_right hCPLeP (by linarith only [hD0])
      _ ≤ P * ((Δ + 1) * T) := mul_le_mul_of_nonneg_left (by linarith only [hD, hTGeOne]) hP0
      _ = (P * (Δ + 1)) * T := by ring
      _ ≤ C₁ * T := mul_le_mul_of_nonneg_right hPMulLeCOne (by linarith only [hTGeOne])
      _ = H := hHDef.symm
  have hDeductionLeH : cTheta * (logHeight t + Real.log |(discr L : ℝ)| + 1) ≤ H := by
    have h0 : 0 ≤ logHeight t + Real.log |(discr L : ℝ)| + 1 := by
      have := logHeight_nonneg t; linarith only [this, hLogDiscrL]
    calc cTheta * (logHeight t + Real.log |(discr L : ℝ)| + 1)
        ≤ B * (logHeight t + Real.log |(discr L : ℝ)| + 1) :=
          mul_le_mul_of_nonneg_right hDeductionLeB h0
      _ ≤ B * ((d + Δ + 1) * T) := mul_le_mul_of_nonneg_left (by linarith only [hLogHeightLe, hDL, hTGeOne]) hB0
      _ = (B * (d + Δ + 1)) * T := by ring
      _ ≤ C₁ * T := mul_le_mul_of_nonneg_right hBMulLeCOne (by linarith only [hTGeOne])
      _ = H := hHDef.symm
  obtain ⟨N, hNPos24, hN1, hN2⟩ := exists_nat_between_exp hHNonneg
  have hNNeZero2 : (N : L) ≠ 0 := Nat.cast_ne_zero.mpr hNPos24.ne'
  obtain ⟨θ, hThetaTop, hThetaLe, hGAux, hThetaPow⟩ := hCP L hRankL H (hCPMulLeH _ hLogDiscrL hDL)
  obtain ⟨θ', hThetaPrime, hMaxLtOne, hGPrimeAux, hThetaPrimePow⟩ := hCP L' hFinrankLPrimeLe H (hCPMulLeH _ hLogDiscrLPrime hDiscEq)
  have hCPLtH : CP < H := by linarith only [hCPLeP, hPBTwoLeH, hB0]
  obtain ⟨thetaData, hThetaData, hThetaEstimate, hThetaFinalBound⟩ := rescaled_generator_bounds θ hThetaTop hCPLtH hThetaLe hGAux hThetaPow hNPos24 hN1 hN2
  obtain ⟨thetaPrimeData, hThetaPrimeData, hThetaPrimeEstimate, hThetaPrimeFinalBound⟩ :=
    rescaled_generator_bounds θ' hThetaPrime hCPLtH hMaxLtOne hGPrimeAux hThetaPrimePow hNPos24 hN1 hN2
  have htne : t ≠ 0 := fun h => hRelSpec (by rw [h]; rfl)
  obtain ⟨s₀, hs₀, hint, hPlaceSpec2⟩ := hCB L hRankL t htne H hDeductionLeH
  obtain ⟨hIntegral75, hy⟩ := hLog L L' t y hrel
  have hExistsLargeCoord : ∀ φ : L →+* ℂ, ∃ a, H - B ≤ Real.log ‖φ (s₀ * t a)‖ ∧
      ∀ a', Real.log ‖φ (s₀ * t a')‖ ≤ H + B := by
    intro φ
    obtain ⟨a, h1, h2⟩ := hPlaceSpec2 φ
    exact ⟨a, by linarith only [h1, hDeductionLeB], fun a' => (h2 a').trans (by linarith only [hDeductionLeB])⟩
  have hy' : ∀ (φ : L' →+* ℂ) j, ‖φ (y j)‖ ≤
      Real.exp absThetaBound * (⨆ a, ‖φ (algebraMap L L' (t a))‖) ^ 𝒞.wt j := fun φ j =>
    (hy φ j).trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hUniformLePad)
      (pow_nonneg (Real.iSup_nonneg fun _ => norm_nonneg _) _))
  have hBLtH : B < H := by linarith only [hPBTwoLeH, hP0]
  obtain ⟨innerPoint, hInnerPointSpec, -, hxb, hxh⟩ :=
    scaled_chart_coordinate_bounds 𝒞 t y hB0 hPadNonneg hBLtH hNPos24 hN1 hN2 hint (hIntegral75 s₀ hint) hExistsLargeCoord hy'
  rw [hKernelEq] at hxb
  rw [← hWeightSumDef] at hxh
  have hNNeZeroLPrime : (N : L') ≠ 0 := Nat.cast_ne_zero.mpr hNPos24.ne'
  obtain ⟨u, hUDef⟩ : ∃ u : 𝒞.Φ → L',
      u = fun f => aeval (𝒞.scaledCoordinates (s₀ / N) t y) (𝒞.W f) := ⟨_, rfl⟩
  have hW : ∀ f, aeval (𝒞.scaledCoordinates s₀ t y) (𝒞.W f) =
      (N : L') ^ 𝒞.k₁ * aeval (𝒞.scaledCoordinates (s₀ / N) t y) (𝒞.W f) := by
    intro f
    simp only [aeval_scaled_eq_pow_mul, map_div₀, map_natCast, div_pow]
    field_simp
  have hWEvalBound : ∀ (φ : L' →+* ℂ) f, ‖φ (aeval (𝒞.scaledCoordinates (s₀ / N) t y) (𝒞.W f))‖ ≤
      Real.exp curveCriterion := fun φ f => by
    have := norm_aeval_cone_relation_le 𝒞 φ _ hKernelNonneg (hxb φ).2 f
    rwa [← hCoeffSumDef, ← hDegreeSumDef, ← hCurveCriterionDef] at this
  obtain ⟨hUBound, hUSpec⟩ := cone_relation_height_bounds 𝒞 _ _ hNPos24 hHNonneg hCriterionNonneg hN2 innerPoint hW hWEvalBound
  rw [← hKDef] at hUBound hUSpec
  have hHeightLe43 : ∀ f, logHeight₁ (u f) ≤ finrank ℚ L' * (2 * k * (H + 1) + curveCriterion) := by
    rw [hUDef]; exact hUBound
  have hsN : algebraMap L L' (s₀ / N) ≠ 0 :=
    (map_ne_zero _).mpr (div_ne_zero hs₀ hNNeZero2)
  have hUNeZero : u ≠ 0 := by
    intro h
    have h' := congrFun h f₀
    simp only [hUDef, aeval_scaled_eq_pow_mul, Pi.zero_apply] at h'
    exact mul_ne_zero (pow_ne_zero _ hsN) hf₀ h'
  have hKHNonneg : 0 ≤ k * (H + 1) + curveCriterion := by positivity
  have hLogHeightULe : logHeight u ≤ d * ((C₁ * k + k + curveCriterion) * T) := by
    have h2 : k * (H + 1) + curveCriterion ≤ (C₁ * k + k + curveCriterion) * T := by
      have a1 : k * 1 ≤ k * T := mul_le_mul_of_nonneg_left hTGeOne hKNonneg
      have a2 : curveCriterion * 1 ≤ curveCriterion * T := mul_le_mul_of_nonneg_left hTGeOne hCriterionNonneg
      rw [hHDef]; linarith only [a1, a2]
    rw [hUDef]
    exact hUSpec.trans (mul_le_mul hFinrankLPrimeLeD h2 hKHNonneg hDNonneg)
  obtain ⟨H', hHPrimeDef⟩ : ∃ H' : ℝ, H' = C₂ * T := ⟨_, rfl⟩
  have hCTwoLeHPrime : C₂ ≤ H' := by
    have := mul_le_mul_of_nonneg_left hTGeOne (show 0 ≤ C₂ by linarith only [hC₂, hBPrimeNonneg])
    rw [hHPrimeDef]; linarith only [this]
  have hHPrimeNonneg : 0 ≤ H' := by linarith only [hCTwoLeHPrime, hC₂, hBPrimeNonneg]
  have hCPhiLeHPrime : cPhi * (logHeight u + Real.log |(discr L' : ℝ)| + 1) ≤ H' := by
    have h0 : 0 ≤ logHeight u + Real.log |(discr L' : ℝ)| + 1 := by
      have := logHeight_nonneg u; linarith only [this, hLogDiscrLPrime]
    have hLogDiscBound : logHeight u + Real.log |(discr L' : ℝ)| + 1 ≤
        (d * (C₁ * k + k + curveCriterion) + Δ + 1) * T := by linarith only [hLogHeightULe, hDiscEq, hTGeOne]
    calc cPhi * (logHeight u + Real.log |(discr L' : ℝ)| + 1)
        ≤ B' * (logHeight u + Real.log |(discr L' : ℝ)| + 1) :=
          mul_le_mul_of_nonneg_right hCPhiLeBPrime h0
      _ ≤ B' * ((d * (C₁ * k + k + curveCriterion) + Δ + 1) * T) := mul_le_mul_of_nonneg_left hLogDiscBound hBPrimeNonneg
      _ = (B' * (d * (C₁ * k + k + curveCriterion) + Δ + 1)) * T := by ring
      _ ≤ C₂ * T := by
          have : B' * (d * (C₁ * k + k + curveCriterion) + Δ + 1) ≤ C₂ := by rw [hCTwoDef]; linarith only [hBPrimeNonneg]
          exact mul_le_mul_of_nonneg_right this (by linarith only [hTGeOne])
      _ = H' := hHPrimeDef.symm
  obtain ⟨s', hs', hint', hSPrimeSpec⟩ := hCPhi L' hFinrankLPrimeLe u hUNeZero H' hCPhiLeHPrime
  have hExistsLargeCoordU : ∀ φ : L' →+* ℂ, ∃ f, H' - B' ≤ Real.log ‖φ (s' * u f)‖ ∧
      ∀ f', Real.log ‖φ (s' * u f')‖ ≤ H' + B' := by
    intro φ
    obtain ⟨f, h1, h2⟩ := hSPrimeSpec φ
    exact ⟨f, by linarith only [h1, hCPhiLeBPrime], fun f' => (h2 f').trans (by linarith only [hCPhiLeBPrime])⟩
  have hBPrimeLtHPrime : B' < H' := by linarith only [hCTwoLeHPrime, hC₂]
  obtain ⟨N', hNPrimeNeZero, hOneLeN, hNPrimeLeSq⟩ := exists_nat_between_exp hHPrimeNonneg
  obtain ⟨G, A, hG, hsum, hω, hA, hGPrime, hAH⟩ :=
    exists_coefficients_with_log_height_bound g u hs' hBPrimeNonneg hBPrimeLtHPrime hNPrimeNeZero hOneLeN hNPrimeLeSq hint' hExistsLargeCoordU hHeightLe43 (hPairCB L' hFinrankLPrimeLe)
  rw [← hZDef] at hA hAH
  have hDivLe : ∀ {X h n : ℝ}, X ≤ C * T → 0 < n → h ≤ n * X → h / n ≤ C * T := by
    intro X h n hX hn hh
    rw [div_le_iff₀ hn]
    calc h ≤ n * X := hh
      _ ≤ n * (C * T) := mul_le_mul_of_nonneg_left hX hn.le
      _ = C * T * n := by ring
  have hFinrankLPos : (0 : ℝ) < finrank ℚ L := by linarith only [hFinrankLGeOne]
  have hFinrankLPrimePos : (0 : ℝ) < finrank ℚ L' := by linarith only [hFinrankLPrimeGeOne]
  have hTwoHLeCT : 2 * H + CP + 1 ≤ C * T := by
    have a1 : (P + 1) * 1 ≤ (P + 1) * T := mul_le_mul_of_nonneg_left hTGeOne (by linarith only [hP0])
    have a2 : (2 * C₁ + P + 1) * T ≤ C * T :=
      mul_le_mul_of_nonneg_right hRateEq (by linarith only [hTGeOne])
    rw [hHDef]; linarith only [a1, a2, hCPLeP]
  subst hUDef
  refine ⟨⟨(θ' : L') / N, (θ : L) / N, s₀ / N, G, A⟩,
    ⟨thetaPrimeData, thetaData, div_ne_zero hs₀ hNNeZero2, hG, hsum⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
    ?_, ?_, ?_, ?_, ?_⟩
  · exact fun φ => (hThetaPrimeData φ).trans (Real.exp_le_exp.mpr (by
      linarith only [hPAddOneLeC, hKernelLeC, hBPrimeAddOneLeC, hZMulLeC, hCPLeP, hKernelNonneg, hB0]))
  · exact fun φ ψ h => le_trans (Real.exp_le_exp.mpr (by
      linarith only [hPAddOneLeC, hKernelLeC, hBPrimeAddOneLeC, hZMulLeC, hCPLeP, hKernelNonneg, hB0])) (hThetaPrimeEstimate φ ψ h)
  · exact fun φ => (hThetaData φ).trans (Real.exp_le_exp.mpr (by
      linarith only [hPAddOneLeC, hKernelLeC, hBPrimeAddOneLeC, hZMulLeC, hCPLeP, hKernelNonneg, hB0]))
  · exact fun φ ψ h => le_trans (Real.exp_le_exp.mpr (by
      linarith only [hPAddOneLeC, hKernelLeC, hBPrimeAddOneLeC, hZMulLeC, hCPLeP, hKernelNonneg, hB0])) (hThetaEstimate φ ψ h)
  · intro φ
    obtain ⟨⟨a, ha⟩, hWitness⟩ := hxb φ
    refine ⟨⟨a, le_trans (Real.exp_le_exp.mpr (by
        linarith only [hPAddOneLeC, hKernelLeC, hBPrimeAddOneLeC, hZMulLeC, hCPLeP, hKernelNonneg, hB0])) ha⟩,
      fun v => (hWitness v).trans (Real.exp_le_exp.mpr (by
          linarith only [hPAddOneLeC, hKernelLeC, hBPrimeAddOneLeC, hZMulLeC, hCPLeP, hKernelNonneg, hB0]))⟩
  · intro φ
    obtain ⟨⟨f, hf⟩, hWitness⟩ := hω φ
    refine ⟨⟨f, le_trans (Real.exp_le_exp.mpr (by
        linarith only [hPAddOneLeC, hKernelLeC, hBPrimeAddOneLeC, hZMulLeC, hCPLeP, hKernelNonneg, hB0])) hf⟩,
      fun f => (hWitness f).trans (Real.exp_le_exp.mpr (by
          linarith only [hPAddOneLeC, hKernelLeC, hBPrimeAddOneLeC, hZMulLeC, hCPLeP, hKernelNonneg, hB0]))⟩
  · exact fun φ f => (hA φ f).trans (Real.exp_le_exp.mpr (by
      linarith only [hPAddOneLeC, hKernelLeC, hBPrimeAddOneLeC, hZMulLeC, hCPLeP, hKernelNonneg, hB0]))
  · exact hDivLe hTwoHLeCT hFinrankLPrimePos hThetaPrimeFinalBound
  · exact hDivLe hTwoHLeCT hFinrankLPos hThetaFinalBound
  · intro v
    rw [log_height_one_pair_eq_log_height_one]
    refine hDivLe ?_ hFinrankLPrimePos (hxh v)
    have a1 : (kernelBound + weightSum) * 1 ≤ (kernelBound + weightSum) * T :=
      mul_le_mul_of_nonneg_left hTGeOne (by linarith only [hKernelNonneg, hWeightSumGeOne])
    have a2 : (kernelBound + weightSum + 2 * weightSum * C₁) * T ≤ C * T :=
      mul_le_mul_of_nonneg_right hAuxLeC (by linarith only [hTGeOne])
    rw [hHDef]; linarith only [a1, a2, hInnerBoundDef]
  · refine hDivLe ?_ hFinrankLPrimePos hGPrime
    have a1 : (B' + 1 + 2 * k + curveCriterion) * 1 ≤ (B' + 1 + 2 * k + curveCriterion) * T :=
      mul_le_mul_of_nonneg_left hTGeOne (by linarith only [hBPrimeNonneg, hKNonneg, hCriterionNonneg])
    have a2 : (2 * C₂ + B' + 1 + 2 * k * C₁ + 2 * k + curveCriterion) * T ≤ C * T :=
      mul_le_mul_of_nonneg_right hLargeBound (by linarith only [hTGeOne])
    rw [hHDef, hHPrimeDef]; linarith only [a1, a2]
  · intro f
    have hc0 : (0 : ℝ) ≤ Fintype.card 𝒞.Φ := Nat.cast_nonneg _
    have hCardBound : (Fintype.card 𝒞.Φ : ℝ) * finrank ℚ L' * (B' + 1) ≤
        (Fintype.card 𝒞.Φ : ℝ) * finrank ℚ L' * ((B' + 1) * T) :=
      mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (by linarith only [hBPrimeNonneg]) hTGeOne)
        (by positivity)
    have hFinrankMulLe : (finrank ℚ L' : ℝ) * (B' + 2) ≤ finrank ℚ L' * ((B' + 2) * T) :=
      mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (by linarith only [hBPrimeNonneg]) hTGeOne)
        (by positivity)
    have hDeltaTLe : Δ * T ≤ finrank ℚ L' * (Δ * T) := by
      have : 0 ≤ Δ * T := mul_nonneg hDeltaNonneg (by linarith only [hTGeOne])
      exact le_mul_of_one_le_left this hFinrankLPrimeGeOne
    have hLogDiscBound : (Fintype.card 𝒞.Φ : ℝ) * (finrank ℚ L' * (2 * H' + B' + 1)) +
        Real.log |(discr L' : ℝ)| + finrank ℚ L' * (B' + 2) ≤
        finrank ℚ L' * ((Fintype.card 𝒞.Φ * (2 * C₂ + B' + 1) + Δ + B' + 2) * T) := by
      rw [hHPrimeDef]; linarith only [hCardBound, hFinrankMulLe, hDeltaTLe, hDiscEq]
    refine hDivLe (X := Z * (Fintype.card 𝒞.Φ * (2 * C₂ + B' + 1) + Δ + B' + 2) * T) ?_ hFinrankLPrimePos ?_
    · exact mul_le_mul_of_nonneg_right hCA (by linarith only [hTGeOne])
    · calc _ ≤ _ := hAH f
        _ ≤ Z * (finrank ℚ L' * ((Fintype.card 𝒞.Φ * (2 * C₂ + B' + 1) + Δ + B' + 2) * T)) :=
          mul_le_mul_of_nonneg_left hLogDiscBound hZNonneg
        _ = _ := by ring

end ArithmeticCore.AbelianHeights2
