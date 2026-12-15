/- Reading edition
Expresses vertical slice lengths of signed discriminant regions as differences of square
roots and proves they are unimodal and bounded above by √V.
-/

module
public import P.Consequences.L.LatticeCountsAndLocalDensityStatements

public section

namespace ArithmeticResults.ConductorCount2

open ArithmeticResults.DiscriminantCounting MeasureTheory Set

private noncomputable def squareBandLength (X u : ℝ) : ℝ := 2 * (√(u + X / 27) - √u)

private lemma volume_between_symmetric_intervals {S : Set ℝ} {r : ℝ} (h₁ : Ioo (-r) r ⊆ S)
    (h₂ : S ⊆ Icc (-r) r) : volume S = ENNReal.ofReal (2 * r) := by
  refine le_antisymm ((measure_mono h₂).trans_eq ?_) ((le_of_eq ?_).trans (measure_mono h₁))
  · rw [Real.volume_Icc]; congr 1; ring
  · rw [Real.volume_Ioo]; congr 1; ring

private lemma volume_sq_le (v : ℝ) : volume {b : ℝ | b ^ 2 ≤ v} = ENNReal.ofReal (2 * √v) :=
  volume_between_symmetric_intervals (fun _ hb => (Real.sq_lt.mpr hb).le)
    (fun _ hb => abs_le.mp (Real.abs_le_sqrt hb))

private lemma volume_sq_lt (v : ℝ) : volume {b : ℝ | b ^ 2 < v} = ENNReal.ofReal (2 * √v) :=
  volume_between_symmetric_intervals (fun _ hb => Real.sq_lt.mpr hb)
    (fun _ hb => abs_le.mp (Real.abs_le_sqrt (le_of_lt hb)))

private lemma volume_lt_sq_le (u c : ℝ) (hc : 0 ≤ c) :
    volume {b : ℝ | u < b ^ 2 ∧ b ^ 2 ≤ u + c} = ENNReal.ofReal (2 * (√(u + c) - √u)) := by
  have hSetDiff : {b : ℝ | u < b ^ 2 ∧ b ^ 2 ≤ u + c} = {b | b ^ 2 ≤ u + c} \ {b | b ^ 2 ≤ u} := by
    ext b
    exact ⟨fun ⟨h₁, h₂⟩ => ⟨h₂, not_le.mpr h₁⟩, fun ⟨h₁, h₂⟩ => ⟨lt_of_not_ge h₂, h₁⟩⟩
  have hsub : {b : ℝ | b ^ 2 ≤ u} ⊆ {b | b ^ 2 ≤ u + c} := fun b (hb : b ^ 2 ≤ u) =>
    show b ^ 2 ≤ u + c by linarith
  rw [hSetDiff, measure_sdiff hsub
    (measurableSet_le (by fun_prop) measurable_const).nullMeasurableSet
    (by rw [volume_sq_le]; exact ENNReal.ofReal_ne_top), volume_sq_le, volume_sq_le, mul_sub,
    ENNReal.ofReal_sub _ (by positivity)]

private lemma volume_le_sq_lt (u c : ℝ) (hc : 0 ≤ c) :
    volume {b : ℝ | u ≤ b ^ 2 ∧ b ^ 2 < u + c} = ENNReal.ofReal (2 * (√(u + c) - √u)) := by
  have hSetDiff : {b : ℝ | u ≤ b ^ 2 ∧ b ^ 2 < u + c} = {b | b ^ 2 < u + c} \ {b | b ^ 2 < u} := by
    ext b
    exact ⟨fun ⟨h₁, h₂⟩ => ⟨h₂, not_lt.mpr h₁⟩, fun ⟨h₁, h₂⟩ => ⟨le_of_not_gt h₂, h₁⟩⟩
  have hsub : {b : ℝ | b ^ 2 < u} ⊆ {b | b ^ 2 < u + c} := fun b (hb : b ^ 2 < u) =>
    show b ^ 2 < u + c by linarith
  rw [hSetDiff, measure_sdiff hsub
    (measurableSet_lt (by fun_prop) measurable_const).nullMeasurableSet
    (by rw [volume_sq_lt]; exact ENNReal.ofReal_ne_top), volume_sq_lt, volume_sq_lt, mul_sub,
    ENNReal.ofReal_sub _ (by positivity)]

private lemma square_band_length_nonneg {X : ℝ} (hX : 0 ≤ X) (u : ℝ) : 0 ≤ squareBandLength X u := by
  have := Real.sqrt_le_sqrt (show u ≤ u + X / 27 by linarith)
  unfold squareBandLength
  linarith

private lemma square_band_length_le {X : ℝ} (hX : 0 ≤ X) (u : ℝ) :
    squareBandLength X u ≤ 2 * √(X / 27) := by
  unfold squareBandLength
  rcases le_total u 0 with hu | hu
  · have := Real.sqrt_le_sqrt (show u + X / 27 ≤ X / 27 by linarith)
    rw [Real.sqrt_eq_zero'.mpr hu]
    linarith
  · have h₁ := Real.sq_sqrt hu
    have h₂ := Real.sq_sqrt (show 0 ≤ X / 27 by positivity)
    have h₃ := mul_nonneg (Real.sqrt_nonneg u) (Real.sqrt_nonneg (X / 27))
    have h₄ : √(u + X / 27) ≤ √((√u + √(X / 27)) ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
    rw [Real.sqrt_sq (by positivity)] at h₄
    linarith

private lemma square_band_monotone_nonpos (X : ℝ) : MonotoneOn (squareBandLength X) (Iic 0) := by
  intro u (hu : u ≤ 0) v (hWitness : v ≤ 0) huv
  simp only [squareBandLength, Real.sqrt_eq_zero'.mpr hu, Real.sqrt_eq_zero'.mpr hWitness]
  gcongr

private lemma square_band_antitone_nonneg {X : ℝ} (hX : 0 ≤ X) :
    AntitoneOn (squareBandLength X) (Ici 0) := by
  intro u (hu : 0 ≤ u) v (hWitness : 0 ≤ v) huv
  have hc : 0 ≤ X / 27 := by positivity
  have key : √(v + X / 27) * √u ≤ √(u + X / 27) * √v := by
    rw [← Real.sqrt_mul (show 0 ≤ v + X / 27 by linarith) u,
      ← Real.sqrt_mul (show 0 ≤ u + X / 27 by linarith) v]
    exact Real.sqrt_le_sqrt (by nlinarith [mul_le_mul_of_nonneg_left huv hc])
  have hsq : (√(v + X / 27) + √u) ^ 2 ≤ (√(u + X / 27) + √v) ^ 2 := by
    nlinarith [Real.sq_sqrt (show 0 ≤ v + X / 27 by linarith), Real.sq_sqrt hu,
      Real.sq_sqrt (show 0 ≤ u + X / 27 by linarith), Real.sq_sqrt hWitness]
  have := (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).mp hsq
  unfold squareBandLength
  linarith

private lemma signed_slice_eq_square_band {σ : ℤ} (hσ : σ = 1 ∨ σ = -1) {X : ℝ} (hX : 0 ≤ X) :
    ∃ s : ℝ, s ≤ 0 ∧ verticalSliceLength σ X = fun a => squareBandLength X ((s - 4 * a ^ 3) / 27) := by
  rcases hσ with rfl | rfl
  · refine ⟨0, le_rfl, funext fun a => ?_⟩
    have : {b : ℝ | (a, b) ∈ signedDiscriminantRegion 1 X} =
        {b | (0 - 4 * a ^ 3) / 27 < b ^ 2 ∧ b ^ 2 ≤ (0 - 4 * a ^ 3) / 27 + X / 27} := by
      ext b
      simp only [signedDiscriminantRegion, Int.cast_one, one_mul]
      exact ⟨fun ⟨h₁, h₂⟩ => ⟨by linarith, by linarith⟩, fun ⟨h₁, h₂⟩ => ⟨by linarith, by linarith⟩⟩
    rw [verticalSliceLength, this, volume_lt_sq_le _ _ (by positivity), ← squareBandLength,
      ENNReal.toReal_ofReal (square_band_length_nonneg hX _)]
  · refine ⟨-X, by linarith, funext fun a => ?_⟩
    have : {b : ℝ | (a, b) ∈ signedDiscriminantRegion (-1) X} =
        {b | (-X - 4 * a ^ 3) / 27 ≤ b ^ 2 ∧ b ^ 2 < (-X - 4 * a ^ 3) / 27 + X / 27} := by
      ext b
      simp only [signedDiscriminantRegion, Int.cast_neg, Int.cast_one, neg_one_mul]
      exact ⟨fun ⟨h₁, h₂⟩ => ⟨by linarith, by linarith⟩, fun ⟨h₁, h₂⟩ => ⟨by linarith, by linarith⟩⟩
    rw [verticalSliceLength, this, volume_le_sq_lt _ _ (by positivity), ← squareBandLength,
      ENNReal.toReal_ofReal (square_band_length_nonneg hX _)]

private lemma cubic_square_band_unimodal {X s : ℝ} (hX : 0 ≤ X) (hs : s ≤ 0) :
    ∃ c : ℝ, MonotoneOn (fun a => squareBandLength X ((s - 4 * a ^ 3) / 27)) (Iic c) ∧
      AntitoneOn (fun a => squareBandLength X ((s - 4 * a ^ 3) / 27)) (Ici c) := by
  obtain ⟨c, hc⟩ : ∃ c : ℝ, 4 * c ^ 3 = s := ⟨-(-s / 4) ^ (((3 : ℕ) : ℝ)⁻¹), by
    rw [neg_pow, Real.rpow_inv_natCast_pow (by linarith) (by norm_num)]; ring⟩
  have hodd : Odd 3 := ⟨1, by norm_num⟩
  refine ⟨c, fun a (ha : a ≤ c) b (hb : b ≤ c) hab => ?_, fun a (ha : c ≤ a) b _ hab => ?_⟩
  · have h₁ := hodd.pow_le_pow.mpr hab
    have h₂ := hodd.pow_le_pow.mpr hb
    exact square_band_antitone_nonneg hX (show (0 : ℝ) ≤ (s - 4 * b ^ 3) / 27 by linarith)
      (show (0 : ℝ) ≤ (s - 4 * a ^ 3) / 27 by linarith) (by linarith)
  · have h₁ := hodd.pow_le_pow.mpr hab
    have h₂ := hodd.pow_le_pow.mpr ha
    exact square_band_monotone_nonpos X (show (s - 4 * b ^ 3) / 27 ≤ 0 by linarith)
      (show (s - 4 * a ^ 3) / 27 ≤ 0 by linarith) (by linarith)

theorem signed_slice_bounds_and_unimodality : SignedSliceBoundsAndUnimodality := by
  intro σ hσ V hV
  obtain ⟨s, hs, hsBound⟩ := signed_slice_eq_square_band hσ hV
  have hSqrtLeRpow : 2 * √(V / 27) ≤ V ^ ((1 : ℝ) / 2) := by
    rw [← Real.sqrt_eq_rpow]
    nlinarith [Real.sq_sqrt (show 0 ≤ V / 27 by positivity), Real.sq_sqrt hV,
      Real.sqrt_nonneg (V / 27), Real.sqrt_nonneg V]
  rw [hsBound]
  exact ⟨fun a => ⟨square_band_length_nonneg hV _, (square_band_length_le hV _).trans hSqrtLeRpow⟩,
    cubic_square_band_unimodal hV hs⟩

end ArithmeticResults.ConductorCount2
