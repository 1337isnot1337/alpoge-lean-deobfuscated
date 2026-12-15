/- Reading edition
Proves a local criterion for points on y² = x³ + ax + b over characteristic zero fields,
deducing unit absolute values of chosen coordinate expressions from bounds on slope
quantities.
-/

module
public import P.Consequences.I.IntegralPointAndThueBoundStatements

@[expose] public section

noncomputable section
namespace ArithmeticResults.Integral
open NumberField Height Module Polynomial ArithmeticCore.V StatementData ArithmeticResults.Curves2

theorem local_integrality_absolute_value : EllipticLocalEstimates := by
  intro F _ _ w a b x y hE hx hy hd
  have h2 : (2 : F) ≠ 0 := two_ne_zero
  have hD : (3 * x ^ 2 + a) / 2 ≠ 0 := div_ne_zero hd h2
  have hSubLe5 : ∀ u v : F, w (u - v) ≤ w u + w v := fun u v => by
    simpa [sub_eq_add_neg] using w.add_le u (-v)
  refine ⟨fun μ hA hB hC => ?_, fun hna h6 ha hb hx1 hΔ => ?_⟩
  · have hμ : 0 ≤ μ := (w.nonneg _).trans hA
    have e1 : 3 * x = (3 * x ^ 2 + a) / 2 / y * (3 * x * y / ((3 * x ^ 2 + a) / 2)) := by
      field_simp
    have e2 : 3 * y = 3 * x * (y / x) := by field_simp
    have e3 : 3 * a = 2 * (3 * x * (y / x) * ((3 * x ^ 2 + a) / 2 / y)) - (3 * x) ^ 2 := by
      field_simp
      ring
    have hEstimate12 : 27 * b = 3 * (3 * y) ^ 2 - (3 * x) ^ 3 - 3 * (3 * a) * (3 * x) := by
      linear_combination -27 * hE
    have hWidthBound : w (3 * x) ≤ μ ^ 2 := by
      rw [e1, map_mul, show μ ^ 2 = μ * μ by ring]
      exact mul_le_mul hB hC (w.nonneg _) hμ
    have copyTailWeight : w (3 * y) ≤ μ ^ 3 := by
      rw [e2, map_mul, show μ ^ 3 = μ ^ 2 * μ by ring]
      exact mul_le_mul hWidthBound hA (w.nonneg _) (by positivity)
    have baseWeight : w (3 * x * (y / x) * ((3 * x ^ 2 + a) / 2 / y)) ≤ μ ^ 4 := by
      rw [map_mul, map_mul, show μ ^ 4 = μ ^ 2 * μ * μ by ring]
      exact mul_le_mul (mul_le_mul hWidthBound hA (w.nonneg _) (by positivity)) hB (w.nonneg _) (by positivity)
    have hTripleXSq : w ((3 * x) ^ 2) ≤ μ ^ 4 := by
      rw [map_pow, show μ ^ 4 = (μ ^ 2) ^ 2 by ring]
      exact pow_le_pow_left₀ (w.nonneg _) hWidthBound 2
    have hTripleXCube : w ((3 * x) ^ 3) ≤ μ ^ 6 := by
      rw [map_pow, show μ ^ 6 = (μ ^ 2) ^ 3 by ring]
      exact pow_le_pow_left₀ (w.nonneg _) hWidthBound 3
    have hTripleYSq : w ((3 * y) ^ 2) ≤ μ ^ 6 := by
      rw [map_pow, show μ ^ 6 = (μ ^ 3) ^ 2 by ring]
      exact pow_le_pow_left₀ (w.nonneg _) copyTailWeight 2
    have hWeightTwo : w (2 : F) ≤ 2 := by
      have := w.add_le (1 : F) 1
      rw [one_add_one_eq_two, map_one] at this
      linarith
    have hWeightThree : w (3 : F) ≤ 3 := by
      have := w.add_le (2 : F) 1
      rw [show (2 : F) + 1 = 3 by norm_num, map_one] at this
      linarith
    have haMem2 : w (3 * a) ≤ 3 * μ ^ 4 := by
      rw [e3]
      refine (hSubLe5 _ _).trans ?_
      rw [map_mul]
      nlinarith [w.nonneg (2 : F), w.nonneg (3 * x * (y / x) * ((3 * x ^ 2 + a) / 2 / y))]
    have hMuPowNonneg : 0 ≤ μ ^ 4 := by positivity
    have hMuUpper : 0 ≤ μ ^ 2 := by positivity
    refine ⟨⟨by push_cast; linarith, fun _ => hWidthBound⟩, ⟨by push_cast; exact haMem2, fun hna => ?_⟩, ⟨?_, fun hna => ?_⟩⟩
    · have two_mul_dist_le_of_geodesics : w (2 : F) ≤ 1 := by
        exact_mod_cast hna.apply_natCast_le_one (by simp) (by simp) (n := 2)
      rw [e3, sub_eq_add_neg]
      refine (hna _ _).trans (max_le ?_ ?_)
      · rw [map_mul]
        nlinarith [w.nonneg (2 : F), w.nonneg (3 * x * (y / x) * ((3 * x ^ 2 + a) / 2 / y))]
      · rwa [map_neg_eq_map]
    · have hEstimate13 : w (3 * (3 * a) * (3 * x)) ≤ 3 * (3 * μ ^ 4) * μ ^ 2 := by
        rw [map_mul, map_mul]
        exact mul_le_mul (mul_le_mul hWeightThree haMem2 (w.nonneg _) (by norm_num)) hWidthBound (w.nonneg _) (by positivity)
      have t1 : w (3 * (3 * y) ^ 2) ≤ 3 * μ ^ 6 := by
        rw [map_mul]
        exact mul_le_mul hWeightThree hTripleYSq (w.nonneg _) (by norm_num)
      rw [hEstimate12]
      push_cast
      have s1 := hSubLe5 (3 * (3 * y) ^ 2 - (3 * x) ^ 3) (3 * (3 * a) * (3 * x))
      have s2 := hSubLe5 (3 * (3 * y) ^ 2) ((3 * x) ^ 3)
      linarith
    · have hMul7 : w (3 : F) ≤ 1 := by
        exact_mod_cast hna.apply_natCast_le_one (by simp) (by simp) (n := 3)
      have hTripleA : w (3 * a) ≤ μ ^ 4 := by
        rw [e3, sub_eq_add_neg]
        have two_mul_dist_le_of_geodesics : w (2 : F) ≤ 1 := by
          exact_mod_cast hna.apply_natCast_le_one (by simp) (by simp) (n := 2)
        refine (hna _ _).trans (max_le ?_ ?_)
        · rw [map_mul]
          nlinarith [w.nonneg (2 : F), w.nonneg (3 * x * (y / x) * ((3 * x ^ 2 + a) / 2 / y))]
        · rwa [map_neg_eq_map]
      have hneg : ∀ u v : F, w (u - v) ≤ max (w u) (w v) := fun u v => by
        rw [sub_eq_add_neg, ← map_neg_eq_map w v]
        exact hna _ _
      rw [hEstimate12]
      refine (hneg _ _).trans (max_le ((hneg _ _).trans (max_le ?_ hTripleXCube)) ?_)
      · rw [map_mul]
        nlinarith [w.nonneg (3 : F), w.nonneg ((3 * y) ^ 2)]
      · rw [map_mul, map_mul, show μ ^ 6 = μ ^ 4 * μ ^ 2 by ring]
        rw [mul_assoc]
        exact (mul_le_of_le_one_left (mul_nonneg (w.nonneg _) (w.nonneg _)) hMul7).trans
          (mul_le_mul hTripleA hWidthBound (w.nonneg _) (by positivity))
  · have hn : ∀ n : ℕ, w (n : F) ≤ 1 := fun n => hna.apply_natCast_le_one (by simp) (by simp)
    have hAdd2 : ∀ u v : F, w u ≤ 1 → w v ≤ 1 → w (u + v) ≤ 1 := fun u v hu hWitness =>
      (hna u v).trans (max_le hu hWitness)
    have hsub : ∀ u v : F, w u ≤ 1 → w v ≤ 1 → w (u - v) ≤ 1 := fun u v hu hWitness => by
      rw [sub_eq_add_neg]
      exact hAdd2 _ _ hu (by rwa [map_neg_eq_map])
    have hmul : ∀ u v : F, w u ≤ 1 → w v ≤ 1 → w (u * v) ≤ 1 := fun u v hu hWitness => by
      rw [map_mul]
      exact (mul_le_of_le_one_left (w.nonneg _) hu).trans hWitness
    have hPowBound8 : ∀ (u : F) (k : ℕ), w u ≤ 1 → w (u ^ k) ≤ 1 := fun u k hu => by
      rw [map_pow]
      exact pow_le_one₀ (w.nonneg _) hu
    have sampleDegrees : w (3 : F) ≤ 1 := by exact_mod_cast hn 3
    have hPeriod2 : w (4 : F) ≤ 1 := by exact_mod_cast hn 4
    have hMonoLeft : w (6 : F) ≤ 1 := by exact_mod_cast hn 6
    have hSmallVal : w (9 : F) ≤ 1 := by exact_mod_cast hn 9
    have hWeightEighteen : w (18 : F) ≤ 1 := by exact_mod_cast hn 18
    have hWeightTwentySeven : w (27 : F) ≤ 1 := by exact_mod_cast hn 27
    have two_mul_dist_le_of_geodesics : w (2 : F) = 1 := by
      have h2' : w (2 : F) ≤ 1 := by exact_mod_cast hn 2
      have h23 : w (2 : F) * w 3 = 1 := by
        rw [← map_mul, show (2 : F) * 3 = 6 by norm_num, h6]
      nlinarith [w.nonneg (2 : F), w.nonneg (3 : F)]
    have unit : ∀ u : F, w u < 1 → w (u + 1) = 1 := fun u hu => by
      have := IsNonarchimedean.add_eq_right_of_lt (f_neg := fun c => map_neg_eq_map w c)
        (h_lt := (show w u < w 1 by rwa [map_one])) (hna := hna)
      rwa [map_one] at this
    have hwy : w y ≤ 1 := by
      have h : w (y ^ 2) ≤ 1 := by
        rw [hE]
        exact hAdd2 _ _ (hAdd2 _ _ (hPowBound8 _ _ hx1) (hmul _ _ ha hx1)) hb
      rw [map_pow] at h
      nlinarith [w.nonneg y]
    have hwf : w (3 * x ^ 2 + a) ≤ 1 := hAdd2 _ _ (hmul _ _ sampleDegrees (hPowBound8 _ _ hx1)) ha
    by_cases hy1 : w y = 1
    · refine Or.inl ⟨hy1, ?_⟩
      rcases hx1.lt_or_eq with hlt | heq
      · exact Or.inr (unit x hlt)
      · exact Or.inl heq
    · have hylt : w y < 1 := lt_of_le_of_ne hwy hy1
      have hf : w (3 * x ^ 2 + a) = 1 := by
        by_contra hNonzero
        have hflt : w (3 * x ^ 2 + a) < 1 := lt_of_le_of_ne hwf hNonzero
        have auxiliaryBlockCompatibility : 4 * a ^ 3 + 27 * b ^ 2 =
            (4 * a ^ 2 + 6 * a * x ^ 2 - 9 * b * x) * (3 * x ^ 2 + a) - (18 * a * x - 27 * b) * y ^ 2 := by
          linear_combination (18 * a * x - 27 * b) * hE
        have wQ : w (4 * a ^ 2 + 6 * a * x ^ 2 - 9 * b * x) ≤ 1 :=
          hsub _ _ (hAdd2 _ _ (hmul _ _ hPeriod2 (hPowBound8 _ _ ha)) (hmul _ _ (hmul _ _ hMonoLeft ha) (hPowBound8 _ _ hx1)))
            (hmul _ _ (hmul _ _ hSmallVal hb) hx1)
        have wR : w (18 * a * x - 27 * b) ≤ 1 :=
          hsub _ _ (hmul _ _ (hmul _ _ hWeightEighteen ha) hx1) (hmul _ _ hWeightTwentySeven hb)
        have hy2 : w (y ^ 2) < 1 := by
          rw [map_pow]
          nlinarith [w.nonneg y]
        have hlt : w (4 * a ^ 3 + 27 * b ^ 2) < 1 := by
          rw [auxiliaryBlockCompatibility, sub_eq_add_neg]
          refine (hna _ _).trans_lt (max_lt ?_ ?_)
          · rw [map_mul]
            exact (mul_le_of_le_one_left (w.nonneg _) wQ).trans_lt hflt
          · rw [map_neg_eq_map, map_mul]
            exact (mul_le_of_le_one_left (w.nonneg _) wR).trans_lt hy2
        linarith
      refine Or.inr ⟨?_, unit y hylt⟩
      rw [map_div₀, hf, two_mul_dist_le_of_geodesics, div_one]

end ArithmeticResults.Integral
