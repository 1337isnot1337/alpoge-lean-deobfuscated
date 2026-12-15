import RationalAbc.LiftScales

/-!
# Geometric depth and budgets for the size induction

Reading edition of Alpöge–Anonymous–Claude, project 11. Above 30Δ,
the new size z/2+Δ is below 3z/5. Thus one more step multiplies
the size range by 5/3. The second branch uses the previous order
and size z−log⌊exp(z/2)⌋, with at most one unit of rounding loss.
-/

noncomputable section
namespace RationalAbcReading.Preliminary.Levels

-- P.M34694:13–26, 116–118.
theorem grow_interval {P : ℕ → ℝ → ℝ → Prop} {Δ Z h : ℝ} {N : ℕ} (hΔ : 0 ≤ Δ) (hh : 0 ≤ h)
    (base : ∀ r z, 10 * Δ ≤ z → z ≤ 30 * Δ → P r 1 z)
    (step : ∀ r < N, ∀ α z, 30 * Δ ≤ z → z ≤ Z → 1 - r * h ≤ α → α ≤ 1 → P r α (z / 2 + Δ) → P (r + 1) (α - h) z) :
    ∀ r ≤ N, ∀ z, 10 * Δ ≤ z → z ≤ Z → z ≤ 30 * Δ * (5 / 3) ^ r → ∃ α, 1 - r * h ≤ α ∧ α ≤ 1 ∧ P r α z := by
  intro r
  induction r with
  | zero => exact fun _ z h₁ _ h₂ => ⟨1, by simp, le_rfl, base 0 z h₁ (by simpa using h₂)⟩
  | succ r ih =>
    intro hr z h₁ h₂ h₃
    rcases le_total z (30 * Δ) with hz | hz
    · exact ⟨1, sub_le_self _ (by positivity), le_rfl, base _ z h₁ hz⟩
    · rw [pow_succ] at h₃
      obtain ⟨α, a₁, a₂, hP⟩ := ih (by omega) (z / 2 + Δ) (by linarith) (by linarith) (by linarith)
      exact ⟨α - h, by push_cast; linarith, by linarith, step r hr α z hz h₂ a₁ a₂ hP⟩

theorem split_cost {j n z Δ q : ℝ} (hj₀ : 0 ≤ j) (hj : j + 1 ≤ n) (hΔ : 0 ≤ Δ) (h₁ : z / 2 - 1 ≤ q) (h₂ : q ≤ z / 2) :
    (j + 1) * (z / 2 + Δ) + j * (z - q) + q ≤ (j + 1) * z + n * (Δ + 1) := by
  nlinarith [mul_le_mul_of_nonneg_left h₁ hj₀, mul_le_mul_of_nonneg_right hj hΔ]

-- P.M84161:228 and P.M72616:21–29.
def splitPoint (z : ℝ) : ℕ := ⌊Real.exp (z / 2)⌋₊
theorem splitPoint_bounds {z : ℝ} (hz : 0 ≤ z) :
    1 ≤ splitPoint z ∧ z / 2 - 1 ≤ Real.log (splitPoint z) ∧ Real.log (splitPoint z) ≤ z / 2 := by
  have h₁ : 1 ≤ Real.exp (z / 2) := Real.one_le_exp (by linarith)
  have hQ : 1 ≤ splitPoint z := Nat.le_floor (by exact_mod_cast h₁)
  have hQ' : (1 : ℝ) ≤ splitPoint z := by exact_mod_cast hQ
  refine ⟨hQ, ?_, (Real.log_le_iff_le_exp (by linarith)).2 (Nat.floor_le (by linarith))⟩
  rw [Real.le_log_iff_exp_le (by linarith), Real.exp_sub, div_le_iff₀ (Real.exp_pos 1)]
  have h₂ : Real.exp (z / 2) < splitPoint z + 1 := Nat.lt_floor_add_one _
  nlinarith [Real.add_one_le_exp 1]

-- P.M92557:9–35.
theorem error_step {R x u e r : ℝ} (hx : 1 ≤ x) (hu : 0 ≤ u) (he : e ≤ u) (hr : r ≤ R - 1) : e + r * ((5 * x - 4) * u + 4 * u) ≤ (5 * (R * x) - 4) * u := by
  have h₁ : r * (5 * x * u) ≤ (R - 1) * (5 * x * u) :=
    mul_le_mul_of_nonneg_right hr (mul_nonneg (by linarith) hu)
  nlinarith [mul_nonneg (sub_nonneg.2 hx) hu]

theorem degree_step {R x L r : ℝ} (hx : 1 ≤ x) (hL : 0 ≤ L) (hr : r ≤ R - 1) :
    L + r * ((2 * x - 1) * L + L) ≤ (2 * (R * x) - 1) * L := by
  have h₁ : r * (2 * x * L) ≤ (R - 1) * (2 * x * L) :=
    mul_le_mul_of_nonneg_right hr (mul_nonneg (by linarith) hL)
  nlinarith [mul_nonneg (sub_nonneg.2 hx) hL]

theorem depth_covers {J Δ : ℝ} (hJ : 1 ≤ J) (hΔ : 1 ≤ 30 * Δ) :
    2 * J ≤ 30 * Δ * (5 / 3) ^ ⌊2 * Real.log J + 3⌋₊ := by
  have log_nonneg : 0 ≤ Real.log J := Real.log_nonneg hJ
  have hN : 2 * Real.log J + 2 ≤ ⌊2 * Real.log J + 3⌋₊ := by
    linarith [Nat.lt_floor_add_one (2 * Real.log J + 3)]
  have exp_upper : Real.exp (1 / 2) ≤ 5 / 3 := by
    refine (sq_le_sq₀ (Real.exp_pos _).le (by norm_num)).1 ?_
    rw [← Real.exp_nat_mul]
    norm_num
    linarith [Real.exp_one_lt_d9]
  have one_le : (1 : ℝ) ≤ (5 / 3) ^ ⌊2 * Real.log J + 3⌋₊ := one_le_pow₀ (by norm_num)
  calc 2 * J ≤ Real.exp 1 * J := by gcongr; linarith [Real.exp_one_gt_d9]
    _ = Real.exp (Real.log J + 1) := by rw [Real.exp_add, Real.exp_log (by linarith)]; ring
    _ ≤ Real.exp (⌊2 * Real.log J + 3⌋₊ * (1 / 2)) := by gcongr; linarith
    _ ≤ (5 / 3) ^ ⌊2 * Real.log J + 3⌋₊ := by rw [Real.exp_nat_mul]; gcongr
    _ ≤ 30 * Δ * (5 / 3) ^ ⌊2 * Real.log J + 3⌋₊ := le_mul_of_one_le_left (by positivity) hΔ

-- P.M92557:66–88. Each input to the splitting law must fit under J²/2.
theorem degree_cap {J lam σ n i w h : ℝ} (hl : 2 ≤ lam) (hJ : lam ^ 530 ≤ J)
    (hσ : σ ≤ lam) (hn : n ≤ lam) (hi₀ : 0 ≤ i) (hi : i ≤ n) (hw₀ : 0 ≤ w) (hw : w ≤ 2 * J)
    (hh : h ≤ lam ^ 257) : σ * i * w + h ≤ J ^ 2 / 2 := by
  have hpow : 4 * lam ^ 258 ≤ J := by
    calc 4 * lam ^ 258 ≤ lam ^ 272 * lam ^ 258 := by
          gcongr
          calc (4 : ℝ) = 2 ^ 2 := by norm_num
            _ ≤ lam ^ 2 := by gcongr
            _ ≤ lam ^ 272 := pow_le_pow_right₀ (by linarith) (by norm_num)
      _ = lam ^ 530 := by ring
      _ ≤ J := hJ
  have h₁ : σ * i * w ≤ lam * lam * (2 * J) := by
    gcongr
    linarith
  have h₂ : 2 * lam ^ 2 ≤ lam ^ 258 := by
    calc 2 * lam ^ 2 ≤ lam ^ 256 * lam ^ 2 := by
          gcongr
          exact (show (2 : ℝ) ≤ lam ^ 1 by simpa using hl).trans (pow_le_pow_right₀ (by linarith) (by norm_num))
      _ = lam ^ 258 := by ring
  have h₃ : lam ^ 257 ≤ lam ^ 258 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have h₄ : 0 ≤ lam ^ 258 := by positivity
  have hJ1 : 1 ≤ J := le_trans (by nlinarith) hpow
  nlinarith [mul_le_mul_of_nonneg_left hpow (show 0 ≤ J by linarith)]

-- P.M74777:23–35. The logarithmic width is at most one quarter.
theorem slope_bounds {t l : ℝ} (ht : 3 ≤ t) (hl : 0 ≤ l) : 0 ≤ slope t l ∧ slope t l ≤ l := by
  obtain ⟨hη, small⟩ := mesh_bounds ht
  have hs := levelRatio_bounds hη small
  have lo : 0 ≤ levelLo (mesh t) l := mul_nonneg hl (by linarith : 0 ≤ 1 - mesh t / 4)
  have hi : levelLo (mesh t) l ≤ l := mul_le_of_le_one_right hl (by linarith : 1 - mesh t / 4 ≤ 1)
  have log₀ : 0 ≤ logRatio (mesh t) := by linarith [hs.2.2]
  have log₁ : logRatio (mesh t) ≤ 1 / 4 := by
    have bound := Real.log_le_sub_one_of_pos (show 0 < levelRatio (mesh t) by linarith [hs.1])
    change Real.log (levelRatio (mesh t)) ≤ _
    linarith [hs.2.1]
  have factor : 3 / √t ≤ 3 := div_le_self (by norm_num) (Real.one_le_sqrt.2 (by linarith))
  unfold slope
  refine ⟨by positivity, ?_⟩
  calc (1 + 3 / √t) * levelLo (mesh t) l * logRatio (mesh t) ≤ (1 + 3) * l * (1 / 4) := by gcongr
    _ = l := by ring

-- P.M92557:37–64, for the admissible points from P.M28597.
theorem Admissible.iteration_bounds {n : ℕ} {J t l : ℝ} (adm : Admissible n J t l) :
    16 ≤ t ∧ t ≤ l ∧ 20 ≤ threshold n J ∧ 0 ≤ slope t l ∧ slope t l ≤ l ∧
    l ^ 219 + slope t l * (n * (threshold n J + 1)) ≤ l ^ 256 ∧
    (n : ℝ) ≤ l ∧ l ^ 530 ≤ J := by
  obtain ⟨ht, ht4, htl, _, _⟩ := adm.basic
  obtain ⟨hΔ, upper, _⟩ := adm.threshold_bounds
  have hn : (0 : ℝ) ≤ n := n.cast_nonneg
  have hl : 2 ≤ l := by linarith
  obtain ⟨s₀, s₁⟩ := slope_bounds (by linarith : 3 ≤ t) (by linarith : 0 ≤ l)
  have budget : (n : ℝ) * (threshold n J + 1) ≤ l := by
    have h : threshold n J + 1 ≤ t ^ 2 := by
      have aux := mul_le_mul_of_nonneg_right (show ((n : ℝ) + 4) * 10 + 21 ≤ t - 1 by linarith)
        (show 0 ≤ t by linarith)
      linarith
    calc (n : ℝ) * (threshold n J + 1) ≤ t * t ^ 2 :=
          mul_le_mul (by linarith) h (by linarith) (by linarith)
      _ = t ^ 3 := by ring
      _ ≤ t ^ 4 := pow_le_pow_right₀ (by linarith) (by norm_num)
      _ ≤ l := ht4
  have h₂ : l ^ 2 ≤ l ^ 219 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have h₃ : 2 * l ^ 219 ≤ l ^ 256 := by
    calc 2 * l ^ 219 ≤ l * l ^ 219 := by gcongr
      _ = l ^ 220 := by ring
      _ ≤ l ^ 256 := pow_le_pow_right₀ (by linarith) (by norm_num)
  refine ⟨by linarith, htl, hΔ, s₀, s₁, ?_, by linarith, adm.upper⟩
  have := mul_le_mul s₁ budget (by positivity) (by linarith)
  nlinarith [sq l]

end RationalAbcReading.Preliminary.Levels
