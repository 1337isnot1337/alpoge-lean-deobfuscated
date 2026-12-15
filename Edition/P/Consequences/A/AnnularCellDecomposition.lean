/- Reading edition
Partitions nonzero complex numbers with bounded log modulus into logarithmic shells and
square grid cells, showing points sharing a cell are relatively close, which yields a
counting bound by cell multiplicity.
-/

module
public import P.Consequences.I.IntegralPointCountingInputs

public section

noncomputable section
namespace ArithmeticResults.IntegralPointCounting

private def shellIndex (R : ℝ) (z : ℂ) : ℕ := ⌊Real.log ‖z‖ + R⌋₊

private def cellWidth (R θ : ℝ) (z : ℂ) : ℝ := θ * Real.exp (shellIndex R z - R) / 2

private def cellIndex (R θ : ℝ) (z : ℂ) : ℕ × ℕ × ℕ :=
  (shellIndex R z, ⌊z.re / cellWidth R θ z + 6 / θ⌋₊, ⌊z.im / cellWidth R θ z + 6 / θ⌋₊)

private lemma shellIndex_bounds {R : ℝ} {z : ℂ} (hz : z ≠ 0) (hR : |Real.log ‖z‖| ≤ R) :
    Real.exp (shellIndex R z - R) ≤ ‖z‖ ∧ ‖z‖ < 3 * Real.exp (shellIndex R z - R) ∧
      shellIndex R z ≤ ⌊2 * R⌋₊ := by
  have hn : 0 < ‖z‖ := norm_pos_iff.mpr hz
  obtain ⟨h1, h2⟩ := abs_le.mp hR
  have h0 : 0 ≤ Real.log ‖z‖ + R := by linarith
  have hlo : (shellIndex R z : ℝ) ≤ Real.log ‖z‖ + R := Nat.floor_le h0
  have hhi : Real.log ‖z‖ + R < shellIndex R z + 1 := Nat.lt_floor_add_one _
  refine ⟨?_, ?_, Nat.floor_le_floor (by linarith)⟩
  · calc Real.exp (shellIndex R z - R) ≤ Real.exp (Real.log ‖z‖) := Real.exp_le_exp.mpr (by linarith)
      _ = ‖z‖ := Real.exp_log hn
  · calc ‖z‖ = Real.exp (Real.log ‖z‖) := (Real.exp_log hn).symm
      _ < Real.exp (shellIndex R z - R + 1) := Real.exp_lt_exp.mpr (by linarith)
      _ = Real.exp (shellIndex R z - R) * Real.exp 1 := Real.exp_add _ _
      _ ≤ Real.exp (shellIndex R z - R) * 3 := by
          gcongr; exact Real.exp_one_lt_d9.le.trans (by norm_num)
      _ = 3 * Real.exp (shellIndex R z - R) := mul_comm _ _

private lemma scaled_coord_bounds {θ E x : ℝ} (hθ : 0 < θ) (hE : 0 < E) (hx : |x| < 3 * E) :
    0 ≤ x / (θ * E / 2) + 6 / θ ∧ x / (θ * E / 2) + 6 / θ ≤ 12 / θ := by
  obtain ⟨h1, h2⟩ := abs_lt.mp hx
  have key : x / (θ * E / 2) + 6 / θ = (2 * x + 6 * E) / (θ * E) := by field_simp
  rw [key]
  refine ⟨div_nonneg (by linarith) (by positivity), ?_⟩
  rw [div_le_div_iff₀ (by positivity) hθ]
  nlinarith

private lemma abs_sub_lt_one_of_floor_eq {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (h : ⌊x⌋₊ = ⌊y⌋₊) :
    |x - y| < 1 := by
  have a1 : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le hx
  have a2 : x < ⌊x⌋₊ + 1 := Nat.lt_floor_add_one x
  have b1 : (⌊y⌋₊ : ℝ) ≤ y := Nat.floor_le hy
  have b2 : y < ⌊y⌋₊ + 1 := Nat.lt_floor_add_one y
  have e : (⌊x⌋₊ : ℝ) = ⌊y⌋₊ := by rw [h]
  rw [abs_lt]
  constructor <;> linarith

private lemma abs_sub_lt_of_floor_eq_scaled {s c x y : ℝ} (hs : 0 < s) (hx : 0 ≤ x / s + c) (hy : 0 ≤ y / s + c)
    (h : ⌊x / s + c⌋₊ = ⌊y / s + c⌋₊) : |x - y| < s := by
  have := abs_sub_lt_one_of_floor_eq hx hy h
  rw [show x / s + c - (y / s + c) = (x - y) / s by ring, abs_div, abs_of_pos hs, div_lt_one hs] at this
  exact this

private lemma cell_coords_bounds {R θ : ℝ} {z : ℂ} (hθ : 0 < θ) (hz : z ≠ 0) (hR : |Real.log ‖z‖| ≤ R) :
    (0 ≤ z.re / cellWidth R θ z + 6 / θ ∧ z.re / cellWidth R θ z + 6 / θ ≤ 12 / θ) ∧
      (0 ≤ z.im / cellWidth R θ z + 6 / θ ∧ z.im / cellWidth R θ z + 6 / θ ≤ 12 / θ) := by
  obtain ⟨-, h2, -⟩ := shellIndex_bounds hz hR
  have hE := Real.exp_pos (shellIndex R z - R)
  exact ⟨scaled_coord_bounds hθ hE ((Complex.abs_re_le_norm z).trans_lt h2),
    scaled_coord_bounds hθ hE ((Complex.abs_im_le_norm z).trans_lt h2)⟩

private lemma close_of_same_cell {R θ : ℝ} {z w : ℂ} (hθ : 0 < θ) (hz : z ≠ 0) (hzStep : |Real.log ‖z‖| ≤ R)
    (hw : w ≠ 0) (hW6 : |Real.log ‖w‖| ≤ R) (h : cellIndex R θ z = cellIndex R θ w) : ‖z - w‖ ≤ θ * ‖z‖ := by
  simp only [cellIndex, Prod.mk.injEq] at h
  obtain ⟨hj, hTailBound, hMapAux4⟩ := h
  have hValid2 : cellWidth R θ w = cellWidth R θ z := by simp only [cellWidth, hj]
  rw [hValid2] at hTailBound hMapAux4
  obtain ⟨⟨hLt, -⟩, hz2, -⟩ := cell_coords_bounds (R := R) hθ hz hzStep
  obtain ⟨⟨hw1, -⟩, hWeightAux4, -⟩ := cell_coords_bounds (R := R) hθ hw hW6
  rw [hValid2] at hw1 hWeightAux4
  have hE := Real.exp_pos (shellIndex R z - R)
  have hs : 0 < cellWidth R θ z := by unfold cellWidth; positivity
  have hasDerivAt_re_mul_complex_line := abs_sub_lt_of_floor_eq_scaled hs hLt hw1 hTailBound
  have dim := abs_sub_lt_of_floor_eq_scaled hs hz2 hWeightAux4 hMapAux4
  have hLow4 := (shellIndex_bounds hz hzStep).1
  calc ‖z - w‖ ≤ |(z - w).re| + |(z - w).im| := Complex.norm_le_abs_re_add_abs_im _
    _ ≤ 2 * cellWidth R θ z := by rw [Complex.sub_re, Complex.sub_im]; linarith
    _ = θ * Real.exp (shellIndex R z - R) := by unfold cellWidth; ring
    _ ≤ θ * ‖z‖ := by gcongr

theorem gradedFamily : CellDecomposition := by
  intro α T f R θ M hR hθ hThetaLe hT hM
  classical
  have hCompat : T.image (fun a => cellIndex R θ (f a)) ⊆
      Finset.range (⌊2 * R⌋₊ + 1) ×ˢ Finset.range (⌊12 / θ⌋₊ + 1) ×ˢ Finset.range (⌊12 / θ⌋₊ + 1) := by
    intro c hc
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hc
    obtain ⟨hNonzero, hlog⟩ := hT a ha
    obtain ⟨⟨-, h1⟩, -, h2⟩ := cell_coords_bounds (R := R) hθ hNonzero hlog
    simp only [cellIndex, Finset.mem_product, Finset.mem_range, Nat.lt_add_one_iff]
    exact ⟨(shellIndex_bounds hNonzero hlog).2.2, Nat.floor_le_floor h1, Nat.floor_le_floor h2⟩
  have hcard : T.card ≤ M * ((⌊2 * R⌋₊ + 1) * ((⌊12 / θ⌋₊ + 1) * (⌊12 / θ⌋₊ + 1))) := by
    calc T.card ≤ M * (T.image (fun a => cellIndex R θ (f a))).card := by
          refine Finset.card_le_mul_card_image T M fun c _ => hM _ (Finset.filter_subset _ _) ?_
          intro a ha b hb
          obtain ⟨haSpec, hac⟩ := Finset.mem_filter.mp ha
          obtain ⟨hBetaT2, hbc⟩ := Finset.mem_filter.mp hb
          exact close_of_same_cell hθ (hT a haSpec).1 (hT a haSpec).2 (hT b hBetaT2).1 (hT b hBetaT2).2 (hac.trans hbc.symm)
      _ ≤ _ := Nat.mul_le_mul_left _ ((Finset.card_le_card hCompat).trans (by simp [Finset.card_product]))
  have hA : ((⌊2 * R⌋₊ + 1 : ℕ) : ℝ) ≤ 3 * R := by
    push_cast
    linarith [Nat.floor_le (show (0 : ℝ) ≤ 2 * R by linarith)]
  have hB : ((⌊12 / θ⌋₊ + 1 : ℕ) : ℝ) ≤ 13 / θ := by
    have h1 : 1 ≤ 1 / θ := by rw [le_div_iff₀ hθ]; linarith
    push_cast
    have := Nat.floor_le (show (0 : ℝ) ≤ 12 / θ by positivity)
    have e : 13 / θ = 12 / θ + 1 / θ := by ring
    linarith
  have hB0 : (0 : ℝ) ≤ ((⌊12 / θ⌋₊ + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
  calc (T.card : ℝ) ≤ M * (((⌊2 * R⌋₊ + 1 : ℕ) : ℝ) * (((⌊12 / θ⌋₊ + 1 : ℕ) : ℝ) * ((⌊12 / θ⌋₊ + 1 : ℕ) : ℝ))) := by
        exact_mod_cast hcard
    _ ≤ M * (3 * R * (13 / θ * (13 / θ))) := by gcongr
    _ = 169 * 3 * R / θ ^ 2 * M := by ring
    _ ≤ 10 ^ 4 * R / θ ^ 2 * M := by gcongr; norm_num

end ArithmeticResults.IntegralPointCounting
