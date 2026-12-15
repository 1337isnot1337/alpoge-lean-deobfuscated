import RationalAbc.Lifts.MetricCone
import RationalAbc.Lifts.ConeAlgebra
import RationalAbc.Lifts.SumDefect
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Basic.NNReal.Basic
import Mathlib.Data.Rat.Floor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-!
# Normalized average distance

Reading edition of Alpöge–Anonymous–Claude, MIT Project 11.

This file translates `P.M32704`, lines 14–285, and the corresponding
average-distance claims of `P.M54950`, lines 21–81 and 152.

The shared definitions `sampleCount`, `slotWeight`, `totalSlotWeight`,
and `stepDecay` come from `RationalAbc.Lifts.SumDefect`.

The arithmetic scale estimates, the test-family construction, the
two-slot estimate, and the line identities enter as explicit hypotheses.
The geometric and real-variable reductions retain the source constants.

The final bound is `3 * lower * (t⁻¹ ^ 5 / √t + t⁻¹ ^ 8)`.
-/

open scoped NNReal BigOperators

noncomputable section

namespace RationalAbcReading.Lifts

open MetricCone
open HadamardSpace

namespace NormalizedAverageDistance

/-! ## Metric-cone estimates -/

section Cone

variable {X : Type*} [MetricSpace X] [MetricCone X]

-- Project 11 · P.M32704 · lines 14–16
/-- The radial norm satisfies the triangle inequality with a base point. -/
theorem coneNorm_le_add_dist (x y : X) :
    coneNorm x ≤ coneNorm y + dist x y := by
  unfold coneNorm
  linarith [dist_triangle x y 0]

private theorem radial_nonneg (x : X) : 0 ≤ coneNorm x := by
  unfold coneNorm
  exact dist_nonneg

private theorem polar_comm (x y : X) :
    coneInner x y = coneInner y x := by
  unfold coneInner
  rw [dist_comm x y]
  ring

private theorem polar_self (x : X) :
    coneInner x x = coneNorm x ^ 2 := by
  unfold coneInner
  rw [dist_self]
  ring

/-- The reverse triangle inequality gives the upper polar bound. -/
theorem coneInner_le_norm_mul_norm (x y : X) :
    coneInner x y ≤ coneNorm x * coneNorm y := by
  have hxy := coneNorm_le_add_dist x y
  have hyx := coneNorm_le_add_dist y x
  rw [dist_comm y x] at hyx
  have hs : (coneNorm x - coneNorm y) ^ 2 ≤ dist x y ^ 2 := by
    nlinarith [mul_nonneg
      (show 0 ≤ dist x y - (coneNorm x - coneNorm y) by linarith)
      (show 0 ≤ dist x y + (coneNorm x - coneNorm y) by linarith)]
  unfold coneInner
  linarith

/-- The triangle inequality gives the lower polar bound. -/
theorem neg_norm_mul_norm_le_coneInner (x y : X) :
    -(coneNorm x * coneNorm y) ≤ coneInner x y := by
  have hd : dist x y ≤ coneNorm x + coneNorm y := by
    unfold coneNorm
    have h := dist_triangle x 0 y
    rw [dist_comm 0 y] at h
    exact h
  have hs := pow_le_pow_left₀ dist_nonneg hd 2
  unfold coneInner
  linarith

/-- Cauchy–Schwarz for the polar pairing of a metric cone. -/
theorem abs_coneInner_le_norm_mul_norm (x y : X) :
    |coneInner x y| ≤ coneNorm x * coneNorm y := by
  exact abs_le.mpr
    ⟨neg_norm_mul_norm_le_coneInner x y,
      coneInner_le_norm_mul_norm x y⟩

variable [HadamardSpace X]

private theorem polar_smul_right (x y : X) (a : ℝ≥0) :
    coneInner x (a • y) = (a : ℝ) * coneInner x y := by
  rw [polar_comm x (a • y), coneInner_smul_left, polar_comm y x]

private theorem radial_smul (a : ℝ≥0) (x : X) :
    coneNorm (a • x) = (a : ℝ) * coneNorm x := by
  have hs :
      coneNorm (a • x) ^ 2 = ((a : ℝ) * coneNorm x) ^ 2 := by
    rw [← polar_self, coneInner_smul_left, polar_smul_right,
      polar_self]
    ring
  have ha : 0 ≤ (a : ℝ) * coneNorm x :=
    mul_nonneg a.property (radial_nonneg x)
  calc
    coneNorm (a • x) = √(coneNorm (a • x) ^ 2) :=
      (Real.sqrt_sq (radial_nonneg _)).symm
    _ = √(((a : ℝ) * coneNorm x) ^ 2) := by rw [hs]
    _ = (a : ℝ) * coneNorm x := Real.sqrt_sq ha

private theorem radial_dist (a : ℝ≥0) (x y : X) :
    dist (a • x) (a • y) = (a : ℝ) * dist x y := by
  have hs :
      dist (a • x) (a • y) ^ 2 = ((a : ℝ) * dist x y) ^ 2 := by
    rw [dist_sq_eq (a • x) (a • y), radial_smul a x,
      radial_smul a y, coneInner_smul_left, polar_smul_right,
      mul_pow (a : ℝ) (dist x y) 2, dist_sq_eq x y]
    ring
  calc
    dist (a • x) (a • y) = √(dist (a • x) (a • y) ^ 2) :=
      (Real.sqrt_sq dist_nonneg).symm
    _ = √(((a : ℝ) * dist x y) ^ 2) := by rw [hs]
    _ = (a : ℝ) * dist x y := Real.sqrt_sq (by positivity)

/-- The polar pairing is superadditive in its second argument. -/
private theorem polar_box_lower (z x y : X) :
    coneInner z x + coneInner z y ≤ coneInner z (x ⊞₂ y) := by
  have ht : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by
    constructor <;> norm_num
  have hc := coneInner_concave z x y (1 / 2) ht
  have hb :
      x ⊞₂ y = (2 : ℝ≥0) • geodesic x y (1 / 2) := by
    unfold box
    first
    | rfl
    | simp [one_div, dite_eq_left, ite_eq_left]
  rw [hb, polar_smul_right]
  norm_num
  linarith

/-- The doubled midpoint has the exact quadratic norm expansion. -/
private theorem radial_box_sq (x y : X) :
    coneNorm (x ⊞₂ y) ^ 2 =
      coneNorm x ^ 2 + coneNorm y ^ 2 + 2 * coneInner x y := by
  have ht : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by
    constructor <;> norm_num
  have hb :
      x ⊞₂ y = (2 : ℝ≥0) • geodesic x y (1 / 2) := by
    unfold box
    first
    | rfl
    | simp [one_div, dite_eq_left, ite_eq_left]
  rw [hb, radial_smul, mul_pow, coneNorm_geodesic_sq x y ht]
  norm_num; ring

-- Project 11 · P.M32704 · lines 20–27
/-- Expand the squared distance after adding a scaled point by `box`. -/
theorem dist_box_shift_sq_le (h q V : X) (W : ℝ≥0) :
    dist h (W • q ⊞₂ V) ^ 2 ≤
      dist h V ^ 2 - 2 * (W : ℝ) * coneInner h q +
        (W : ℝ) ^ 2 * coneNorm q ^ 2 +
        2 * (W : ℝ) * coneInner q V := by
  have h₁ := polar_box_lower h (W • q) V
  rw [polar_smul_right] at h₁
  have h₂ := radial_box_sq (W • q) V
  rw [radial_smul, coneInner_smul_left, mul_pow] at h₂
  rw [dist_sq_eq h (W • q ⊞₂ V), dist_sq_eq h V, h₂]
  linarith

-- Project 11 · P.M32704 · lines 29–33
/-- Two points of radial norm `ν` have box norm at most `2 * ν`. -/
theorem coneNorm_box_le_two_mul (x y : X) {ν : ℝ}
    (hν : 0 ≤ ν) (hx : coneNorm x = ν) (hy : coneNorm y = ν) :
    coneNorm (x ⊞₂ y) ≤ 2 * ν := by
  have h₁ := radial_box_sq x y
  have h₂ := (le_abs_self _).trans
    (abs_coneInner_le_norm_mul_norm x y)
  rw [hx, hy] at h₁ h₂
  nlinarith [radial_nonneg (x ⊞₂ y)]

/-- A common box summand does not increase distance. -/
private theorem dist_box_common_le (x y z : X) :
    dist (x ⊞₂ y) (x ⊞₂ z) ≤ dist y z := by
  have h₁ := polar_box_lower (x ⊞₂ y) x z
  have h₂ := polar_box_lower x x y
  have h₃ := polar_box_lower z x y
  rw [polar_comm (x ⊞₂ y) x, polar_comm (x ⊞₂ y) z] at h₁
  rw [polar_self] at h₂
  rw [polar_comm z x, polar_comm z y] at h₃
  have hs : dist (x ⊞₂ y) (x ⊞₂ z) ^ 2 ≤ dist y z ^ 2 := by
    rw [dist_sq_eq (x ⊞₂ y) (x ⊞₂ z), radial_box_sq,
      radial_box_sq, dist_sq_eq y z]
    linarith
  nlinarith [dist_nonneg (x := x ⊞₂ y) (y := x ⊞₂ z),
    dist_nonneg (x := y) (y := z)]

/-- The box operation agrees with scalar addition on one ray. -/
private theorem box_same_ray (a b : ℝ≥0) (x : X) :
    a • x ⊞₂ b • x = (a + b) • x := by
  have hp := polar_box_lower ((a + b) • x) (a • x) (b • x)
  rw [polar_smul_right, polar_smul_right, coneInner_smul_left,
    polar_self, NNReal.coe_add] at hp
  have hs :
      dist ((a + b) • x) (a • x ⊞₂ b • x) ^ 2 ≤ 0 := by
    rw [dist_sq_eq, radial_box_sq, radial_smul, radial_smul,
      radial_smul, coneInner_smul_left, polar_smul_right,
      polar_self, NNReal.coe_add]
    linarith
  have hd : dist ((a + b) • x) (a • x ⊞₂ b • x) = 0 := by
    nlinarith [dist_nonneg (x := (a + b) • x)
      (y := a • x ⊞₂ b • x)]
  exact (dist_eq_zero.mp hd).symm

/-- A common upper bound for all scaled multiples forces nonpositivity. -/
private theorem nonpos_of_scaled_upper_bound {d C : ℝ}
    (h : ∀ a : ℝ≥0, (a : ℝ) * d ≤ C) : d ≤ 0 := by
  by_contra hd
  have hdpos : 0 < d := not_le.mp hd
  have hC : 0 ≤ C := by simpa using h 0
  have h₁ : (C + 1) / d * d ≤ C :=
    h ⟨(C + 1) / d, div_nonneg (by linarith) hdpos.le⟩
  rw [div_mul_cancel₀ _ hdpos.ne'] at h₁
  linarith

-- Project 11 · P.M32704 · lines 251–252
/-- The polar pairing is Lipschitz in its second variable.

Apply the triangle inequality at every radial scale. The quadratic
terms cancel. The bounded remainder disappears under scaling. -/
theorem coneInner_sub_le_norm_mul_dist (h x y : X) :
    coneInner h x - coneInner h y ≤ coneNorm h * dist x y := by
  refine sub_nonpos.mp
    (nonpos_of_scaled_upper_bound
      (C := (coneNorm x ^ 2 - coneNorm y ^ 2 +
        2 * coneNorm x * dist x y + dist x y ^ 2) / 2) ?_)
  intro a
  have htri := dist_triangle (a • h) x y
  have hnorm : dist (a • h) x ≤ (a : ℝ) * coneNorm h + coneNorm x := by
    have ht := dist_triangle (a • h) 0 x
    rw [dist_comm 0 x] at ht
    change dist (a • h) x ≤ coneNorm (a • h) + coneNorm x at ht
    rwa [radial_smul] at ht
  have hs := pow_le_pow_left₀ dist_nonneg htri 2
  have hm := mul_le_mul_of_nonneg_right hnorm
    (show 0 ≤ dist x y from dist_nonneg)
  have hx := dist_sq_eq (a • h) x
  have hy := dist_sq_eq (a • h) y
  rw [coneInner_smul_left] at hx hy
  linarith

end Cone

/-! ## Real-variable estimates -/

-- Project 11 · P.M32704 · lines 37–38
/-- Remove a square when the right side is nonnegative. -/
theorem le_of_sq_le_sq_right {x y : ℝ}
    (hy : 0 ≤ y) (h : x ^ 2 ≤ y ^ 2) : x ≤ y := by
  nlinarith

-- Project 11 · P.M32704 · lines 40–58
/-- Quantitative consequences of the seventh-power ceiling and the
twentieth-power lower scale. -/
theorem scale_ceiling_ratios {t u L K : ℝ}
    (ht : 10 ^ 6 ≤ t) (htu : t * u = 1)
    (hK : t ^ 7 ≤ K) (hK' : K ≤ t ^ 7 + 1)
    (hL : t ^ 20 / 2 ≤ L) :
    0 < u ∧ u ≤ 1 ∧ 1 ≤ K * u ^ 7 ∧ 10 ^ 6 ≤ K ∧
      44 * K ≤ L * u ^ 3 ∧ 44 * K ≤ L * u := by
  have ht1 : (1 : ℝ) ≤ t := by linarith
  have hu0 : 0 < u := by nlinarith
  have hu1 : u ≤ 1 := by nlinarith
  have ht7 : t ≤ t ^ 7 := by
    simpa using pow_le_pow_right₀ ht1 (show 1 ≤ 7 by norm_num)
  have ht10 : t ≤ t ^ 10 := by
    simpa using pow_le_pow_right₀ ht1 (show 1 ≤ 10 by norm_num)
  have hKu : 1 ≤ K * u ^ 7 := by
    have h := mul_le_mul_of_nonneg_right hK (pow_nonneg hu0.le 7)
    rwa [← mul_pow, htu, one_pow] at h
  have hM3 : 44 * K ≤ L * u ^ 3 := by
    have he : t ^ 20 * u ^ 3 = t ^ 7 * t ^ 10 := by
      rw [show t ^ 20 = t ^ 7 * t ^ 10 * t ^ 3 by ring,
        mul_assoc, ← mul_pow, htu, one_pow, mul_one]
    have hscaled := mul_le_mul_of_nonneg_right hL (pow_nonneg hu0.le 3)
    have hlarge : 88 * t ^ 7 ≤ t ^ 7 * t ^ 10 / 2 := by
      nlinarith
    nlinarith
  have hu3 : u ^ 3 ≤ u := by
    nlinarith [pow_pos hu0 2]
  have hL0 : 0 ≤ L := by
    nlinarith [pow_pos hu0 3]
  exact ⟨hu0, hu1, hKu, by linarith, hM3,
    hM3.trans (mul_le_mul_of_nonneg_left hu3 hL0)⟩

-- Project 11 · P.M32704 · lines 60–97
/-- Convert the test-family pairing estimate into the lower pairing
bound for the original sample.

The term `D / (ν - 1)` gives the exact identity
`ν * δ = D + δ`. The remaining losses fit in `L ^ 2 * u ^ 4`. -/
theorem pairing_lower_bound
    {u L K ν D μ S testPairing samplePairing radialNorm : ℝ}
    (hu0 : 0 < u) (hu1 : u ≤ 1) (hK : 10 ^ 6 ≤ K)
    (hM3 : 44 * K ≤ L * u ^ 3)
    (hM : 44 * K ≤ L * u)
    (hνLower : L * u / 2 ≤ ν)
    (hνUpper : ν ≤ L)
    (hD0 : 0 ≤ D)
    (hD : D ≤ 2 * (L * u) ^ 2)
    (hμ : ν - 3 * u ≤ μ)
    (hS : (2 + K / 2) * ν - (K + 2) * (6 * u) ≤ S)
    (hγ : μ * (S - D / (ν - 1)) ≤ testPairing)
    (hq : testPairing - samplePairing ≤ radialNorm * (3 * u))
    (hnorm : radialNorm ≤ (2 + K / 2) * ν) :
    (2 + K / 2) * ν ^ 2 - D - L ^ 2 * u ^ 4 ≤ samplePairing := by
  set M := L * u with hMdef
  set δ := D / (ν - 1) with hδ
  have hν : 2 ≤ ν := by nlinarith
  have hδeq : ν * δ = D + δ := by
    have hden : ν - 1 ≠ 0 := by linarith
    have heq : δ * (ν - 1) = D :=
      (div_eq_iff hden).mp hδ.symm |>.symm
    linarith
  have hδ0 : 0 ≤ δ := div_nonneg hD0 (by linarith)
  have hδUpper : δ ≤ 8 * M := by
    rw [hδ, div_le_iff₀ (by linarith)]
    nlinarith
  set k := 2 + K / 2 with hk
  set B := k * ν - (K + 2) * (6 * u) - δ with hB
  have hB0 : 0 ≤ B := by
    have h₁ : K * M / 4 ≤ k * ν := by nlinarith
    have h₂ : (K + 2) * (6 * u) ≤ 18 * K := by nlinarith
    nlinarith
  have hBUpper : B ≤ k * ν := by nlinarith
  have hμ0 : 0 ≤ μ := by nlinarith
  have htest : μ * B ≤ testPairing :=
    le_trans (mul_le_mul_of_nonneg_left (by linarith) hμ0) hγ
  have hsample : (ν - 3 * u) * B ≤ μ * B :=
    mul_le_mul_of_nonneg_right hμ hB0
  have hBError : 3 * u * B ≤ 3 * u * (k * ν) :=
    mul_le_mul_of_nonneg_left hBUpper (by linarith)
  have hnormError : radialNorm * (3 * u) ≤ k * ν * (3 * u) :=
    mul_le_mul_of_nonneg_right hnorm (by linarith)
  have hK0 : 0 ≤ K := by linarith
  have hk0 : 0 ≤ k := by linarith
  have hslotError :
      (K + 2) * (6 * u) * ν ≤ (K + 2) * (6 * u) * L :=
    mul_le_mul_of_nonneg_left hνUpper (by positivity)
  have hpairError : 6 * u * k * ν ≤ 6 * u * k * L :=
    mul_le_mul_of_nonneg_left hνUpper (by positivity)
  have hscale : 44 * K * M ≤ L * u ^ 3 * M :=
    mul_le_mul_of_nonneg_right hM3 (by linarith)
  have hscaleEq : L * u ^ 3 * M = L ^ 2 * u ^ 4 := by
    rw [hMdef]
    ring
  have htotal :
      (K + 2) * (6 * u) * L + 8 * M + 6 * u * k * L ≤
        44 * K * M := by
    rw [hk, hMdef]
    nlinarith [mul_pos hu0 (show 0 < L by nlinarith)]
  have hexpand :
      (ν - 3 * u) * B =
        k * ν ^ 2 - (K + 2) * (6 * u) * ν -
          (D + δ) - 3 * u * B := by
    rw [← hδeq, hB]
    ring
  change k * ν ^ 2 - D - L ^ 2 * u ^ 4 ≤ samplePairing
  linarith

-- Project 11 · P.M32704 · lines 99–128
/-- Reduce the two quadratic distance estimates to the normalized
average bound. The first distance contributes `u ^ 5 / √t`.
The second distance contributes `u ^ 8`. -/
theorem normalized_quadratic_distance_le {t u L K A B : ℝ}
    (ht : 0 < t) (hu : u = t⁻¹)
    (hKu : 1 ≤ K * u ^ 7) (hK : 0 ≤ K) (hL : 0 ≤ L)
    (hA : A ^ 2 ≤ 2 * (K / 2) * (2 * L ^ 2 * u ^ 4))
    (hB : B ^ 2 ≤ 2 * L ^ 2 * u ^ 2) :
    (2 + K / 2)⁻¹ * (A + B) ≤
      3 * L * (u ^ 5 / √t + u ^ 8) := by
  have hu0 : 0 < u := by
    rw [hu]
    exact inv_pos.mpr ht
  have hs : (u ^ 5 / √t) ^ 2 = u ^ 11 := by
    rw [div_pow, Real.sq_sqrt ht.le, div_eq_mul_inv, ← hu]
    ring
  have hs0 : 0 ≤ u ^ 5 / √t := by positivity
  set W := K / 2 with hW
  have hWu : 1 / 2 ≤ W * u ^ 7 := by
    rw [hW]
    linarith
  have hW0 : 0 ≤ W := by positivity
  have hA' : A ≤ (2 + W) * (3 * L * (u ^ 5 / √t)) := by
    refine le_of_sq_le_sq_right (by positivity) (hA.trans ?_)
    rw [mul_pow (2 + W) (3 * L * (u ^ 5 / √t)) 2,
      mul_pow (3 * L) (u ^ 5 / √t) 2, hs]
    have h₁ : W ^ 2 ≤ (2 + W) ^ 2 := by nlinarith
    have h₂ :
        2 * W * (2 * L ^ 2 * u ^ 4) ≤
          9 * L ^ 2 * u ^ 4 * (W * (W * u ^ 7)) := by
      have hm := mul_le_mul_of_nonneg_left hWu
        (show 0 ≤ 9 * L ^ 2 * u ^ 4 * W by positivity)
      have hp : 0 ≤ L ^ 2 * u ^ 4 * W := by positivity
      nlinarith
    have h₃ :
        9 * L ^ 2 * u ^ 4 * (W * (W * u ^ 7)) =
          W ^ 2 * (3 * L) ^ 2 * u ^ 11 := by ring
    have h₄ := mul_le_mul_of_nonneg_right h₁
      (show 0 ≤ (3 * L) ^ 2 * u ^ 11 by positivity)
    change 2 * W * (2 * L ^ 2 * u ^ 4) ≤
      (2 + W) ^ 2 * ((3 * L) ^ 2 * u ^ 11)
    linarith
  have hB' : B ≤ (2 + W) * (3 * L * u ^ 8) := by
    refine le_of_sq_le_sq_right (by positivity) (hB.trans ?_)
    have h₁ : 1 / 4 ≤ (W * u ^ 7) ^ 2 := by nlinarith
    have h₂ : W ^ 2 ≤ (2 + W) ^ 2 := by nlinarith
    have h₃ := mul_le_mul_of_nonneg_right h₁
      (show 0 ≤ 9 * L ^ 2 * u ^ 2 by positivity)
    have h₄ := mul_le_mul_of_nonneg_right h₂
      (show 0 ≤ 9 * L ^ 2 * u ^ 16 by positivity)
    have hp : 0 ≤ L ^ 2 * u ^ 2 := by positivity
    linarith
  rw [inv_mul_le_iff₀ (by positivity)]
  linarith

/-! ## Arithmetic scale parameters -/

-- Project 11 · P.M54950 · line 24
/-- The loss associated with the two arithmetic scale endpoints. -/
def scalePenalty (lower upper : ℝ) : ℝ :=
  lower * (upper - lower)

-- Project 11 · P.M54950 · line 25
/-- The radial norm at level `j`. -/
def levelRadius (lower gap : ℝ) (j : ℕ) : ℝ :=
  lower * √((2 * (j : ℝ) + 1) * gap)

-- Project 11 · P.M54950 · lines 29–34
/-- Arithmetic witnesses used by the average-distance argument.

The last five fields give the endpoint and width estimates supplied
by the external arithmetic construction. -/
structure ScaleParameters (p n : ℕ)
    (t η l lower upper gap : ℝ) : Prop where
  width : η = t⁻¹ ^ 2
  large : 10 ^ 6 ≤ t
  order : (n : ℝ) ≤ t
  power : t ^ 20 ≤ l
  primeLower : l ≤ (p : ℝ)
  lowerScale : l / 2 ≤ lower
  gapLower : η / 2 ≤ gap
  gapUpper : gap ≤ η
  endpoints : lower ≤ upper
  length : upper - lower ≤ lower * gap + lower * (η * gap)

-- Project 11 · P.M32704 · lines 130–188
/-- Collect the scale, radius, penalty, and sample-count estimates
needed by the geometric reduction. -/
theorem average_scale_bounds {p n j : ℕ}
    {t η l lower upper gap : ℝ}
    (hR : ScaleParameters p n t η l lower upper gap)
    (hj : j < n) :
    0 < t⁻¹ ∧
    t⁻¹ ≤ 1 / 2 ∧
    1 ≤ (sampleCount t : ℝ) * t⁻¹ ^ 7 ∧
    10 ^ 6 ≤ (sampleCount t : ℝ) ∧
    44 * (sampleCount t : ℝ) ≤ lower * t⁻¹ ^ 3 ∧
    44 * (sampleCount t : ℝ) ≤ lower * t⁻¹ ∧
    0 ≤ lower ∧
    lower * t⁻¹ / 2 ≤ levelRadius lower gap j ∧
    levelRadius lower gap j ≤ lower ∧
    0 ≤ scalePenalty lower upper ∧
    scalePenalty lower upper ≤
      lower ^ 2 * gap + lower ^ 2 * t⁻¹ ^ 4 ∧
    scalePenalty lower upper ≤ 2 * (lower * t⁻¹) ^ 2 ∧
    gap ≤ t⁻¹ ^ 2 ∧
    sampleCount t + 2 ≤ p := by
  have ht : (0 : ℝ) < t := by linarith [hR.large]
  have htu : t * t⁻¹ = 1 := mul_inv_cancel₀ ht.ne'
  have hceilLower : t ^ 7 ≤ (sampleCount t : ℝ) := by
    unfold sampleCount
    exact Nat.le_ceil _
  have hceilUpper : (sampleCount t : ℝ) ≤ t ^ 7 + 1 := by
    unfold sampleCount
    exact (Nat.ceil_lt_add_one (by positivity)).le
  have hscale : t ^ 20 / 2 ≤ lower := by
    linarith [hR.power, hR.lowerScale]
  obtain ⟨hu0, hu1, hKu, hK, hM3, hM⟩ :=
    scale_ceiling_ratios hR.large htu hceilLower hceilUpper hscale
  have hu2 : t⁻¹ ≤ 1 / 2 := by
    nlinarith [hR.large]
  have hgapLower : t⁻¹ ^ 2 / 2 ≤ gap := by
    calc
      t⁻¹ ^ 2 / 2 = η / 2 := by rw [hR.width]
      _ ≤ gap := hR.gapLower
  have hgapUpper : gap ≤ t⁻¹ ^ 2 := by
    calc
      gap ≤ η := hR.gapUpper
      _ = t⁻¹ ^ 2 := hR.width
  have hL0 : 0 ≤ lower := by
    linarith [show 0 ≤ t ^ 20 by positivity]
  have hgap0 : 0 ≤ gap := by
    nlinarith [sq_nonneg t⁻¹]
  have hj0 : 0 ≤ (j : ℝ) := by positivity
  have hsqrtLower :
      t⁻¹ / 2 ≤ √((2 * (j : ℝ) + 1) * gap) := by
    refine Real.le_sqrt_of_sq_le ?_
    nlinarith [mul_nonneg hj0 hgap0, pow_pos hu0 2]
  have hsqrtUpper :
      √((2 * (j : ℝ) + 1) * gap) ≤ 1 := by
    refine Real.sqrt_le_iff.mpr ⟨zero_le_one, ?_⟩
    have hjn : (j : ℝ) + 1 ≤ (n : ℝ) := by
      exact_mod_cast hj
    have hjt : 2 * (j : ℝ) + 1 ≤ 2 * t := by
      linarith [hR.order]
    have hm := mul_le_mul hjt hgapUpper hgap0
      (show 0 ≤ 2 * t by positivity)
    have he : t * t⁻¹ ^ 2 = t⁻¹ := by
      rw [sq, ← mul_assoc, htu, one_mul]
    linarith
  have hνLower : lower * t⁻¹ / 2 ≤ levelRadius lower gap j := by
    have hm := mul_le_mul_of_nonneg_left hsqrtLower hL0
    unfold levelRadius
    linarith
  have hνUpper : levelRadius lower gap j ≤ lower := by
    have hm := mul_le_mul_of_nonneg_left hsqrtUpper hL0
    unfold levelRadius
    linarith
  have hD0 : 0 ≤ scalePenalty lower upper := by
    exact mul_nonneg hL0 (sub_nonneg.mpr hR.endpoints)
  have hDfine :
      scalePenalty lower upper ≤
        lower ^ 2 * gap + lower ^ 2 * t⁻¹ ^ 4 := by
    have h₁ := mul_le_mul_of_nonneg_left hR.length hL0
    have h₂ : η * gap ≤ t⁻¹ ^ 4 := by
      rw [hR.width]
      have hm := mul_le_mul_of_nonneg_left hgapUpper
        (sq_nonneg t⁻¹)
      linarith
    have h₃ := mul_le_mul_of_nonneg_left h₂ (sq_nonneg lower)
    unfold scalePenalty
    linarith
  have hD :
      scalePenalty lower upper ≤ 2 * (lower * t⁻¹) ^ 2 := by
    have h₁ : lower ^ 2 * gap ≤ lower ^ 2 * t⁻¹ ^ 2 :=
      mul_le_mul_of_nonneg_left hgapUpper (sq_nonneg _)
    have huSq : t⁻¹ ^ 2 ≤ 1 := by nlinarith
    have huFourth : t⁻¹ ^ 4 ≤ t⁻¹ ^ 2 := by
      nlinarith [mul_nonneg (sq_nonneg t⁻¹)
        (sub_nonneg.mpr huSq)]
    have h₂ : lower ^ 2 * t⁻¹ ^ 4 ≤ lower ^ 2 * t⁻¹ ^ 2 :=
      mul_le_mul_of_nonneg_left huFourth (sq_nonneg _)
    linarith
  have hcount : sampleCount t + 2 ≤ p := by
    have ht1 : 1 ≤ t := by linarith [hR.large]
    have ht7 : t ≤ t ^ 7 := by
      simpa using pow_le_pow_right₀ ht1 (show 1 ≤ 7 by norm_num)
    have ht8 : t ^ 8 ≤ t ^ 20 :=
      pow_le_pow_right₀ ht1 (by norm_num)
    have h₃ : (3 : ℝ) ≤ t ^ 7 := by
      linarith [hR.large]
    have hgrowth : t ^ 7 + 3 ≤ t ^ 8 := by
      have hm := mul_nonneg
        (show 0 ≤ t - 2 by linarith [hR.large])
        (show 0 ≤ t ^ 7 by positivity)
      nlinarith
    have hc : (sampleCount t : ℝ) + 2 ≤ (p : ℝ) := by
      linarith [hR.power, hR.primeLower]
    exact_mod_cast hc
  exact ⟨hu0, hu2, hKu, hK, hM3, hM, hL0, hνLower,
    hνUpper, hD0, hDfine, hD, hgapUpper, hcount⟩

/-! ## External family data and their geometric consequences -/

section Average

variable {X : Type*} [MetricSpace X] [MetricCone X] [HadamardSpace X]

-- Project 11 · P.M54950 · lines 39–41
/-- The line-family estimates used by the test-family construction. -/
def LineFamily (degree : X → ℝ)
    (combine : (k : ℕ) → (Fin k → ℤ) → (Fin k → X) → ℤ → X)
    (t l ν D : ℝ) (q : ℤ → X) : Prop :=
  ∀ σ : ℤ,
    coneNorm (q σ) = ν ∧
    degree (q σ) = 0 ∧
    ∀ g : X,
      g = combine ⌈l⌉₊
        (fun i => ((i : ℕ) : ℤ) + 1)
        (fun i => q (((i : ℕ) : ℤ) + 1)) σ →
      ((⌈l⌉₊ : ℝ) * ν) ^ 2 - 2 * (⌈l⌉₊ : ℝ) * D ≤
        coneNorm g ^ 2 ∧
      dist g ((⌈l⌉₊ : ℝ≥0) • q σ) ≤ 3 * l / t

-- Project 11 · P.M54950 · lines 47–48
/-- The half-scale estimate used for every slot after the first two. -/
def HalfScaleEstimate (X : Type*) [MetricSpace X] [MetricCone X] : Prop :=
  ∀ (x y : X) (e c : ℝ),
    dist y x ≤ e →
    0 < c →
    c / 2 + e ≤ coneNorm x →
    coneNorm y / 2 - e ^ 2 / c ≤
      coneNorm x - dist ((1 / 2 : ℝ≥0) • y) x

-- Project 11 · P.M54950 · lines 50–53
/-- A test family supplies the lower pairing bound for every admissible
combination of degree-zero points. -/
def TestFamilyEstimate (degree : X → ℝ)
    (combine : (k : ℕ) → (Fin k → ℤ) → (Fin k → X) → ℤ → X)
    {k : ℕ} (indices : Fin (k + 2) → ℤ)
    (t l ν D : ℝ) (q : ℤ → X) : Prop :=
  2 ≤ ν →
  LineFamily degree combine t l ν D q →
  ∃ (γ : ℤ → X) (μ : ℝ), ∀ σ : ℤ,
    coneNorm (γ σ) = μ ∧
    dist (γ σ) (q σ) ≤ 3 / t ∧
    ∀ a : Fin (k + 2) → X,
      (∀ i, degree (a i) = 0) →
      μ * ((∑ i, (μ - dist (a i) (γ (indices i)))) -
        D / (ν - 1)) ≤
      coneInner (combine (k + 2) indices a σ) (γ σ)

-- Project 11 · P.M54950 · lines 60–61
/-- The last `k` slots change the first two-slot combination by at most
`k * r` when each remaining point has norm at most `r`. -/
def TwoSlotEstimate (p k : ℕ)
    (combine : (m : ℕ) → (Fin m → ℤ) → (Fin m → X) → ℤ → X)
    (indices : Fin (k + 2) → ℤ) : Prop :=
  ∀ (a : Fin (k + 2) → X) (r : ℝ) (σ : ℤ),
    k + 2 ≤ p →
    (∀ i : Fin (k + 2), 2 ≤ (i : ℕ) → coneNorm (a i) ≤ r) →
    dist (combine (k + 2) indices a σ) (a 0 ⊞₂ a 1) ≤
      (k : ℝ) * r

-- Project 11 · P.M54950 · lines 73–76
/-- The two exact identities for the exceptional full-weight slots. -/
def TwoSlotIdentities (q : ℤ → X) (σ : ℤ)
    (ν lower gap : ℝ) : Prop :=
  coneInner (q σ) (q 0 ⊞₂ q (-1)) =
      2 * ν ^ 2 - lower ^ 2 * gap ∧
  dist (q 0 ⊞₂ q (-1)) ((2 : ℝ≥0) • q σ) ^ 2 =
      2 * lower ^ 2 * gap

-- Project 11 · P.M32704 · lines 204–207
/-- The test family loses at most `3 / t` in radial norm. -/
theorem test_radius_lower {t ν μ : ℝ} {x y : X}
    (hx : coneNorm x = ν) (hy : coneNorm y = μ)
    (hd : dist y x ≤ 3 / t) :
    ν - 3 * t⁻¹ ≤ μ := by
  have h := coneNorm_le_add_dist x y
  rw [hx, hy, dist_comm x y] at h
  rw [div_eq_mul_inv] at hd
  linarith

-- Project 11 · P.M32704 · lines 212–227
/-- Both slot types have loss at most `6 * t⁻¹`.

The full slots use the triangle inequality. The half slots use the
quadratic half-scale estimate. -/
theorem slot_pairing_lower {k : ℕ} (i : Fin k)
    {t ν μ : ℝ} {x y : X}
    (hHalf : HalfScaleEstimate X)
    (hu0 : 0 < t⁻¹) (hu2 : t⁻¹ ≤ 1 / 2)
    (hν : 2 ≤ ν) (hμ : ν - 3 * t⁻¹ ≤ μ)
    (hx : coneNorm x = ν) (hy : coneNorm y = μ)
    (hd : dist y x ≤ 3 / t)
    (hHalfRange : ν / 2 + 3 / t ≤ μ) :
    (if (i : ℕ) < 2 then ν - 6 * t⁻¹ else ν / 2 - 6 * t⁻¹) ≤
      μ - dist (slotWeight i • x) y := by
  have he : 3 / t = 3 * t⁻¹ := div_eq_mul_inv _ _
  unfold slotWeight
  split_ifs with hi
  · rw [one_smul, dist_comm]
    linarith
  · have hh := hHalf y x (3 / t) ν
      (by rw [dist_comm]; exact hd)
      (by linarith)
      (by rw [hy]; exact hHalfRange)
    rw [hx, hy] at hh
    have herr : (3 / t) ^ 2 / ν ≤ 6 * t⁻¹ := by
      rw [div_le_iff₀ (by linarith), he]
      nlinarith
    linarith

-- Project 11 · P.M32704 · lines 228–234
/-- Sum the two full slots and the `k` half slots. -/
theorem sum_slot_pairing_lower {k : ℕ} {ν u : ℝ}
    (f : Fin (k + 2) → ℝ)
    (hf : ∀ i : Fin (k + 2),
      (if (i : ℕ) < 2 then ν - 6 * u else ν / 2 - 6 * u) ≤ f i) :
    (2 + (k : ℝ) / 2) * ν - ((k : ℝ) + 2) * (6 * u) ≤
      ∑ i, f i := by
  refine le_trans (le_of_eq ?_) (Finset.sum_le_sum fun i _ => hf i)
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
  simp only [Fin.val_zero, Fin.val_succ]
  simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]; ring

-- Project 11 · P.M32704 · lines 259–266
/-- The lower pairing estimate cancels the leading quadratic terms.
The remaining distance has squared error at most
`2 * (K / 2) * (2 * lower ^ 2 * u ^ 4)`. -/
theorem shifted_distance_sq_le
    {h q V : X} {W : ℝ≥0} {K ν D lower gap u : ℝ}
    (hW : (W : ℝ) = K / 2)
    (hK : 0 ≤ K)
    (hq : coneNorm q = ν)
    (hV : coneInner q V = 2 * ν ^ 2 - lower ^ 2 * gap)
    (htwo : dist h V ≤ K * (ν / 2))
    (hip : (2 + K / 2) * ν ^ 2 - D - lower ^ 2 * u ^ 4 ≤
      coneInner h q)
    (hD : D ≤ lower ^ 2 * gap + lower ^ 2 * u ^ 4) :
    dist h (W • q ⊞₂ V) ^ 2 ≤
      2 * (K / 2) * (2 * lower ^ 2 * u ^ 4) := by
  have hA := dist_box_shift_sq_le h q V W
  rw [hq, hV, hW] at hA
  have h₁ := mul_le_mul_of_nonneg_left hip
    (show 0 ≤ K / 2 by positivity)
  have h₂ : dist h V ^ 2 ≤ (K / 2 * ν) ^ 2 :=
    pow_le_pow_left₀ dist_nonneg (by linarith) 2
  have h₃ := mul_le_mul_of_nonneg_left hD
    (show 0 ≤ K / 2 by positivity)
  linarith

-- Project 11 · P.M32704 · lines 267–269
/-- The second distance follows directly from the exact slot identity. -/
theorem exceptional_distance_sq_le
    {V q : X} {lower gap u : ℝ}
    (hV : dist V ((2 : ℝ≥0) • q) ^ 2 = 2 * lower ^ 2 * gap)
    (hgap : gap ≤ u ^ 2) :
    dist V ((2 : ℝ≥0) • q) ^ 2 ≤ 2 * lower ^ 2 * u ^ 2 := by
  rw [hV]
  linarith [mul_le_mul_of_nonneg_left hgap (sq_nonneg lower)]

-- Project 11 · P.M32704 · lines 270–280
/-- Split the normalized distance into its shifted and exceptional
parts. The common box summand does not increase the second distance. -/
theorem normalized_distance_split (h q V : X) (W : ℝ≥0) :
    dist ((W + 2)⁻¹ • h) q ≤
      ((W + 2 : ℝ≥0) : ℝ)⁻¹ *
        (dist h (W • q ⊞₂ V) + dist V ((2 : ℝ≥0) • q)) := by
  have hpos : (0 : ℝ≥0) < W + 2 := by positivity
  have hdist :
      dist h ((W + 2) • q) ≤
        dist h (W • q ⊞₂ V) + dist V ((2 : ℝ≥0) • q) := by
    rw [← box_same_ray]
    refine (dist_triangle _ (W • q ⊞₂ V) _).trans ?_
    exact add_le_add le_rfl (dist_box_common_le _ _ _)
  calc
    dist ((W + 2)⁻¹ • h) q =
        dist ((W + 2)⁻¹ • h) ((W + 2)⁻¹ • ((W + 2) • q)) := by
          rw [inv_smul_smul₀ hpos.ne']
    _ = ((W + 2 : ℝ≥0) : ℝ)⁻¹ * dist h ((W + 2) • q) := by
          rw [radial_dist, NNReal.coe_inv]
    _ ≤ ((W + 2 : ℝ≥0) : ℝ)⁻¹ *
        (dist h (W • q ⊞₂ V) + dist V ((2 : ℝ≥0) • q)) :=
          mul_le_mul_of_nonneg_left hdist (by positivity)

end Average

end NormalizedAverageDistance

open NormalizedAverageDistance

-- Project 11 · P.M54950 · lines 78–81, 152
-- Project 11 · P.M32704 · lines 192–285
/-- The normalized weighted combination stays close to its reference
point.

The first two samples have full weight. The remaining `⌈t ^ 7⌉₊`
samples have half weight. The test family controls the polar pairing,
and the two exceptional slots supply the exact quadratic identities.

The arithmetic construction supplies `hR`, the line family, the test
family, and the two-slot estimates. The index map has initial entries
`0` and `-1`, as in the source. -/
theorem normalized_average_distance
    {X : Type*} [MetricSpace X] [MetricCone X] [HadamardSpace X]
    {p n j : ℕ} {t η l lower upper gap : ℝ}
    (degree : X → ℝ)
    (hdegree : ∀ (a : ℝ≥0) (x : X),
      degree (a • x) = (a : ℝ) * degree x)
    (combine : (k : ℕ) → (Fin k → ℤ) → (Fin k → X) → ℤ → X)
    (indices : Fin (sampleCount t + 2) → ℤ)
    (hindexZero : indices 0 = 0)
    (hindexOne : indices 1 = -1)
    (q : ℤ → X) (σ : ℤ)
    (hR : ScaleParameters p n t η l lower upper gap)
    (hj : j < n)
    (hTest : TestFamilyEstimate degree combine indices
      t l (levelRadius lower gap j) (scalePenalty lower upper) q)
    (hHalf : HalfScaleEstimate X)
    (hTwo : TwoSlotEstimate p (sampleCount t) combine indices)
    (hLines : LineFamily degree combine t l
      (levelRadius lower gap j) (scalePenalty lower upper) q)
    (hIdentities : TwoSlotIdentities q σ
      (levelRadius lower gap j) lower gap) :
    dist ((totalSlotWeight t)⁻¹ •
      combine (sampleCount t + 2) indices
        (fun i => slotWeight i • q (indices i)) σ) (q σ) ≤
      3 * lower * (stepDecay t + t⁻¹ ^ 8) := by
  obtain ⟨hu0, hu2, hKu, hK, hM3, hM, hL0, hνLower, hνUpper,
    hD0, hDfine, hD, hgap, hcount⟩ :=
      NormalizedAverageDistance.average_scale_bounds hR hj
  have ht : (0 : ℝ) < t := by linarith [hR.large]
  have hu1 : t⁻¹ ≤ 1 := by linarith
  set ν := levelRadius lower gap j with hνdef
  have hν : 2 ≤ ν := by nlinarith
  have hνLarge : 12 ≤ ν := by nlinarith
  obtain ⟨γ, μ, hγ⟩ := hTest hν hLines
  have he : 3 / t = 3 * t⁻¹ := div_eq_mul_inv _ _
  have hμ : ν - 3 * t⁻¹ ≤ μ :=
    NormalizedAverageDistance.test_radius_lower
      (hLines σ).1 (hγ σ).1 (hγ σ).2.1
  have hHalfRange : ν / 2 + 3 / t ≤ μ := by linarith
  let a : Fin (sampleCount t + 2) → X :=
    fun i => slotWeight i • q (indices i)
  have hzero : ∀ i, degree (a i) = 0 := by
    intro i
    dsimp only [a]
    rw [hdegree, (hLines (indices i)).2.1, mul_zero]
  have hslot : ∀ i : Fin (sampleCount t + 2),
      (if (i : ℕ) < 2 then ν - 6 * t⁻¹ else ν / 2 - 6 * t⁻¹) ≤
        μ - dist (a i) (γ (indices i)) := by
    intro i
    exact NormalizedAverageDistance.slot_pairing_lower
      i hHalf hu0 hu2 hν hμ
      (hLines (indices i)).1 (hγ (indices i)).1
      (hγ (indices i)).2.1 hHalfRange
  have hsum :
      (2 + (sampleCount t : ℝ) / 2) * ν -
        ((sampleCount t : ℝ) + 2) * (6 * t⁻¹) ≤
      ∑ i, (μ - dist (a i) (γ (indices i))) :=
    NormalizedAverageDistance.sum_slot_pairing_lower
      (fun i => μ - dist (a i) (γ (indices i))) hslot
  have htwo := hTwo a (ν / 2) σ hcount (by
    intro i hi
    have hnot : ¬ (i : ℕ) < 2 := not_lt.mpr hi
    dsimp only [a, slotWeight]
    rw [if_neg hnot, NormalizedAverageDistance.radial_smul,
      (hLines (indices i)).1]
    norm_num
    <;> linarith)
  have hVeq : a 0 ⊞₂ a 1 = q 0 ⊞₂ q (-1) := by
    have hzeroWeight :
        slotWeight (0 : Fin (sampleCount t + 2)) = 1 := by
      simp [slotWeight]
    have honeWeight :
        slotWeight (1 : Fin (sampleCount t + 2)) = 1 := by
      simp [slotWeight]
    dsimp only [a]
    rw [hzeroWeight, honeWeight, one_smul, one_smul,
      hindexZero, hindexOne]
  rw [hVeq] at htwo
  set V := q 0 ⊞₂ q (-1) with hVdef
  obtain ⟨hVpair, hVdist⟩ := hIdentities
  change coneInner (q σ) V = 2 * ν ^ 2 - lower ^ 2 * gap at hVpair
  change dist V ((2 : ℝ≥0) • q σ) ^ 2 =
    2 * lower ^ 2 * gap at hVdist
  have hVnorm : coneNorm V ≤ 2 * ν :=
    NormalizedAverageDistance.coneNorm_box_le_two_mul
      (q 0) (q (-1)) (by linarith)
      (hLines 0).1 (hLines (-1)).1
  let h := combine (sampleCount t + 2) indices a σ
  change dist h V ≤ (sampleCount t : ℝ) * (ν / 2) at htwo
  have hnorm :
      coneNorm h ≤ (2 + (sampleCount t : ℝ) / 2) * ν := by
    have htri := NormalizedAverageDistance.coneNorm_le_add_dist h V
    linarith
  have hIq :
      coneInner h (γ σ) - coneInner h (q σ) ≤
        coneNorm h * (3 * t⁻¹) := by
    have hd : dist (γ σ) (q σ) ≤ 3 * t⁻¹ := by
      rw [← he]
      exact (hγ σ).2.1
    exact
      (NormalizedAverageDistance.coneInner_sub_le_norm_mul_dist
        h (γ σ) (q σ)).trans
        (mul_le_mul_of_nonneg_left hd
          (NormalizedAverageDistance.radial_nonneg h))
  have htestPair := (hγ σ).2.2 a hzero
  change μ * ((∑ i, (μ - dist (a i) (γ (indices i)))) -
    scalePenalty lower upper / (ν - 1)) ≤
      coneInner h (γ σ) at htestPair
  have hip := NormalizedAverageDistance.pairing_lower_bound
    hu0 hu1 hK hM3 hM hνLower hνUpper hD0 hD hμ hsum
    htestPair hIq hnorm
  let W : ℝ≥0 := (sampleCount t : ℝ≥0) / 2
  have hWr : (W : ℝ) = (sampleCount t : ℝ) / 2 := by
    simp [W]
  have htotal : totalSlotWeight t = W + 2 := by
    unfold totalSlotWeight
    change 2 + W = W + 2
    exact add_comm _ _
  have hA :
      dist h (W • q σ ⊞₂ V) ^ 2 ≤
        2 * ((sampleCount t : ℝ) / 2) *
          (2 * lower ^ 2 * t⁻¹ ^ 4) :=
    NormalizedAverageDistance.shifted_distance_sq_le
      hWr (by positivity) (hLines σ).1 hVpair htwo hip hDfine
  have hB :
      dist V ((2 : ℝ≥0) • q σ) ^ 2 ≤
        2 * lower ^ 2 * t⁻¹ ^ 2 :=
    NormalizedAverageDistance.exceptional_distance_sq_le hVdist hgap
  have htotalReal :
      ((W + 2 : ℝ≥0) : ℝ) = 2 + (sampleCount t : ℝ) / 2 := by
    rw [NNReal.coe_add, hWr]
    norm_num; ring
  change dist ((totalSlotWeight t)⁻¹ • h) (q σ) ≤
    3 * lower * (stepDecay t + t⁻¹ ^ 8)
  rw [htotal]
  refine
    (NormalizedAverageDistance.normalized_distance_split
      h (q σ) V W).trans ?_
  rw [htotalReal, stepDecay]
  exact NormalizedAverageDistance.normalized_quadratic_distance_le
    ht rfl hKu (by positivity) hL0 hA hB

end RationalAbcReading.Lifts

end
