import RationalAbc.Lifts.MetricCone
import RationalAbc.Lifts.HalfScaleDistance
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Basic.NNReal.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.AbsoluteValue.Basic
import Mathlib.Data.Rat.Floor
import Mathlib.Tactic

/-!
# Weighted sums and normalized averages in a metric cone

Reading edition of MIT Project 11, P.M27142 and P.M55760.

The first two slots have weight one. Each remaining slot has weight
one half. The total weight normalizes the cone combination.

The scalar estimates retain the coefficients and exponents from
P.M27142, lines 15–72. The weighted sum uses P.M55760, lines 10–13.

The geometric result below proves an explicit contraction directly from the
squared distance sum, the polar pairing inequality, and the radial norm
defect.
-/

open scoped NNReal BigOperators

noncomputable section

namespace RationalAbcReading.Lifts.NormalizedAverage

open MetricCone

/-- Number of half-weight samples. -/
def sampleCount (t : ℝ) : ℕ :=
  ⌈t ^ 7⌉₊

/-- The first two slots have full weight. The other slots have half weight. -/
def slotWeight {H : ℕ} (v : Fin (H + 2)) : ℝ≥0 :=
  if v.val < 2 then 1 else 1 / 2

/-- Total weight of the two full slots and the half-weight samples. -/
def totalSlotWeight (t : ℝ) : ℝ≥0 :=
  2 + (sampleCount t : ℝ≥0) / 2

-- Project 11 · P.M55760 · w887932 · lines 10–13
theorem sum_slotWeight (H : ℕ) :
    ∑ v : Fin (H + 2), (slotWeight v : ℝ) = 2 + (H : ℝ) / 2 := by
  have htail (v : Fin H) :
      (slotWeight v.succ.succ : ℝ) = 1 / 2 := by
    have h : ¬v.succ.succ.val < 2 := by
      simp only [Fin.val_succ]
      omega
    simp [slotWeight, h, dite_eq_left, ite_eq_left]
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
  simp only [htail]
  simp [slotWeight, Fin.val_succ]
  ring

-- Project 11 · P.M27142 · w941356 · lines 15–16
theorem coe_totalSlotWeight (t : ℝ) :
    (totalSlotWeight t : ℝ) = 2 + (sampleCount t : ℝ) / 2 := by
  simp [totalSlotWeight]

-- Project 11 · P.M27142 · v728609 · lines 18–25
theorem sampleCount_add_two_le {t l : ℝ}
    (ht : 10 ^ 6 ≤ t) (hl : t ^ 20 ≤ l) :
    ((sampleCount t + 2 : ℕ) : ℝ) ≤ l := by
  have h1 : (1 : ℝ) ≤ t := by linarith
  have hc : (sampleCount t : ℝ) < t ^ 7 + 1 := by
    unfold sampleCount
    exact Nat.ceil_lt_add_one (by positivity)
  have a : t ≤ t ^ 13 := le_self_pow₀ h1 (by norm_num)
  have b : 1 ≤ t ^ 7 := one_le_pow₀ h1
  have e : t ^ 20 = t ^ 7 * t ^ 13 := by ring
  have hab := mul_le_mul_of_nonneg_left a (show 0 ≤ t ^ 7 by positivity)
  have hlarge := mul_le_mul_of_nonneg_left
    (show (4 : ℝ) ≤ t by linarith) (show 0 ≤ t ^ 7 by positivity)
  push_cast
  nlinarith

-- Project 11 · P.M27142 · w849655 · lines 27–31
theorem sum_two_add_slotWeight_mul (H : ℕ) (c : ℝ) :
    ∑ v : Fin (H + 2), (2 + (slotWeight v : ℝ) * c) =
      2 * ((H : ℝ) + 2) + (2 + (H : ℝ) / 2) * c := by
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, sum_slotWeight]
  simp
  ring

-- Project 11 · P.M27142 · w965740 · lines 33–39
theorem norm_mul_sum_defect_le {N S T a L B : ℝ}
    (hN : 0 ≤ N) (hT : 0 ≤ T) (ha : 0 ≤ a)
    (hS : S ≤ T * a) (hL : S - N ≤ L)
    (hB : a * L ≤ B) (hB0 : 0 ≤ B) :
    N * (S - N) ≤ T * B := by
  rcases le_total (S - N) 0 with h | h
  · nlinarith [mul_le_mul_of_nonneg_left h hN, mul_nonneg hT hB0]
  · calc
      N * (S - N) ≤ (T * a) * L :=
        mul_le_mul (by linarith) hL h (by positivity)
      _ = T * (a * L) := by ring
      _ ≤ T * B := mul_le_mul_of_nonneg_left hB hT

-- Project 11 · P.M27142 · w657519 · lines 41–43
theorem weighted_radius_le {H r ν : ℝ}
    (hH : 0 ≤ H) (hr : r ≤ ν + 5) :
    2 * (H + 2) + (2 + H / 2) * r ≤
      (2 + H / 2) * (ν + 14) := by
  nlinarith [mul_le_mul_of_nonneg_left hr
    (show 0 ≤ 2 + H / 2 by positivity)]

-- Project 11 · P.M27142 · v582706 · lines 45–50
theorem sample_radius_le_fourth_power {H R l : ℝ}
    (hk : H + 2 ≤ l) (hR : R ≤ l ^ 2)
    (hR0 : 0 ≤ R) (hl : 3 ≤ l) :
    (H + 2) * R + 2 * (H + 2) ≤ l ^ 4 := by
  have a1 : (H + 2) * R ≤ l * l ^ 2 :=
    mul_le_mul hk hR hR0 (by positivity)
  have a2 : l ≤ l ^ 3 := le_self_pow₀ (by linarith) (by norm_num)
  have a3 := mul_le_mul_of_nonneg_right hl
    (show 0 ≤ l ^ 3 by positivity)
  nlinarith

-- Project 11 · P.M27142 · w382677 · lines 52–64
theorem weighted_error_le_fourth_power {T c l J D₁ D₂ : ℝ}
    (hT0 : 0 ≤ T) (hT : T ≤ l)
    (hc0 : 0 ≤ c) (hc : c ≤ l)
    (hD₁ : D₁ ≤ J ^ 2 / 2) (hD₂ : D₂ ≤ J ^ 2 / 2)
    (hl : 2 ≤ l) (hJ : l ^ 7 ≤ J) :
    T * (c * (D₁ + D₂ + l ^ 5)) ≤ J ^ 4 := by
  have hl2 : l ^ 2 ≤ l ^ 7 :=
    pow_le_pow_right₀ (by linarith) (by norm_num)
  have hl7 : l ≤ l ^ 7 :=
    le_self_pow₀ (by linarith) (by norm_num)
  have hJ2 : 2 ≤ J := hl.trans (hl7.trans hJ)
  have hl0 : 0 ≤ l := by linarith
  have hJ0 : 0 ≤ J := by linarith
  calc
    T * (c * (D₁ + D₂ + l ^ 5)) ≤
        T * (c * (J ^ 2 + l ^ 5)) := by
      apply mul_le_mul_of_nonneg_left _ hT0
      apply mul_le_mul_of_nonneg_left _ hc0
      linarith
    _ ≤ l * (l * (J ^ 2 + l ^ 5)) := by
      gcongr
    _ = l ^ 2 * J ^ 2 + l ^ 7 := by ring
    _ ≤ J * J ^ 2 + J := by
      exact add_le_add
        (mul_le_mul_of_nonneg_right (hl2.trans hJ) (sq_nonneg J)) hJ
    _ ≤ J ^ 4 := by
      have e1 := mul_le_mul_of_nonneg_right hJ2
        (show 0 ≤ J * J ^ 2 by positivity)
      have e2 : J ≤ J * J ^ 2 :=
        le_mul_of_one_le_right hJ0 (one_le_pow₀ (by linarith))
      have e3 : J ^ 4 = J * (J * J ^ 2) := by ring
      linarith

-- Project 11 · P.M27142 · w813744 · lines 66–72
theorem combined_error_le {D S L F T c l D₁ D₂ σ : ℝ}
    (hD : D ≤ S + L * F + l ^ 15)
    (hS : S ≤ T * (c * (D₁ + D₂ + l ^ 5)))
    (hF : L * F ≤ L * (T * c * σ))
    (hTc : 1 ≤ T * c) (hl : 2 ≤ l) :
    D ≤ T * c * (D₁ + D₂ + σ * L + l ^ 21) := by
  have hl1 : 1 ≤ l := by linarith
  have h5 : l ^ 5 ≤ l ^ 15 :=
    pow_le_pow_right₀ hl1 (by norm_num)
  have h16 : l ^ 16 ≤ l ^ 21 :=
    pow_le_pow_right₀ hl1 (by norm_num)
  have h15 := mul_le_mul_of_nonneg_right hl
    (show 0 ≤ l ^ 15 by positivity)
  have e : l * l ^ 15 = l ^ 16 := by ring
  have c1 : l ^ 5 + l ^ 15 ≤ l ^ 21 := by linarith
  have c2 : l ^ 15 ≤ T * c * l ^ 15 :=
    le_mul_of_one_le_left (by positivity) hTc
  have c3 := mul_le_mul_of_nonneg_left c1
    (show 0 ≤ T * c by linarith)
  nlinarith

/-- Each slot has strictly positive weight. -/
theorem slotWeight_pos {H : ℕ} (v : Fin (H + 2)) :
    0 < (slotWeight v : ℝ) := by
  unfold slotWeight
  split <;> norm_num

-- Project 11 · P.M55760 · lines 35–38
theorem slotWeight_le_one {H : ℕ} (v : Fin (H + 2)) :
    (slotWeight v : ℝ) ≤ 1 := by
  unfold slotWeight
  split <;> norm_num

/-- The two full slots give a positive lower bound for the total weight. -/
theorem two_le_totalSlotWeight (t : ℝ) :
    2 ≤ (totalSlotWeight t : ℝ) := by
  rw [coe_totalSlotWeight]
  have h : 0 ≤ (sampleCount t : ℝ) := Nat.cast_nonneg _
  linarith

theorem totalSlotWeight_pos (t : ℝ) :
    0 < (totalSlotWeight t : ℝ) := by
  linarith [two_le_totalSlotWeight t]

-- Project 11 · P.M55760 · lines 10–13, 57–62
theorem sum_slotWeight_eq_totalSlotWeight (t : ℝ) :
    ∑ v : Fin (sampleCount t + 2), (slotWeight v : ℝ) =
      (totalSlotWeight t : ℝ) := by
  rw [sum_slotWeight, coe_totalSlotWeight]

-- Project 11 · P.M55760 · lines 57–62
theorem sum_weighted_error_le {t c D₁ D₂ l : ℝ}
    (D : Fin (sampleCount t + 2) → ℝ)
    (hD : ∀ v, D v ≤
      (slotWeight v : ℝ) * (c * (D₁ + D₂ + l ^ 5))) :
    ∑ v, D v ≤ (totalSlotWeight t : ℝ) * (c * (D₁ + D₂ + l ^ 5)) := by
  calc
    ∑ v, D v ≤
        ∑ v : Fin (sampleCount t + 2),
          (slotWeight v : ℝ) * (c * (D₁ + D₂ + l ^ 5)) :=
      Finset.sum_le_sum fun v _ => hD v
    _ = _ := by
      rw [← Finset.sum_mul, sum_slotWeight_eq_totalSlotWeight]

section ConeEstimates

variable {X : Type*} [MetricSpace X] [MetricCone X] [HadamardSpace X]

/-- Symmetry follows directly from the polar distance formula. -/
private theorem polar_symm (x y : X) :
    coneInner x y = coneInner y x := by
  unfold coneInner
  rw [dist_comm x y]
  ring

/-- The polar pairing of a point with itself is its squared radial norm. -/
private theorem polar_self (x : X) :
    coneInner x x = coneNorm x ^ 2 := by
  unfold coneInner
  rw [dist_self]
  ring

/-- Radial scaling in the second argument of the polar pairing. -/
private theorem polar_smul_right (x y : X) (b : ℝ≥0) :
    coneInner x (b • y) = (b : ℝ) * coneInner x y := by
  rw [polar_symm x (b • y), coneInner_smul_left, polar_symm y x]

/-- Squared radial norms scale by the square of the scalar. -/
private theorem radial_smul_sq (b : ℝ≥0) (x : X) :
    coneNorm (b • x) ^ 2 = (b : ℝ) ^ 2 * coneNorm x ^ 2 := by
  rw [← polar_self, coneInner_smul_left, polar_smul_right, polar_self]
  ring

/-- Radial norms scale by the nonnegative scalar. -/
private theorem radial_smul (b : ℝ≥0) (x : X) :
    coneNorm (b • x) = (b : ℝ) * coneNorm x := by
  have h := radial_smul_sq b x
  have hx : 0 ≤ coneNorm x := by
    unfold coneNorm
    exact dist_nonneg
  have hb : 0 ≤ (b : ℝ) := b.property
  have hbx : 0 ≤ coneNorm (b • x) := by
    unfold coneNorm
    exact dist_nonneg
  have hp : 0 ≤ (b : ℝ) * coneNorm x := mul_nonneg hb hx
  have he : coneNorm (b • x) ^ 2 = ((b : ℝ) * coneNorm x) ^ 2 := by
    rw [h, mul_pow]
  nlinarith

-- Project 11 · P.M27142 · lines 134–139
theorem sum_coneNorm_le {H : ℕ} {r : ℝ}
    (a y : Fin (H + 2) → X)
    (hy : ∀ v, coneNorm (y v) = r)
    (ha : ∀ v, dist (a v) (slotWeight v • y v) ≤ 2) :
    ∑ v, coneNorm (a v) ≤
      2 * ((H : ℝ) + 2) + (2 + (H : ℝ) / 2) * r := by
  rw [← sum_two_add_slotWeight_mul]
  refine Finset.sum_le_sum fun v _ => ?_
  have h : coneNorm (a v) ≤
      dist (a v) (slotWeight v • y v) +
        coneNorm (slotWeight v • y v) :=
    dist_triangle _ _ _
  rw [radial_smul, hy v] at h
  linarith [ha v]

-- Project 11 · P.M27142 · lines 41–43, 134–139
theorem sum_coneNorm_le_totalSlotWeight {t r ν : ℝ}
    (a y : Fin (sampleCount t + 2) → X)
    (hy : ∀ v, coneNorm (y v) = r)
    (ha : ∀ v, dist (a v) (slotWeight v • y v) ≤ 2)
    (hr : r ≤ ν + 5) :
    ∑ v, coneNorm (a v) ≤ (totalSlotWeight t : ℝ) * (ν + 14) := by
  rw [coe_totalSlotWeight]
  exact (sum_coneNorm_le a y hy ha).trans
    (weighted_radius_le (Nat.cast_nonneg _) hr)

-- Project 11 · P.M27142 · lines 140–144
theorem sum_dist_le_two_mul_count {H : ℕ}
    (a b : Fin (H + 2) → X)
    (h : ∀ v, dist (a v) (b v) ≤ 2) :
    ∑ v, dist (a v) (b v) ≤ 2 * ((H : ℝ) + 2) := by
  calc
    ∑ v, dist (a v) (b v) ≤ ∑ _v : Fin (H + 2), (2 : ℝ) :=
      Finset.sum_le_sum fun v _ => h v
    _ = 2 * ((H : ℝ) + 2) := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      push_cast
      ring

-- Project 11 · P.M27142 · lines 33–39, 107–110, 134–139
theorem coneNorm_mul_sum_defect_le {t r ν L B : ℝ}
    (a y : Fin (sampleCount t + 2) → X)
    (comb : (Fin (sampleCount t + 2) → X) → X)
    (hy : ∀ v, coneNorm (y v) = r)
    (ha : ∀ v, dist (a v) (slotWeight v • y v) ≤ 2)
    (hr : r ≤ ν + 5) (hν : 0 ≤ ν + 14)
    (hL : (∑ v, coneNorm (a v)) - coneNorm (comb a) ≤ L)
    (hB : (ν + 14) * L ≤ B) (hB0 : 0 ≤ B) :
    coneNorm (comb a) *
        ((∑ v, coneNorm (a v)) - coneNorm (comb a)) ≤
      (totalSlotWeight t : ℝ) * B := by
  have hN : 0 ≤ coneNorm (comb a) := by
    unfold coneNorm
    exact dist_nonneg
  exact norm_mul_sum_defect_le hN (totalSlotWeight_pos t).le hν
    (sum_coneNorm_le_totalSlotWeight a y hy ha hr) hL hB hB0

/-- The weighted squared distance controls the polar pairing defect.
The difference between the two sides, after multiplication by the
weight, is the square of the radial error. -/
private theorem slot_distance_sq_bound (x y : X) (b : ℝ≥0)
    (hb : 0 < (b : ℝ)) (r : ℝ) :
    2 * r * coneNorm x - (b : ℝ) * r ^ 2 +
        (b : ℝ) * coneNorm y ^ 2 - 2 * coneInner x y ≤
      dist x (b • y) ^ 2 / (b : ℝ) := by
  apply (le_div_iff₀ hb).2
  rw [dist_sq_eq, radial_smul_sq, polar_smul_right]
  nlinarith [sq_nonneg (coneNorm x - (b : ℝ) * r)]

/-- Sum the individual polar estimates before normalizing the combination. -/
private theorem sum_slot_distance_sq_bound {t : ℝ}
    (a : Fin (sampleCount t + 2) → X) (y : X) (r : ℝ) :
    2 * r * (∑ v, coneNorm (a v)) -
          (totalSlotWeight t : ℝ) * r ^ 2 +
          (totalSlotWeight t : ℝ) * coneNorm y ^ 2 -
          2 * (∑ v, coneInner (a v) y) ≤
      ∑ v, dist (a v) (slotWeight v • y) ^ 2 / (slotWeight v : ℝ) := by
  have h :
      (∑ v : Fin (sampleCount t + 2),
        (2 * r * coneNorm (a v) - (slotWeight v : ℝ) * r ^ 2 +
          (slotWeight v : ℝ) * coneNorm y ^ 2 -
          2 * coneInner (a v) y)) ≤
        ∑ v, dist (a v) (slotWeight v • y) ^ 2 /
          (slotWeight v : ℝ) :=
    Finset.sum_le_sum fun v _ =>
      slot_distance_sq_bound (a v) y (slotWeight v) (slotWeight_pos v) r
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
    ← Finset.sum_mul, ← Finset.mul_sum,
    sum_slotWeight_eq_totalSlotWeight] at h
  exact h

/-- The inverse total weight cancels the quadratic scaling factor. -/
private theorem normalized_dist_sq_identity (t : ℝ) (x y : X) :
    (totalSlotWeight t : ℝ) ^ 2 *
        dist ((totalSlotWeight t)⁻¹ • x) y ^ 2 =
      coneNorm x ^ 2 + (totalSlotWeight t : ℝ) ^ 2 * coneNorm y ^ 2 -
        2 * (totalSlotWeight t : ℝ) * coneInner x y := by
  have hT : (totalSlotWeight t : ℝ) ≠ 0 :=
    (totalSlotWeight_pos t).ne'
  rw [dist_sq_eq, radial_smul_sq, coneInner_smul_left]
  simp only [NNReal.coe_inv]
  field_simp <;> ring

/-- The radial correction is exact when the reference radius equals
the sum of the radial norms divided by the total weight. -/
private theorem radial_correction {S T : ℝ} (hT : 0 < T) :
    T * (2 * (S / T) * S - T * (S / T) ^ 2) = S ^ 2 := by
  have h : S / T * T = S := by
    symm
    exact (div_eq_iff hT.ne').mp (rfl : S / T = S / T)
  calc
    T * (2 * (S / T) * S - T * (S / T) ^ 2) =
        2 * (S / T * T) * S - (S / T * T) ^ 2 := by ring
    _ = S ^ 2 := by rw [h]; ring

/-- The squared normalized distance retains the full radial defect.
The pairing hypothesis is the superadditivity inequality for the
cone combination. The entries of `a` already include their slot weights. -/
theorem normalized_average_distance_sq {t : ℝ}
    (a : Fin (sampleCount t + 2) → X)
    (comb : (Fin (sampleCount t + 2) → X) → X) (y : X)
    (hpair : (∑ v, coneInner (a v) y) ≤ coneInner (comb a) y) :
    (totalSlotWeight t : ℝ) ^ 2 *
        dist ((totalSlotWeight t)⁻¹ • comb a) y ^ 2 +
      ((∑ v, coneNorm (a v)) + coneNorm (comb a)) *
        ((∑ v, coneNorm (a v)) - coneNorm (comb a)) ≤
      (totalSlotWeight t : ℝ) *
        ∑ v, dist (a v) (slotWeight v • y) ^ 2 /
          (slotWeight v : ℝ) := by
  let T : ℝ := totalSlotWeight t
  let S : ℝ := ∑ v, coneNorm (a v)
  have hT : 0 < T := totalSlotWeight_pos t
  have hsum := sum_slot_distance_sq_bound a y (S / T)
  have hmul := mul_le_mul_of_nonneg_left hsum hT.le
  have hp := mul_le_mul_of_nonneg_left hpair hT.le
  have hc := radial_correction (S := S) hT
  rw [normalized_dist_sq_identity]
  dsimp [S, T] at hmul hp hc
  nlinarith only [hmul, hp, hc]

/-- Normalize the weighted squared distance sum. The nonnegative
radial defect can only decrease the resulting distance bound. -/
theorem normalized_average_distance {t : ℝ}
    (a : Fin (sampleCount t + 2) → X)
    (comb : (Fin (sampleCount t + 2) → X) → X) (y : X)
    (hpair : (∑ v, coneInner (a v) y) ≤ coneInner (comb a) y)
    (hradial : coneNorm (comb a) ≤ ∑ v, coneNorm (a v)) :
    dist ((totalSlotWeight t)⁻¹ • comb a) y ≤
      Real.sqrt
        ((∑ v, dist (a v) (slotWeight v • y) ^ 2 /
          (slotWeight v : ℝ)) / (totalSlotWeight t : ℝ)) := by
  have hT := totalSlotWeight_pos t
  have hN : 0 ≤ coneNorm (comb a) := by
    unfold coneNorm
    exact dist_nonneg
  have hS : 0 ≤ ∑ v, coneNorm (a v) := hN.trans hradial
  have hdef :
      0 ≤ ((∑ v, coneNorm (a v)) + coneNorm (comb a)) *
        ((∑ v, coneNorm (a v)) - coneNorm (comb a)) :=
    mul_nonneg (add_nonneg hS hN) (sub_nonneg.mpr hradial)
  have h := normalized_average_distance_sq a comb y hpair
  have hsq :
      dist ((totalSlotWeight t)⁻¹ • comb a) y ^ 2 ≤
        (∑ v, dist (a v) (slotWeight v • y) ^ 2 /
          (slotWeight v : ℝ)) / (totalSlotWeight t : ℝ) := by
    apply (le_div_iff₀ hT).2
    apply le_of_mul_le_mul_left _ hT
    nlinarith only [h, hdef]
  exact Real.le_sqrt_of_sq_le hsq

/-- An explicit sum defect gives a sharper contraction.
The lower radial bound supplies the factor `2 * R`.
The endpoint `δ = 0` is included. -/
theorem normalized_average_distance_of_sum_defect
    {t R δ B : ℝ}
    (a : Fin (sampleCount t + 2) → X)
    (comb : (Fin (sampleCount t + 2) → X) → X) (y : X)
    (hpair : (∑ v, coneInner (a v) y) ≤ coneInner (comb a) y)
    (hR : 0 ≤ R) (hδ : 0 ≤ δ)
    (hradial : R ≤ coneNorm (comb a))
    (hdefect : δ ≤ (∑ v, coneNorm (a v)) - coneNorm (comb a))
    (hsum : (∑ v, dist (a v) (slotWeight v • y) ^ 2 /
      (slotWeight v : ℝ)) ≤ B) :
    dist ((totalSlotWeight t)⁻¹ • comb a) y ≤
      Real.sqrt
        (((totalSlotWeight t : ℝ) * B - (2 * R + δ) * δ) /
          (totalSlotWeight t : ℝ) ^ 2) := by
  have hT := totalSlotWeight_pos t
  have hfactor :
      2 * R + δ ≤ (∑ v, coneNorm (a v)) + coneNorm (comb a) := by
    linarith
  have hproduct :
      (2 * R + δ) * δ ≤
        ((∑ v, coneNorm (a v)) + coneNorm (comb a)) *
          ((∑ v, coneNorm (a v)) - coneNorm (comb a)) :=
    mul_le_mul hfactor hdefect hδ (by linarith)
  have h := normalized_average_distance_sq a comb y hpair
  have hB := mul_le_mul_of_nonneg_left hsum hT.le
  apply Real.le_sqrt_of_sq_le
  apply (le_div_iff₀ (pow_pos hT 2)).2
  nlinarith only [h, hproduct, hB]

/-- A common slotwise error contracts to the same error after
normalization. The estimate permits zero error. -/
theorem normalized_average_distance_le {t ε : ℝ}
    (a : Fin (sampleCount t + 2) → X)
    (comb : (Fin (sampleCount t + 2) → X) → X) (y : X)
    (hε : 0 ≤ ε)
    (hpair : (∑ v, coneInner (a v) y) ≤ coneInner (comb a) y)
    (hradial : coneNorm (comb a) ≤ ∑ v, coneNorm (a v))
    (ha : ∀ v, dist (a v) (slotWeight v • y) ≤
      (slotWeight v : ℝ) * ε) :
    dist ((totalSlotWeight t)⁻¹ • comb a) y ≤ ε := by
  have hT := totalSlotWeight_pos t
  have hslot (v : Fin (sampleCount t + 2)) :
      dist (a v) (slotWeight v • y) ^ 2 / (slotWeight v : ℝ) ≤
        (slotWeight v : ℝ) * ε ^ 2 := by
    have hw := slotWeight_pos v
    have hd : 0 ≤ dist (a v) (slotWeight v • y) := dist_nonneg
    have hs := pow_le_pow_left₀ hd (ha v) 2
    apply (div_le_iff₀ hw).2
    nlinarith only [hs]
  have hsum :
      (∑ v, dist (a v) (slotWeight v • y) ^ 2 /
        (slotWeight v : ℝ)) ≤
        (totalSlotWeight t : ℝ) * ε ^ 2 := by
    calc
      (∑ v, dist (a v) (slotWeight v • y) ^ 2 /
          (slotWeight v : ℝ)) ≤
          ∑ v : Fin (sampleCount t + 2), (slotWeight v : ℝ) * ε ^ 2 :=
        Finset.sum_le_sum fun v _ => hslot v
      _ = _ := by
        rw [← Finset.sum_mul, sum_slotWeight_eq_totalSlotWeight]
  have hdiv :
      (∑ v, dist (a v) (slotWeight v • y) ^ 2 /
        (slotWeight v : ℝ)) / (totalSlotWeight t : ℝ) ≤ ε ^ 2 := by
    apply (div_le_iff₀ hT).2
    simpa only [mul_comm] using hsum
  calc
    dist ((totalSlotWeight t)⁻¹ • comb a) y ≤
        Real.sqrt ((∑ v, dist (a v) (slotWeight v • y) ^ 2 /
          (slotWeight v : ℝ)) / (totalSlotWeight t : ℝ)) :=
      normalized_average_distance a comb y hpair hradial
    _ ≤ Real.sqrt (ε ^ 2) := Real.sqrt_le_sqrt hdiv
    _ = ε := Real.sqrt_sq hε

end ConeEstimates

end RationalAbcReading.Lifts.NormalizedAverage
