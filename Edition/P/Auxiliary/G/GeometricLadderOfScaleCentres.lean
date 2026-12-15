/- Reading edition
Builds a finite geometric ladder of scale centres with ratio near one, proving
monotonicity, interval containment, cardinality bounds and that weighted sums approximate
(1−θ)L and (1−θ²)L²/2.
-/

module

public import P.PrimeCoordinates.W.WindowEnergyAndThreePointSplit

@[expose] public section

open scoped BigOperators
noncomputable section

namespace AuxiliaryTheory.EffectiveMixedShimuraModelForm.ScaleAssembly

theorem geometric_sum_log_bounds {a ρ : ℝ} (ha : 0 ≤ a) (hρ : 0 < ρ) (K : ℕ) :
    ∑ k ∈ Finset.range K, a * ρ ^ k * Real.log ρ ≤ a * ρ ^ K - a ∧
      a * ρ ^ K - a ≤ ρ * ∑ k ∈ Finset.range K, a * ρ ^ k * Real.log ρ := by
  have hl : Real.log ρ ≤ ρ - 1 := Real.log_le_sub_one_of_pos hρ
  have hu : ρ - 1 ≤ ρ * Real.log ρ := by
    linarith [mul_le_mul_of_nonneg_left (Real.one_sub_inv_le_log_of_pos hρ) hρ.le, mul_inv_cancel₀ hρ.ne']
  induction K with
  | zero => simp
  | succ n ih =>
    have hp : 0 ≤ a * ρ ^ n := mul_nonneg ha (pow_nonneg hρ.le n)
    simp only [Finset.sum_range_succ, show a * ρ ^ (n + 1) = a * ρ ^ n * ρ by ring]
    exact ⟨by linarith [ih.1, mul_le_mul_of_nonneg_left hl hp], by linarith [ih.2, mul_le_mul_of_nonneg_left hu hp]⟩

def ratio_const_of_sq_eq (η : ℝ) : ℝ := (1 + η / 2) / (1 - η / 4)
def count2 (θ η : ℝ) : ℕ := ⌊Real.log θ⁻¹ / PrimeCoordinates.dyadicScale η⌋₊
def gridPoint2 (θ η L : ℝ) (k : ℕ) : ℝ := θ * L * ratio_const_of_sq_eq η ^ k / (1 - η / 4)
def geometricGrid (θ η L : ℝ) : Finset ℝ := (Finset.range (count2 θ η)).image (gridPoint2 θ η L)

variable {θ η L : ℝ}

theorem ratio_bounds (hη : 0 < η) (eta_le_one_div_fifty : η < 1 / 4) : 1 < ratio_const_of_sq_eq η ∧ ratio_const_of_sq_eq η ≤ 1 + η ∧ η / 2 ≤ PrimeCoordinates.dyadicScale η := by
  have hd : 0 < 1 - η / 4 := by linarith
  have r₁ : 1 < ratio_const_of_sq_eq η := by rw [ratio_const_of_sq_eq, lt_div_iff₀ hd]; linarith
  have r₃ : (ratio_const_of_sq_eq η)⁻¹ ≤ 1 - η / 2 := by rw [ratio_const_of_sq_eq, inv_div, div_le_iff₀ (by linarith)]; nlinarith
  exact ⟨r₁, by rw [ratio_const_of_sq_eq, div_le_iff₀ hd]; nlinarith, (show η / 2 ≤ 1 - (ratio_const_of_sq_eq η)⁻¹ by linarith).trans (Real.one_sub_inv_le_log_of_pos (by linarith : 0 < ratio_const_of_sq_eq η))⟩

theorem lo_centre (eta_le_one_div_fifty : η < 1 / 4) (k : ℕ) : PrimeCoordinates.lo η (gridPoint2 θ η L k) = θ * L * ratio_const_of_sq_eq η ^ k := by
  unfold PrimeCoordinates.lo gridPoint2; exact div_mul_cancel₀ _ (ne_of_gt (by linarith))

theorem upper_centre (k : ℕ) : PrimeCoordinates.upperWindow η (gridPoint2 θ η L k) = θ * L * ratio_const_of_sq_eq η ^ (k + 1) := by
  rw [PrimeCoordinates.upperWindow, gridPoint2, pow_succ]
  generalize ratio_const_of_sq_eq η ^ k = p; rw [ratio_const_of_sq_eq]; ring

theorem centre_strict_mono (h0 : 1 / 2 ≤ θ) (hη : 0 < η) (eta_le_one_div_fifty : η < 1 / 4) (hL : 0 < L) :
    StrictMono (gridPoint2 θ η L) := by
  intro a b hab
  unfold gridPoint2
  exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left (pow_lt_pow_right₀ (ratio_bounds hη eta_le_one_div_fifty).1 hab)
    (mul_pos (by linarith) hL)) (by linarith)

theorem count_bounds (h0 : 1 / 2 ≤ θ) (h1 : θ < 1) (hη : 0 < η) (eta_le_one_div_fifty : η < 1 / 4) :
    θ * ratio_const_of_sq_eq η ^ count2 θ η ≤ 1 ∧ 1 - η ≤ θ * ratio_const_of_sq_eq η ^ count2 θ η ∧ (count2 θ η : ℝ) ≤ 2 / η := by
  obtain ⟨r₁, r₂, hw₂⟩ := ratio_bounds hη eta_le_one_div_fifty
  have hθ : 0 < θ := by linarith
  have hρ : 0 < ratio_const_of_sq_eq η := by linarith
  have wpos : 0 < PrimeCoordinates.dyadicScale η := by linarith
  have inv : Real.log θ⁻¹ = -Real.log θ := Real.log_inv θ
  have two : θ⁻¹ ≤ 2 := by rw [inv_eq_one_div, div_le_iff₀ hθ]; linarith
  have fl : (count2 θ η : ℝ) * PrimeCoordinates.dyadicScale η ≤ Real.log θ⁻¹ := (le_div_iff₀ wpos).1 (Nat.floor_le (div_nonneg (by rw [inv]; linarith [Real.log_neg hθ h1]) wpos.le))
  have hLogInvLtNextScale : Real.log θ⁻¹ < ((count2 θ η : ℝ) + 1) * PrimeCoordinates.dyadicScale η := (div_lt_iff₀ wpos).1 (Nat.lt_floor_add_one _)
  have hLogScaledTheta : ∀ k : ℕ, Real.log (θ * ratio_const_of_sq_eq η ^ k) = Real.log θ + k * PrimeCoordinates.dyadicScale η := fun k => by rw [show PrimeCoordinates.dyadicScale η = Real.log (ratio_const_of_sq_eq η) from rfl, Real.log_mul hθ.ne' (pow_pos hρ k).ne', Real.log_pow]
  have hpos : 0 < θ * ratio_const_of_sq_eq η ^ count2 θ η := by positivity
  refine ⟨?_, ?_, ?_⟩
  · have h := (Real.log_le_iff_le_exp hpos).1 (show Real.log (θ * ratio_const_of_sq_eq η ^ count2 θ η) ≤ 0 by rw [hLogScaledTheta]; linarith)
    rwa [Real.exp_zero] at h
  · have h : 0 < Real.log (θ * ratio_const_of_sq_eq η ^ (count2 θ η + 1)) := by rw [hLogScaledTheta]; push_cast; linarith
    have h' := (Real.lt_log_iff_exp_lt (by positivity)).1 h
    rw [Real.exp_zero, pow_succ, ← mul_assoc] at h'
    have e : 1 < θ * ratio_const_of_sq_eq η ^ count2 θ η * (1 + η) := by linarith [mul_le_mul_of_nonneg_left r₂ hpos.le]
    nlinarith [mul_pos (sub_pos.2 e) (show (0 : ℝ) < 1 - η by linarith), mul_nonneg hpos.le (sq_nonneg η)]
  · rw [le_div_iff₀ hη]
    linarith [mul_le_mul_of_nonneg_left hw₂ (Nat.cast_nonneg (α := ℝ) (count2 θ η)), Real.log_le_sub_one_of_pos (inv_pos.2 hθ)]

variable (h0 : 1 / 2 ≤ θ) (h1 : θ < 1) (hη : 0 < η) (eta_le_one_div_fifty : η < 1 / 4) (hL : 0 < L)
include h0 h1 hη eta_le_one_div_fifty hL

theorem mem_scales_bounds : ∀ l ∈ geometricGrid θ η L, L / 2 ≤ l ∧ PrimeCoordinates.upperWindow η l ≤ L := by
  intro l hl
  obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hl
  obtain ⟨r₁, -, -⟩ := ratio_bounds hη eta_le_one_div_fifty
  have hThetaLPos : 0 < θ * L := mul_pos (by linarith) hL
  have mono : ratio_const_of_sq_eq η ^ (k + 1) ≤ ratio_const_of_sq_eq η ^ count2 θ η := pow_le_pow_right₀ r₁.le (Finset.mem_range.1 hk)
  refine ⟨?_, ?_⟩
  · rw [gridPoint2, le_div_iff₀ (by linarith)]
    nlinarith [le_mul_of_one_le_right hThetaLPos.le (one_le_pow₀ r₁.le (n := k)), mul_le_mul_of_nonneg_right h0 hL.le, mul_pos hL hη]
  · rw [upper_centre]
    nlinarith [mul_le_mul_of_nonneg_left mono hThetaLPos.le, mul_le_mul_of_nonneg_left (count_bounds h0 h1 hη eta_le_one_div_fifty).1 hL.le]

omit h1 in
theorem scales_separated : ∀ l ∈ geometricGrid θ η L, ∀ l' ∈ geometricGrid θ η L, l < l' → PrimeCoordinates.upperWindow η l ≤ PrimeCoordinates.lo η l' := by
  intro l hl l' hl' hlt
  obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hl
  obtain ⟨k', -, rfl⟩ := Finset.mem_image.1 hl'
  have step : ratio_const_of_sq_eq η ^ (k + 1) ≤ ratio_const_of_sq_eq η ^ k' :=
    pow_le_pow_right₀ (ratio_bounds hη eta_le_one_div_fifty).1.le ((centre_strict_mono h0 hη eta_le_one_div_fifty hL).lt_iff_lt.1 hlt)
  rw [upper_centre, lo_centre eta_le_one_div_fifty]
  exact mul_le_mul_of_nonneg_left step (mul_pos (by linarith) hL).le

omit hL in
theorem scales_card_le : ((geometricGrid θ η L).card : ℝ) ≤ 2 / η := by
  have hc : (geometricGrid θ η L).card ≤ count2 θ η := Finset.card_image_le.trans (Finset.card_range _).le
  exact le_trans (by exact_mod_cast hc) (count_bounds h0 h1 hη eta_le_one_div_fifty).2.2

omit h1 in
theorem sum_scales_lo_eq (f : ℝ → ℝ) :
    ∑ l ∈ geometricGrid θ η L, f (PrimeCoordinates.lo η l) = ∑ k ∈ Finset.range (count2 θ η), f (θ * L * ratio_const_of_sq_eq η ^ k) := by
  unfold geometricGrid
  rw [Finset.sum_image (Set.injOn_of_injective (centre_strict_mono h0 hη eta_le_one_div_fifty hL).injective)]
  exact Finset.sum_congr rfl fun k _ => by rw [lo_centre eta_le_one_div_fifty]

theorem linear_scale_sum_approx : |∑ l ∈ geometricGrid θ η L, PrimeCoordinates.lo η l * PrimeCoordinates.dyadicScale η - (1 - θ) * L| ≤ 3 * η * L := by
  obtain ⟨r₁, r₂, -⟩ := ratio_bounds hη eta_le_one_div_fifty
  obtain ⟨u₁, secondVolume, -⟩ := count_bounds h0 h1 hη eta_le_one_div_fifty
  have hThetaLPos : 0 ≤ θ * L := (mul_pos (by linarith) hL).le
  rw [sum_scales_lo_eq h0 hη eta_le_one_div_fifty hL (· * PrimeCoordinates.dyadicScale η)]
  change |∑ k ∈ Finset.range (count2 θ η), θ * L * ratio_const_of_sq_eq η ^ k * Real.log (ratio_const_of_sq_eq η) - (1 - θ) * L| ≤ 3 * η * L
  obtain ⟨g₁, g₂⟩ := geometric_sum_log_bounds hThetaLPos (by linarith : 0 < ratio_const_of_sq_eq η) (count2 θ η)
  set S := ∑ k ∈ Finset.range (count2 θ η), θ * L * ratio_const_of_sq_eq η ^ k * Real.log (ratio_const_of_sq_eq η)
  have S₀ : 0 ≤ S := Finset.sum_nonneg fun k _ => mul_nonneg (mul_nonneg hThetaLPos (pow_nonneg (by linarith) k)) (Real.log_nonneg r₁.le)
  have a₄ : η * S ≤ η * L := mul_le_mul_of_nonneg_left (by linarith [mul_le_mul_of_nonneg_right u₁ hL.le]) hη.le
  rw [abs_le]
  constructor <;> linarith [mul_pos hη hL, mul_le_mul_of_nonneg_right u₁ hL.le, mul_le_mul_of_nonneg_right secondVolume hL.le, mul_le_mul_of_nonneg_right r₂ S₀]

theorem quadratic_scale_sum_approx :
    |∑ l ∈ geometricGrid θ η L, PrimeCoordinates.lo η l ^ 2 * PrimeCoordinates.dyadicScale η - (1 - θ ^ 2) / 2 * L ^ 2| ≤ 3 * η * L ^ 2 := by
  obtain ⟨r₁, r₂, w⟩ := ratio_bounds hη eta_le_one_div_fifty
  obtain ⟨u₁, secondVolume, -⟩ := count_bounds h0 h1 hη eta_le_one_div_fifty
  rw [sum_scales_lo_eq h0 hη eta_le_one_div_fifty hL (· ^ 2 * PrimeCoordinates.dyadicScale η)]
  obtain ⟨g₁, g₂⟩ := geometric_sum_log_bounds (sq_nonneg (θ * L)) (pow_pos (by linarith : 0 < ratio_const_of_sq_eq η) 2) (count2 θ η)
  have two : ∑ k ∈ Finset.range (count2 θ η), (θ * L) ^ 2 * (ratio_const_of_sq_eq η ^ 2) ^ k * Real.log (ratio_const_of_sq_eq η ^ 2) =
      2 * ∑ k ∈ Finset.range (count2 θ η), (θ * L * ratio_const_of_sq_eq η ^ k) ^ 2 * PrimeCoordinates.dyadicScale η := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Real.log_pow, show PrimeCoordinates.dyadicScale η = Real.log (ratio_const_of_sq_eq η) from rfl, ← pow_mul, mul_comm 2 k, pow_mul]
    push_cast; ring
  have e : (θ * L) ^ 2 * (ratio_const_of_sq_eq η ^ 2) ^ count2 θ η = (θ * ratio_const_of_sq_eq η ^ count2 θ η) ^ 2 * L ^ 2 := by rw [← pow_mul, mul_comm 2 (count2 θ η), pow_mul]; ring
  rw [two, e] at g₁ g₂
  set T := ∑ k ∈ Finset.range (count2 θ η), (θ * L * ratio_const_of_sq_eq η ^ k) ^ 2 * PrimeCoordinates.dyadicScale η
  set u := θ * ratio_const_of_sq_eq η ^ count2 θ η
  have T₀ : 0 ≤ T := Finset.sum_nonneg fun k _ => mul_nonneg (sq_nonneg _) (by linarith)
  have q₁ : u ^ 2 ≤ 1 := by nlinarith
  have q₂ : 1 - 2 * η ≤ u ^ 2 := by nlinarith [mul_self_le_mul_self (by linarith : (0 : ℝ) ≤ 1 - η) secondVolume]
  have q₃ : ratio_const_of_sq_eq η ^ 2 ≤ 1 + 3 * η := by nlinarith [mul_le_mul r₂ r₂ (by linarith : (0 : ℝ) ≤ ratio_const_of_sq_eq η) (by linarith)]
  have T₁ : T ≤ L ^ 2 / 2 := by linarith [sq_nonneg (θ * L), mul_le_mul_of_nonneg_right q₁ (sq_nonneg L)]
  rw [abs_le]
  constructor <;> linarith [sq_nonneg (θ * L), mul_pos hη (pow_pos hL 2), mul_le_mul_of_nonneg_left T₁ hη.le, mul_le_mul_of_nonneg_right q₁ (sq_nonneg L),
    mul_le_mul_of_nonneg_right q₂ (sq_nonneg L), mul_le_mul_of_nonneg_right q₃ (by linarith : (0 : ℝ) ≤ 2 * T)]

end AuxiliaryTheory.EffectiveMixedShimuraModelForm.ScaleAssembly
