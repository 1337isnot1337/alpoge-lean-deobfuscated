/- Reading edition
Bounds the errors in a supporting value and its coordinate slopes using a first order
approximation near a positive multiple of the reference point.
-/

import Mathlib

namespace ArithmeticCore.MilnorWood2.Normalization2.ScaledSupportEstimates

private lemma norm_single_eq_abs (i : Fin 3) (t : ℝ) : ‖(Pi.single i t : Fin 3 → ℝ)‖ = |t| := by
  rw [← Real.norm_eq_abs]
  exact Pi.norm_single (G := fun _ : Fin 3 => ℝ) t

private lemma norm_add_single_le (z : Fin 3 → ℝ) (i : Fin 3) (t : ℝ) :
    ‖z + Pi.single i t‖ ≤ ‖z‖ + |t| := by
  rw [← norm_single_eq_abs i t]
  exact norm_add_le z _

private lemma norm_sub_single_le (z : Fin 3 → ℝ) (i : Fin 3) (t : ℝ) :
    ‖z - Pi.single i t‖ ≤ ‖z‖ + |t| := by
  rw [← norm_single_eq_abs i t]
  exact norm_sub_le z _

private lemma map_single_eq_mul_basis2 (D : (Fin 3 → ℝ) →L[ℝ] ℝ) (i : Fin 3) (t : ℝ) :
    D (Pi.single i t) = t * D (Pi.single i 1) := by
  rw [← smul_eq_mul, ← map_smul]
  congr 1
  ext j
  by_cases hj : j = i
  · subst hj; simp
  · simp [hj]

theorem scaled_support_value_and_slope_bounds {n c : ℕ} {v : (Fin 3 → ℝ) → ℝ} {x : Fin 3 → ℝ} {D : (Fin 3 → ℝ) →L[ℝ] ℝ}
    {δ r l : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hr : 0 < r) (hl : 1 ≤ l) (hScale48 : 1 ≤ min r 1 / 2 * l * δ)
    (hRadiusLe15 : 2 * (1 + c) ≤ r * l)
    (hE : ∀ z : Fin 3 → ℝ, ‖z‖ ≤ r * l →
      |v (l • x + z) - l ^ (n + 1) * v x - l ^ n * D z| ≤ δ * l ^ n * ‖z‖)
    {y : Fin 3 → ℝ} (hy : ‖y - l • x‖ ≤ 1) {h h' b' : ℝ} {b : Fin 3 → ℝ}
    (h1 : v (y - Pi.single 0 l⁻¹) ≤ h') (h2 : ∀ t, h' + t * b' ≤ v (y + Pi.single 0 t))
    (h3 : h' + c * b' ≤ h) (h4 : ∀ i t, h + t * b i ≤ v (y + Pi.single 0 (c : ℝ) + Pi.single i t)) :
    l ^ n * (c * D (Pi.single 0 1) - (1 + c) * (‖D‖ + 4) * δ) ≤
        h - l ^ (n + 1) * v x - l ^ n * D (y - l • x) ∧
      h - l ^ (n + 1) * v x - l ^ n * D (y - l • x) ≤ l ^ n * (c * D (Pi.single 0 1) + (1 + c) * δ) ∧
      ∀ i, |b i - l ^ n * D (Pi.single i 1)| ≤ l ^ n * ((2 + c + (1 + c) * (‖D‖ + 4)) * δ) := by
  set τ := min r 1 / 2 with hTauDef2
  set e := y - l • x with heDef
  set G := ‖D‖ with hGEq2
  set L := l ^ n with hLDef
  set P := l ^ (n + 1) with hPEq
  set V := v x with hVDef
  have hc0 : (0 : ℝ) ≤ c := Nat.cast_nonneg c
  have hLPos : 0 < l := by linarith
  have hBigLPos : 0 < L := pow_pos hLPos n
  have hGNonneg : 0 ≤ G := norm_nonneg D
  have hTauPos : 0 < τ := by
    have : 0 < min r 1 := lt_min hr one_pos
    linarith
  have hTauLe : τ ≤ r / 2 := by
    have : min r 1 ≤ r := min_le_left r 1
    linarith
  have hτ1 : τ ≤ 1 / 2 := by
    have : min r 1 ≤ 1 := min_le_right r 1
    linarith
  set u := τ * l with huDef8
  have hu0 : 0 < u := mul_pos hTauPos hLPos
  have hUDelta : 1 ≤ u * δ := by rw [huDef8]; linarith
  have hu1 : 1 ≤ u := by nlinarith
  have hTwoLe : 2 ≤ r * l := by nlinarith
  have hULe : u ≤ r * l / 2 := by
    rw [huDef8]
    have := mul_le_mul_of_nonneg_right hTauLe hLPos.le
    linarith
  have hInvLPos : 0 < l⁻¹ := inv_pos.mpr hLPos
  have hInvLLeOne : l⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hl
  have hInvLLeDelta : l⁻¹ ≤ δ := by
    have h' : l⁻¹ ≤ τ * δ := by
      rw [inv_le_iff_one_le_mul₀ hLPos]
      nlinarith
    nlinarith
  have hbound : ∀ z, |D z| ≤ G * ‖z‖ := fun z => by
    simpa [Real.norm_eq_abs] using D.le_opNorm z
  have hgi : ∀ i, |D (Pi.single i 1)| ≤ G := fun i => by
    have := hbound (Pi.single i 1)
    rwa [norm_single_eq_abs, abs_one, mul_one] at this
  have hDeAbs : |D e| ≤ G := by
    have := hbound e
    nlinarith [norm_nonneg e]
  have hLower : ∀ z, ‖z‖ ≤ r * l → P * V + L * D z - δ * L * ‖z‖ ≤ v (l • x + z) := fun z hz => by
    have := (abs_le.mp (hE z hz)).1
    linarith
  have hUpper : ∀ z, ‖z‖ ≤ r * l → v (l • x + z) ≤ P * V + L * D z + δ * L * ‖z‖ := fun z hz => by
    have := (abs_le.mp (hE z hz)).2
    linarith
  have hy' : y = l • x + e := by rw [heDef]; abel
  set baseSlope := D (Pi.single 0 1) with hgZeroDef
  have hv1 : P * V + L * D e - L * (l⁻¹ * baseSlope) - 2 * δ * L ≤ v (y - Pi.single 0 l⁻¹) := by
    have hz : ‖e - Pi.single 0 l⁻¹‖ ≤ 2 := by
      have := norm_sub_single_le e 0 l⁻¹
      rw [abs_of_pos hInvLPos] at this
      linarith
    have := hLower (e - Pi.single 0 l⁻¹) (by linarith)
    rw [map_sub, map_single_eq_mul_basis2] at this
    have hShift31 : l • x + (e - Pi.single 0 l⁻¹) = y - Pi.single 0 l⁻¹ := by rw [hy']; abel
    rw [hShift31] at this
    have : δ * L * ‖e - Pi.single 0 l⁻¹‖ ≤ δ * L * 2 :=
      mul_le_mul_of_nonneg_left hz (by positivity)
    linarith
  have hShiftUpper : v (y + Pi.single 0 (-u)) ≤ P * V + L * D e - L * (u * baseSlope) + δ * L * (1 + u) := by
    have hz : ‖e + Pi.single 0 (-u)‖ ≤ 1 + u := by
      have := norm_add_single_le e 0 (-u)
      rw [abs_neg, abs_of_pos hu0] at this
      linarith
    have := hUpper (e + Pi.single 0 (-u)) (by linarith)
    rw [map_add, map_single_eq_mul_basis2] at this
    have hShift31 : l • x + (e + Pi.single 0 (-u)) = y + Pi.single 0 (-u) := by rw [hy']; abel
    rw [hShift31] at this
    have : δ * L * ‖e + Pi.single 0 (-u)‖ ≤ δ * L * (1 + u) :=
      mul_le_mul_of_nonneg_left hz (by positivity)
    nlinarith
  have hb' : L * (baseSlope - (G + 4) * δ) ≤ b' := by
    have h2' := h2 (-u)
    have key : u * (L * (baseSlope - (G + 4) * δ)) ≤ u * b' := by
      have hg0 : l⁻¹ * baseSlope ≤ G := by
        have h' : l⁻¹ * baseSlope ≤ l⁻¹ * |baseSlope| := mul_le_mul_of_nonneg_left (le_abs_self baseSlope) hInvLPos.le
        have h'' : l⁻¹ * |baseSlope| ≤ 1 * G := mul_le_mul hInvLLeOne (hgi 0) (abs_nonneg _) zero_le_one
        linarith
      have hCombine : L * (u * baseSlope) - L * (l⁻¹ * baseSlope) - δ * L * (3 + u) ≤ u * b' := by linarith
      have hLG3 : L * (G + 3) ≤ L * ((G + 3) * (u * δ)) := by
        apply mul_le_mul_of_nonneg_left _ hBigLPos.le
        exact le_mul_of_one_le_right (by linarith) hUDelta
      have hLGBound : L * (l⁻¹ * baseSlope) ≤ L * G := mul_le_mul_of_nonneg_left hg0 hBigLPos.le
      have hDeltaL : δ * L ≤ 1 * L := mul_le_mul_of_nonneg_right hδ1 hBigLPos.le
      linarith
    exact le_of_mul_le_mul_left key hu0
  have hMainLower : L * (c * baseSlope - (1 + c) * (G + 4) * δ) ≤ h - P * V - L * D e := by
    have hg0 : l⁻¹ * baseSlope ≤ G * δ := by
      have := hgi 0
      have : l⁻¹ * baseSlope ≤ l⁻¹ * |baseSlope| := mul_le_mul_of_nonneg_left (le_abs_self baseSlope) hInvLPos.le
      have : l⁻¹ * |baseSlope| ≤ δ * G := mul_le_mul hInvLLeDelta (hgi 0) (abs_nonneg _) hδ.le
      linarith
    have hcb : c * (L * (baseSlope - (G + 4) * δ)) ≤ c * b' := mul_le_mul_of_nonneg_left hb' hc0
    have : L * (l⁻¹ * baseSlope) ≤ L * (G * δ) := mul_le_mul_of_nonneg_left hg0 hBigLPos.le
    have : 0 ≤ δ * L := by positivity
    linarith
  refine ⟨hMainLower, ?_, ?_⟩
  ·
    have hZero := h4 0 0
    rw [Pi.single_zero, add_zero, zero_mul, add_zero] at hZero
    have hz : ‖e + Pi.single 0 (c : ℝ)‖ ≤ 1 + c := by
      have := norm_add_single_le e 0 (c : ℝ)
      rw [abs_of_nonneg hc0] at this
      linarith
    have := hUpper (e + Pi.single 0 (c : ℝ)) (by linarith)
    rw [map_add, map_single_eq_mul_basis2] at this
    have hShift31 : l • x + (e + Pi.single 0 (c : ℝ)) = y + Pi.single 0 (c : ℝ) := by rw [hy']; abel
    rw [hShift31] at this
    have : δ * L * ‖e + Pi.single 0 (c : ℝ)‖ ≤ δ * L * (1 + c) :=
      mul_le_mul_of_nonneg_left hz (by positivity)
    linarith
  ·
    intro i
    set gi := D (Pi.single i 1) with hgiDef
    set C1 := (1 + c) * (G + 4) with hCEq10
    have hCEq10 : 0 ≤ C1 := by positivity
    have hValid : ∀ s : ℝ, |s| = u →
        v (y + Pi.single 0 (c : ℝ) + Pi.single i s) ≤ P * V + L * D e + L * (c * baseSlope) + L * (s * gi)
          + δ * L * (1 + c + u) := by
      intro s hs
      have hz : ‖e + Pi.single 0 (c : ℝ) + Pi.single i s‖ ≤ 1 + c + u := by
        have hShift := norm_add_single_le (e + Pi.single 0 (c : ℝ)) i s
        have h2' := norm_add_single_le e 0 (c : ℝ)
        rw [abs_of_nonneg hc0] at h2'
        rw [hs] at hShift
        linarith
      have := hUpper (e + Pi.single 0 (c : ℝ) + Pi.single i s) (by linarith)
      rw [map_add, map_add, map_single_eq_mul_basis2 D 0, map_single_eq_mul_basis2 D i] at this
      have hShift31 : l • x + (e + Pi.single 0 (c : ℝ) + Pi.single i s) =
          y + Pi.single 0 (c : ℝ) + Pi.single i s := by rw [hy']; abel
      rw [hShift31] at this
      have : δ * L * ‖e + Pi.single 0 (c : ℝ) + Pi.single i s‖ ≤ δ * L * (1 + c + u) :=
        mul_le_mul_of_nonneg_left hz (by positivity)
      linarith
    have hValidPos := hValid u (abs_of_pos hu0)
    have hValidNeg := hValid (-u) (by rw [abs_neg, abs_of_pos hu0])
    have huPosCase := h4 i u
    have hNegShift := h4 i (-u)
    have hUBound : u * (b i - L * gi) ≤ L * δ * (1 + c + C1 + u) := by linarith
    have hdn : -(L * δ * (1 + c + C1 + u)) ≤ u * (b i - L * gi) := by linarith
    have hfin : L * δ * (1 + c + C1 + u) ≤ u * (L * ((2 + c + C1) * δ)) := by
      have h' : (1 + c + C1) * 1 ≤ (1 + c + C1) * u := mul_le_mul_of_nonneg_left hu1 (by positivity)
      have hLDeltaNonneg : 0 ≤ L * δ := by positivity
      have := mul_le_mul_of_nonneg_left h' hLDeltaNonneg
      linarith
    rw [abs_le]
    constructor
    · have : u * (-(L * ((2 + c + C1) * δ))) ≤ u * (b i - L * gi) := by linarith
      exact le_of_mul_le_mul_left this hu0
    · exact le_of_mul_le_mul_left (by linarith) hu0

end ArithmeticCore.MilnorWood2.Normalization2.ScaledSupportEstimates
