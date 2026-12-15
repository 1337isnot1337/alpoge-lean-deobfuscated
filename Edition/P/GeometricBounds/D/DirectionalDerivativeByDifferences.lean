/- Reading edition
Combines homogeneous first order estimates with forward difference bounds to compare
directional derivatives along k and k − q through a binomial limit.
-/

import P.GeometricBounds.V.VolumeEstimatesAndPositivityAssembly
import P.GeometricBounds.H.HomogeneousFirstOrderApproximation
import P.GeometricBounds.B.BinomialLeadingCoefficientLimit
import P.GeometricBounds.S.ScaledCoordinateSupportEstimates

namespace ArithmeticCore.MilnorWood2.Normalization2

open Filter Topology
open HomogeneousApproximation BinomialLimit ScaledSupportEstimates

private theorem map_single_eq_mul_basis (D : (Fin 3 → ℝ) →L[ℝ] ℝ) (i : Fin 3) (t : ℝ) :
    D (Pi.single i t) = t * D (Pi.single i 1) := by
  rw [← smul_eq_mul, ← map_smul]
  congr 1
  ext j
  by_cases hj : j = i
  · subst hj; simp
  · simp [hj]

private theorem scaled_shift_value_upper_bound {n c : ℕ} {v : (Fin 3 → ℝ) → ℝ} {x k q e y : Fin 3 → ℝ}
    {D : (Fin 3 → ℝ) →L[ℝ] ℝ} {δ r l Q : ℝ}
    (hE : ∀ l' > (0 : ℝ), ∀ z : Fin 3 → ℝ, ‖z‖ ≤ r * l' →
      |v (l' • x + z) - l' ^ (n + 1) * v x - l' ^ n * D z| ≤ δ * l' ^ n * ‖z‖)
    (hδ : 0 < δ) (hl : 0 < l) (he : ‖e‖ ≤ 1) (hQ : ‖k‖ + ‖q‖ ≤ Q) (hRadiusLe15 : 1 + c + Q ≤ r * l)
    (hyEq2 : y = l • x + e) {m : ℕ} (hm : 1 ≤ m) :
    v (k + (m : ℝ) • (y + Pi.single 0 (c : ℝ)) - q) ≤
      (m : ℝ) ^ n * m * (l * l ^ n * v x) + (m : ℝ) ^ n * l ^ n * ((m : ℝ) *
        (D e + c * D (Pi.single 0 1)) + (D k - D q)) +
      δ * ((m : ℝ) ^ n * l ^ n) * ((m : ℝ) * (1 + c + Q)) := by
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (0 : ℝ) < m := by linarith
  have hQNonneg : 0 ≤ Q := (by positivity : (0 : ℝ) ≤ ‖k‖ + ‖q‖).trans hQ
  have hc0 : (0 : ℝ) ≤ c := Nat.cast_nonneg c
  have h1 : ‖e + Pi.single 0 (c : ℝ)‖ ≤ 1 + c := by
    calc _ ≤ ‖e‖ + ‖(Pi.single 0 (c : ℝ) : Fin 3 → ℝ)‖ := norm_add_le _ _
      _ ≤ 1 + c := by rw [Pi.norm_single, Real.norm_eq_abs, abs_of_nonneg hc0]; linarith
  have hz : ‖(m : ℝ) • (e + Pi.single 0 (c : ℝ)) + (k - q)‖ ≤ (m : ℝ) * (1 + c + Q) := by
    calc _ ≤ ‖(m : ℝ) • (e + Pi.single 0 (c : ℝ))‖ + ‖k - q‖ := norm_add_le _ _
      _ ≤ (m : ℝ) * (1 + c) + Q * 1 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hm0]
        have := mul_le_mul_of_nonneg_left h1 hm0.le
        linarith [norm_sub_le k q]
      _ ≤ (m : ℝ) * (1 + c) + Q * m := by gcongr
      _ = (m : ℝ) * (1 + c + Q) := by ring
  have hzr : ‖(m : ℝ) • (e + Pi.single 0 (c : ℝ)) + (k - q)‖ ≤ r * (m * l) := by
    refine hz.trans ?_
    calc (m : ℝ) * (1 + c + Q) ≤ m * (r * l) := mul_le_mul_of_nonneg_left hRadiusLe15 hm0.le
      _ = r * (m * l) := by ring
  have h2 := (abs_le.1 (hE (m * l) (mul_pos hm0 hl) _ hzr)).2
  rw [show ((m : ℝ) * l) • x + ((m : ℝ) • (e + Pi.single 0 (c : ℝ)) + (k - q)) =
      k + (m : ℝ) • (y + Pi.single 0 (c : ℝ)) - q by subst hyEq2; simp only [mul_smul, smul_add]; abel] at h2
  simp only [map_add, map_sub, map_smul, smul_eq_mul, map_single_eq_mul_basis D 0 (c : ℝ)] at h2
  rw [mul_pow, mul_pow, pow_succ, pow_succ] at h2
  have h3 : δ * ((m : ℝ) ^ n * l ^ n) * ‖(m : ℝ) • (e + Pi.single 0 (c : ℝ)) + (k - q)‖ ≤
      δ * ((m : ℝ) ^ n * l ^ n) * ((m : ℝ) * (1 + c + Q)) :=
    mul_le_mul_of_nonneg_left hz (by positivity)
  linarith

private theorem positive_after_inverse_shift {n : ℕ} {v : (Fin 3 → ℝ) → ℝ} {x e y : Fin 3 → ℝ}
    {D : (Fin 3 → ℝ) →L[ℝ] ℝ} {δ r l : ℝ}
    (hTaylorBound2 : ∀ z : Fin 3 → ℝ, ‖z‖ ≤ r * l →
      |v (l • x + z) - l ^ (n + 1) * v x - l ^ n * D z| ≤ δ * l ^ n * ‖z‖)
    (hδ1 : δ ≤ 1) (hOneLeL11 : 1 ≤ l) (hRadiusLe15 : 2 ≤ r * l) (he : ‖e‖ ≤ 1) (hyEq2 : y = l • x + e)
    (hScaledGt : 2 * ‖D‖ + 2 < l * v x) :
    0 < v (y - Pi.single 0 l⁻¹) := by
  have hLPos20 : 0 < l := by linarith
  have hz : ‖e - Pi.single 0 l⁻¹‖ ≤ 2 := by
    calc _ ≤ ‖e‖ + ‖(Pi.single 0 l⁻¹ : Fin 3 → ℝ)‖ := norm_sub_le _ _
      _ ≤ 1 + 1 := by
        rw [Pi.norm_single, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hLPos20)]
        have : l⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hOneLeL11
        linarith
      _ = 2 := by norm_num
  have h1 := (abs_le.1 (hTaylorBound2 _ (hz.trans hRadiusLe15))).1
  rw [show l • x + (e - Pi.single 0 l⁻¹) = y - Pi.single 0 l⁻¹ by rw [hyEq2]; abel, pow_succ] at h1
  have h2 : |D (e - Pi.single 0 l⁻¹)| ≤ ‖D‖ * ‖e - Pi.single 0 l⁻¹‖ := by
    have h := D.le_opNorm (e - Pi.single 0 l⁻¹)
    rwa [Real.norm_eq_abs] at h
  have h3 : 0 ≤ ‖e - Pi.single 0 l⁻¹‖ := norm_nonneg _
  have hL : 0 < l ^ n := pow_pos hLPos20 n
  have hG : 0 ≤ ‖D‖ := norm_nonneg D
  have p1 : 0 ≤ l ^ n * (D (e - Pi.single 0 l⁻¹) + ‖D‖ * ‖e - Pi.single 0 l⁻¹‖) :=
    mul_nonneg hL.le (by linarith [neg_abs_le (D (e - Pi.single 0 l⁻¹))])
  have p2 : δ * ‖e - Pi.single 0 l⁻¹‖ ≤ 1 * 2 := by
    rcases le_or_gt 0 δ with hδ | hδ
    · exact mul_le_mul hδ1 hz h3 zero_le_one
    · have := mul_nonpos_iff.2 (Or.inr ⟨hδ.le, h3⟩); linarith
  have hScaledNonneg : 0 ≤ l ^ n * (2 - δ * ‖e - Pi.single 0 l⁻¹‖) := mul_nonneg hL.le (by linarith)
  have hNormNonneg : 0 ≤ l ^ n * ‖D‖ * (2 - ‖e - Pi.single 0 l⁻¹‖) := mul_nonneg (by positivity) (by linarith)
  have hGapPos : 0 < l ^ n * (l * v x - 2 * ‖D‖ - 2) := mul_pos hL (by linarith)
  linarith

private theorem scaled_remainder_abs_bound {n c m : ℕ} (hm1 : 1 ≤ m) (hmn : m ≤ n)
    {F R V l L errorTerm23 gradValue derivAtK derivAtQ h A approxValue2 δ G Q C1 combinedConst2 : ℝ}
    (hδ1 : δ ≤ 1) (hOneLeL12 : 1 ≤ L) (hGNonneg : 0 ≤ G) (hQNonneg : 0 ≤ Q) (hCNonneg10 : 0 ≤ C1) (hConstantNonneg3 : 0 ≤ combinedConst2)
    (hStepEst : F * R ≤ (m : ℝ) ^ n * m * (l * L * V) + (m : ℝ) ^ n * L * ((m : ℝ) * (errorTerm23 + c * gradValue) + (derivAtK - derivAtQ)) +
      δ * ((m : ℝ) ^ n * L) * ((m : ℝ) * (1 + c + Q)) + δ)
    (hUpperEst3 : (m : ℝ) ^ (n + 1) * h - A * m ^ n * approxValue2 ≤ F * R)
    (hlo : L * (c * gradValue - C1 * δ) ≤ h - l * L * V - L * errorTerm23)
    (hApproxErr2 : |approxValue2 - L * gradValue| ≤ L * (combinedConst2 * δ)) (hg0 : |gradValue| ≤ G) (hDiffLe4 : derivAtK - derivAtQ ≤ G * Q) :
    |F * R - (m : ℝ) ^ (n + 1) * h| ≤ L * ((n : ℝ) ^ n * |A| * (G + combinedConst2) + n ^ n * G * Q + n ^ (n + 1) * C1 +
      n ^ (n + 1) * (1 + c + Q) + 1) := by
  have hOneLeM : (1 : ℝ) ≤ m := by exact_mod_cast hm1
  have hmn' : (m : ℝ) ≤ n := by exact_mod_cast hmn
  have hc0 : (0 : ℝ) ≤ c := Nat.cast_nonneg c
  have hP0 : 0 ≤ (m : ℝ) ^ n := by positivity
  have hP : (m : ℝ) ^ n ≤ (n : ℝ) ^ n := pow_le_pow_left₀ (by linarith) hmn' n
  have hPmNonneg : (m : ℝ) ^ n * m ≤ (n : ℝ) ^ n * n := mul_le_mul hP hmn' (by linarith) (by positivity)
  rw [pow_succ] at hUpperEst3
  rw [pow_succ (m : ℝ), pow_succ (n : ℝ), abs_le]
  constructor
  · have v2 : |approxValue2| ≤ L * (G + combinedConst2) := by
      have h1 : |L * gradValue| ≤ L * G := by
        rw [abs_mul, abs_of_nonneg (by linarith : (0 : ℝ) ≤ L)]
        exact mul_le_mul_of_nonneg_left hg0 (by linarith)
      have h2 : L * (combinedConst2 * δ) ≤ L * combinedConst2 := mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hConstantNonneg3 hδ1) (by linarith)
      have h3 := abs_sub_abs_le_abs_sub approxValue2 (L * gradValue)
      linarith
    have v1 : |A * (m : ℝ) ^ n * approxValue2| = |A| * (m : ℝ) ^ n * |approxValue2| := by
      rw [abs_mul, abs_mul, abs_of_nonneg hP0]
    have v3 : |A| * (m : ℝ) ^ n * |approxValue2| ≤ |A| * (n : ℝ) ^ n * (L * (G + combinedConst2)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hP (abs_nonneg A)) v2 (abs_nonneg _) (by positivity)
    have hLeAbs := le_abs_self (A * (m : ℝ) ^ n * approxValue2)
    have hLGQNonneg : 0 ≤ L * ((n : ℝ) ^ n * G * Q) := by positivity
    have v6 : 0 ≤ L * ((n : ℝ) ^ n * n * C1) := by positivity
    have hLCQNonneg : 0 ≤ L * ((n : ℝ) ^ n * n * (1 + c + Q)) := by positivity
    linarith
  · have u1 : 0 ≤ (m : ℝ) ^ n * m * (h - l * L * V - L * errorTerm23 - L * (c * gradValue - C1 * δ)) :=
      mul_nonneg (by positivity) (by linarith)
    have hMGapNonneg : 0 ≤ (m : ℝ) ^ n * L * (G * Q - (derivAtK - derivAtQ)) := mul_nonneg (by positivity) (by linarith)
    have hPowDiffNonneg : 0 ≤ ((n : ℝ) ^ n - (m : ℝ) ^ n) * L * G * Q :=
      mul_nonneg (mul_nonneg (mul_nonneg (by linarith) (by linarith)) hGNonneg) hQNonneg
    have u4 : 0 ≤ (m : ℝ) ^ n * m * L * C1 * (1 - δ) := mul_nonneg (by positivity) (by linarith)
    have hPowMulDiffNonneg : 0 ≤ ((n : ℝ) ^ n * n - (m : ℝ) ^ n * m) * L * C1 :=
      mul_nonneg (mul_nonneg (by linarith) (by linarith)) hCNonneg10
    have hDeltaTermNonneg : 0 ≤ (1 - δ) * ((m : ℝ) ^ n * m) * L * (1 + c + Q) := mul_nonneg (by positivity) (by positivity)
    have hPowMulCQNonneg : 0 ≤ ((n : ℝ) ^ n * n - (m : ℝ) ^ n * m) * L * (1 + c + Q) :=
      mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by positivity)
    have hAbsTermNonneg : 0 ≤ L * ((n : ℝ) ^ n * |A| * (G + combinedConst2)) := by positivity
    linarith

private theorem combine_derivative_error_bounds {n : ℕ} {baseFactor F weightFactor2 S scaleFactor25 Pm L K' A' dotValue derivAtK derivAtQ δ h targetValue2 l V errorTerm23 gradValue c C1 combinedConst2 Q : ℝ}
    (hF : F = (n + 1) * baseFactor) (hFn : 0 < baseFactor) (hWeightNonneg19 : 0 ≤ weightFactor2) (hOneLeL12 : 1 ≤ L) (hδ : 0 < δ) (hPmNonneg : 0 ≤ Pm)
    (hMp : 0 ≤ scaleFactor25) (hA' : A' = L * K' / F)
    (hStepBound29 : weightFactor2 * ((dotValue / (n + 1) - δ) / 2) - 2 ^ n * A' * S ≤ targetValue2 - Pm * scaleFactor25 * h / F)
    (hR1 : F * targetValue2 ≤ Pm * scaleFactor25 * (l * L * V) + Pm * L * (scaleFactor25 * (errorTerm23 + c * gradValue) + (derivAtK - derivAtQ)) +
      δ * (Pm * L) * (scaleFactor25 * (1 + c + Q)) + δ)
    (hlo : L * (c * gradValue - C1 * δ) ≤ h - l * L * V - L * errorTerm23)
    (hDotLower : L * derivAtK - L * (3 * Q * combinedConst2 * δ) ≤ dotValue) :
    baseFactor / 2 * weightFactor2 * derivAtK - 2 ^ n * K' * S ≤ Pm * (derivAtK - derivAtQ) + δ * (Pm * scaleFactor25 * C1 + Pm * (scaleFactor25 * (1 + c + Q)) + 1 +
      baseFactor * weightFactor2 * (3 * Q * combinedConst2) / 2 + F * weightFactor2 / 2) := by
  have hn : (0 : ℝ) < n + 1 := by positivity
  have hF0 : 0 < F := by rw [hF]; positivity
  have m1 := mul_le_mul_of_nonneg_left hStepBound29 hF0.le
  have e1 : F * (weightFactor2 * ((dotValue / (n + 1) - δ) / 2) - 2 ^ n * A' * S) =
      baseFactor * weightFactor2 * dotValue / 2 - F * weightFactor2 * δ / 2 - 2 ^ n * (L * K') * S := by
    rw [hA', hF]; field_simp
  have e2 : F * (targetValue2 - Pm * scaleFactor25 * h / F) = F * targetValue2 - Pm * scaleFactor25 * h := by field_simp
  have hPmTermNonneg : 0 ≤ Pm * scaleFactor25 * (h - l * L * V - L * errorTerm23 - L * (c * gradValue - C1 * δ)) :=
    mul_nonneg (mul_nonneg hPmNonneg hMp) (by linarith)
  have hHalfTermNonneg : 0 ≤ baseFactor * weightFactor2 / 2 * (dotValue - (L * derivAtK - L * (3 * Q * combinedConst2 * δ))) :=
    mul_nonneg (by positivity) (by linarith)
  have hDeltaLNonneg : 0 ≤ δ * (L - 1) * (1 + F * weightFactor2 / 2) := mul_nonneg (mul_nonneg hδ.le (by linarith)) (by positivity)
  have key : L * (baseFactor / 2 * weightFactor2 * derivAtK - 2 ^ n * K' * S) ≤ L * (Pm * (derivAtK - derivAtQ) + δ * (Pm * scaleFactor25 * C1 +
      Pm * (scaleFactor25 * (1 + c + Q)) + 1 + baseFactor * weightFactor2 * (3 * Q * combinedConst2) / 2 + F * weightFactor2 / 2)) := by
    linarith only [m1, e1, e2, hR1, hPmTermNonneg, hHalfTermNonneg, hDeltaLNonneg]
  exact le_of_mul_le_mul_left key (by linarith)

private theorem dot_product_lower_of_coord_error {k b g : Fin 3 → ℝ} {L ε : ℝ} (hb : ∀ i, |b i - L * g i| ≤ ε) :
    L * ∑ i, k i * g i - 3 * ‖k‖ * ε ≤ k ⬝ᵥ b := by
  have hLowerCoord : ∀ i, L * (k i * g i) - ‖k‖ * ε ≤ k i * b i := by
    intro i
    have h2 : |k i| ≤ ‖k‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm k i
    have h3 : |k i * (b i - L * g i)| ≤ ‖k‖ * ε := by
      rw [abs_mul]; exact mul_le_mul h2 (hb i) (abs_nonneg _) (norm_nonneg _)
    have h4 := neg_abs_le (k i * (b i - L * g i))
    have h5 : k i * (b i - L * g i) = k i * b i - L * (k i * g i) := by ring
    linarith
  simp only [dotProduct, Fin.sum_univ_three]
  linarith [hLowerCoord 0, hLowerCoord 1, hLowerCoord 2]
private theorem linear_map_eq_sum_single3 (D : (Fin 3 → ℝ) →L[ℝ] ℝ) (k : Fin 3 → ℝ) :
    D k = ∑ i, k i * D (Pi.single i 1) := by
  conv_lhs => rw [← Finset.univ_sum_single k]
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _ => map_single_eq_mul_basis D i (k i)

private theorem derivative_binomial_bound_with_error (hdiff : ForwardDifferenceEstimates) {n c : ℕ} {v : (Fin 3 → ℝ) → ℝ} {x k q : Fin 3 → ℝ} {A : ℝ}
    (hx : 0 < v x) (hd : DifferentiableAt ℝ v x) (hom : ∀ s > (0 : ℝ), ∀ z, v (s • z) = s ^ (n + 1) * v z)
    (H : ∀ (w : Fin 3 → ℤ) (ε : ℝ), 0 < ε → 0 < v ((fun i => (w i : ℝ)) - Pi.single 0 ε) →
      ∃ (h h' b' : ℝ) (b : Fin 3 → ℝ),
      v ((fun i => (w i : ℝ)) - Pi.single 0 ε) ≤ h' ∧ (∀ t, h' + t * b' ≤ v ((fun i => (w i : ℝ)) + Pi.single 0 t)) ∧
      h' + c * b' ≤ h ∧ (∀ i t, h + t * b i ≤ v ((fun i => (w i : ℝ)) + Pi.single 0 (c : ℝ) + Pi.single i t)) ∧
      ∀ (M : ℕ), ∀ η > (0 : ℝ), ∃ R : ℕ → ℝ,
        (∀ m : ℕ, 1 ≤ m → m * h + (n * h + (k ⬝ᵥ b / (n + 1) - η)) / 2 ≤ (fwdDiff 1)^[n] R m) ∧
        (∀ m : ℕ, 1 ≤ m → (m : ℝ) ^ (n + 1) * h - A * m ^ n * b 0 ≤ (n + 1).factorial * R m) ∧
        ∀ m ≤ M, (n + 1).factorial * R m ≤ v (k + (m : ℝ) • ((fun i => (w i : ℝ)) + Pi.single 0 (c : ℝ)) - q) + η)
    {G Q C1 combinedConst2 K' : ℝ} (hG : G = ‖fderiv ℝ v x‖) (hQ : Q = ‖k‖ + ‖q‖) (hCEq10 : C1 = (1 + c) * (G + 4))
    (hCombinedEq3 : combinedConst2 = 2 + c + C1) (hK' : K' = (n : ℝ) ^ n * |A| * (G + combinedConst2) + n ^ n * G * Q + n ^ (n + 1) * C1 +
      n ^ (n + 1) * (1 + c + Q) + 1) {M : ℕ} (hM : n ≤ M) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    (n.factorial : ℝ) / 2 * M.choose n * fderiv ℝ v x k - 2 ^ n * K' * ∑ j ∈ Finset.range n, (M.choose j : ℝ) ≤
      ((M : ℝ) + 1) ^ n * (fderiv ℝ v x k - fderiv ℝ v x q) + δ * (((M : ℝ) + 1) ^ n * ((M : ℝ) + 1) * C1 +
        ((M : ℝ) + 1) ^ n * (((M : ℝ) + 1) * (1 + c + Q)) + 1 + n.factorial * (M.choose n : ℝ) * (3 * Q * combinedConst2) / 2 +
        (n + 1).factorial * (M.choose n : ℝ) / 2) := by
  set D := fderiv ℝ v x with hD
  have hGNonneg : 0 ≤ G := hG ▸ norm_nonneg _
  have hQNonneg : 0 ≤ Q := by rw [hQ]; positivity
  have hCNonneg10 : 0 ≤ C1 := by rw [hCEq10]; positivity
  have hConstantNonneg3 : 0 ≤ combinedConst2 := by rw [hCombinedEq3]; positivity
  obtain ⟨r, hr, hE⟩ := scaled_remainder_of_homogeneous hd hom hδ
  obtain ⟨τ, hτ⟩ : ∃ τ : ℝ, τ = min r 1 / 2 := ⟨_, rfl⟩
  have hTauPos : 0 < τ := by rw [hτ]; exact half_pos (lt_min hr one_pos)
  obtain ⟨l, hl⟩ : ∃ l : ℝ,
      l = max (max 1 (1 / (τ * δ))) (max (2 * (1 + c + Q) / r) ((2 * G + 2) / v x)) + 1 := ⟨_, rfl⟩
  have hMaxLeft := le_max_left (max 1 (1 / (τ * δ))) (max (2 * (1 + c + Q) / r) ((2 * G + 2) / v x))
  have hMaxRight := le_max_right (max 1 (1 / (τ * δ))) (max (2 * (1 + c + Q) / r) ((2 * G + 2) / v x))
  have hLeft7 := le_max_left (1 : ℝ) (1 / (τ * δ))
  have hInvLeMax := le_max_right (1 : ℝ) (1 / (τ * δ))
  have hRatioLeMax := le_max_left (2 * (1 + c + Q) / r) ((2 * G + 2) / v x)
  have hGrowthRatioLeMax := le_max_right (2 * (1 + c + Q) / r) ((2 * G + 2) / v x)
  have hOneLeL11 : 1 ≤ l := by rw [hl]; linarith only [hMaxLeft, hLeft7]
  have hLPos20 : 0 < l := by linarith
  have hOneLeScaled : 1 ≤ min r 1 / 2 * l * δ := by
    rw [← hτ]
    have h1 : 1 / (τ * δ) < l := by rw [hl]; linarith only [hMaxLeft, hInvLeMax]
    rw [div_lt_iff₀ (by positivity)] at h1
    linarith only [h1]
  have hRadiusLe15 : 2 * (1 + c + Q) ≤ r * l := by
    have h1 : 2 * (1 + c + Q) / r < l := by rw [hl]; linarith only [hMaxRight, hRatioLeMax]
    rw [div_lt_iff₀ hr] at h1
    linarith only [h1]
  have hScaledGt : 2 * ‖D‖ + 2 < l * v x := by
    have h1 : (2 * G + 2) / v x < l := by rw [hl]; linarith only [hMaxRight, hGrowthRatioLeMax]
    rw [div_lt_iff₀ hx] at h1
    rw [← hG]
    linarith only [h1]
  obtain ⟨w, hw⟩ : ∃ w : Fin 3 → ℤ, w = fun i => ⌈l * x i⌉ := ⟨_, rfl⟩
  have hy : ‖(fun i => (w i : ℝ)) - l • x‖ ≤ 1 := by
    refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => ?_
    rw [hw, Real.norm_eq_abs]
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    rw [abs_le]
    constructor <;> linarith [Int.le_ceil (l * x i), Int.ceil_lt_add_one (l * x i)]
  obtain ⟨e, he⟩ : ∃ e : Fin 3 → ℝ, e = (fun i => (w i : ℝ)) - l • x := ⟨_, rfl⟩
  have hyEq2 : (fun i => (w i : ℝ)) = l • x + e := by rw [he]; abel
  rw [← he] at hy
  have hTwoLeRL : 2 ≤ r * l := by linarith only [hRadiusLe15, hQNonneg, (Nat.cast_nonneg c : (0 : ℝ) ≤ c)]
  have hpos := positive_after_inverse_shift (hE l hLPos20) hδ1 hOneLeL11 hTwoLeRL hy hyEq2 hScaledGt
  obtain ⟨h, h', b', b, hb1, hb2, hBoundA, hBoundB, h5⟩ := H w l⁻¹ (inv_pos.2 hLPos20) hpos
  obtain ⟨hlo, -, hUpper2⟩ := scaled_support_value_and_slope_bounds (n := n) hδ hδ1 hr hOneLeL11 hOneLeScaled (by linarith only [hRadiusLe15, hQNonneg])
    (hE l hLPos20) (by rw [← he]; exact hy) hb1 hb2 hBoundA hBoundB
  rw [← he, pow_succ', ← hG, ← hCEq10] at hlo
  rw [← hG, ← hCEq10, ← hCombinedEq3] at hUpper2
  obtain ⟨R, hRFirst, hRb, hRLast⟩ := h5 (M + 1) δ hδ
  have hNormSumLeQ : ‖k‖ + ‖q‖ ≤ Q := hQ.ge
  have hSumLeMul2 : 1 + c + Q ≤ r * l := by linarith only [hRadiusLe15, hQNonneg, (Nat.cast_nonneg c : (0 : ℝ) ≤ c)]
  have hDiffLe4 : D k - D q ≤ G * Q := by
    have h1 : |D (k - q)| ≤ ‖D‖ * ‖k - q‖ := by simpa [Real.norm_eq_abs] using D.le_opNorm (k - q)
    have h2 : ‖k - q‖ ≤ Q := (norm_sub_le k q).trans hNormSumLeQ
    rw [map_sub, ← hG] at h1
    have := mul_le_mul_of_nonneg_left h2 hGNonneg
    linarith [le_abs_self (D k - D q)]
  have hg0 : |D (Pi.single 0 1)| ≤ G := by
    have h1 : |D (Pi.single 0 1)| ≤ ‖D‖ * ‖(Pi.single 0 1 : Fin 3 → ℝ)‖ := by
      simpa [Real.norm_eq_abs] using D.le_opNorm (Pi.single 0 1)
    rw [Pi.norm_single, norm_one, mul_one, ← hG] at h1
    exact h1
  have hOneLeL12 : 1 ≤ l ^ n := one_le_pow₀ hOneLeL11
  have hFn : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
  have hF : ((n + 1).factorial : ℝ) = (n + 1) * n.factorial := by push_cast [Nat.factorial_succ]; ring
  have hFactPos : (0 : ℝ) < (n + 1).factorial := by exact_mod_cast Nat.factorial_pos _
  obtain ⟨A', hA'⟩ : ∃ A' : ℝ, A' = l ^ n * K' / (n + 1).factorial := ⟨_, rfl⟩
  have hRApprox : ∀ m ∈ Set.Icc 1 n, |R m - (m : ℝ) ^ (n + 1) * h / (n + 1).factorial| ≤ A' := by
    rintro m ⟨hm1, hmn⟩
    have hStepEst := (hRLast m (by omega)).trans (add_le_add (scaled_shift_value_upper_bound (D := D) hE hδ hLPos20 hy hNormSumLeQ hSumLeMul2 hyEq2 hm1) le_rfl)
    have hb := scaled_remainder_abs_bound hm1 hmn hδ1 hOneLeL12 hGNonneg hQNonneg hCNonneg10 hConstantNonneg3 hStepEst (hRb m hm1) hlo (hUpper2 0) hg0 hDiffLe4
    rw [← hK'] at hb
    rw [hA', show R m - (m : ℝ) ^ (n + 1) * h / (n + 1).factorial =
      ((n + 1).factorial * R m - (m : ℝ) ^ (n + 1) * h) / (n + 1).factorial by field_simp,
      abs_div, abs_of_pos hFactPos]
    exact div_le_div_of_nonneg_right hb hFactPos.le
  have hStepBound29 := (hdiff n R).2 h (k ⬝ᵥ b / (n + 1) - δ) A' M hRFirst hRApprox
  have hR1 := (hRLast (M + 1) le_rfl).trans
    (add_le_add (scaled_shift_value_upper_bound (D := D) hE hδ hLPos20 hy hNormSumLeQ hSumLeMul2 hyEq2 (Nat.le_add_left 1 M)) le_rfl)
  push_cast at hR1 hStepBound29
  rw [pow_succ] at hStepBound29
  have hDotLower : l ^ n * D k - l ^ n * (3 * Q * combinedConst2 * δ) ≤ k ⬝ᵥ b := by
    have h1 := dot_product_lower_of_coord_error (k := k) (g := fun i => D (Pi.single i 1)) hUpper2
    rw [← linear_map_eq_sum_single3 D k] at h1
    have h2 : 3 * ‖k‖ * (l ^ n * (combinedConst2 * δ)) ≤ l ^ n * (3 * Q * combinedConst2 * δ) := by
      have : ‖k‖ ≤ Q := by linarith only [hNormSumLeQ, norm_nonneg q]
      have h3 : 0 ≤ l ^ n * (combinedConst2 * δ) := by positivity
      have := mul_le_mul_of_nonneg_right this h3
      linarith
    linarith
  exact combine_derivative_error_bounds hF hFn (Nat.cast_nonneg _) hOneLeL12 hδ (by positivity) (by positivity) hA' hStepBound29 hR1 hlo hDotLower

private theorem derivative_binomial_bound (hdiff : ForwardDifferenceEstimates) {n c : ℕ} {v : (Fin 3 → ℝ) → ℝ} {x k q : Fin 3 → ℝ} {A : ℝ}
    (hx : 0 < v x) (hd : DifferentiableAt ℝ v x) (hom : ∀ s > (0 : ℝ), ∀ z, v (s • z) = s ^ (n + 1) * v z)
    (H : ∀ (w : Fin 3 → ℤ) (ε : ℝ), 0 < ε → 0 < v ((fun i => (w i : ℝ)) - Pi.single 0 ε) →
      ∃ (h h' b' : ℝ) (b : Fin 3 → ℝ),
      v ((fun i => (w i : ℝ)) - Pi.single 0 ε) ≤ h' ∧ (∀ t, h' + t * b' ≤ v ((fun i => (w i : ℝ)) + Pi.single 0 t)) ∧
      h' + c * b' ≤ h ∧ (∀ i t, h + t * b i ≤ v ((fun i => (w i : ℝ)) + Pi.single 0 (c : ℝ) + Pi.single i t)) ∧
      ∀ (M : ℕ), ∀ η > (0 : ℝ), ∃ R : ℕ → ℝ,
        (∀ m : ℕ, 1 ≤ m → m * h + (n * h + (k ⬝ᵥ b / (n + 1) - η)) / 2 ≤ (fwdDiff 1)^[n] R m) ∧
        (∀ m : ℕ, 1 ≤ m → (m : ℝ) ^ (n + 1) * h - A * m ^ n * b 0 ≤ (n + 1).factorial * R m) ∧
        ∀ m ≤ M, (n + 1).factorial * R m ≤ v (k + (m : ℝ) • ((fun i => (w i : ℝ)) + Pi.single 0 (c : ℝ)) - q) + η) :
    ∃ K : ℝ, ∀ M : ℕ, n ≤ M → (n.factorial : ℝ) / 2 * M.choose n * fderiv ℝ v x k -
      K * ∑ j ∈ Finset.range n, (M.choose j : ℝ) ≤ ((M : ℝ) + 1) ^ n * fderiv ℝ v x (k - q) := by
  obtain ⟨G, hG⟩ : ∃ G, G = ‖fderiv ℝ v x‖ := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = ‖k‖ + ‖q‖ := ⟨_, rfl⟩
  obtain ⟨C1, hCEq10⟩ : ∃ C1 : ℝ, C1 = (1 + c) * (G + 4) := ⟨_, rfl⟩
  obtain ⟨combinedConst2, hCombinedEq3⟩ : ∃ combinedConst2 : ℝ, combinedConst2 = 2 + c + C1 := ⟨_, rfl⟩
  obtain ⟨K', hK'⟩ : ∃ K' : ℝ, K' = (n : ℝ) ^ n * |A| * (G + combinedConst2) + n ^ n * G * Q + n ^ (n + 1) * C1 +
      n ^ (n + 1) * (1 + c + Q) + 1 := ⟨_, rfl⟩
  refine ⟨2 ^ n * K', fun M hM => ?_⟩
  have hScaleFun := fun (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1) =>
    derivative_binomial_bound_with_error hdiff hx hd hom H hG hQ hCEq10 hCombinedEq3 hK' hM hδ hδ1
  have hMTermNonneg : 0 ≤ (((M : ℝ) + 1) ^ n * ((M : ℝ) + 1) * C1 +
        ((M : ℝ) + 1) ^ n * (((M : ℝ) + 1) * (1 + c + Q)) + 1 + n.factorial * (M.choose n : ℝ) * (3 * Q * combinedConst2) / 2 +
        (n + 1).factorial * (M.choose n : ℝ) / 2) := by rw [hCombinedEq3, hCEq10, hQ, hG]; positivity
  generalize (((M : ℝ) + 1) ^ n * ((M : ℝ) + 1) * C1 +
        ((M : ℝ) + 1) ^ n * (((M : ℝ) + 1) * (1 + c + Q)) + 1 + n.factorial * (M.choose n : ℝ) * (3 * Q * combinedConst2) / 2 +
        (n + 1).factorial * (M.choose n : ℝ) / 2) = growthConst4 at hScaleFun hMTermNonneg
  refine le_of_forall_pos_le_add fun θ hθ => ?_
  have hδ : 0 < min 1 (θ / (growthConst4 + 1)) := lt_min one_pos (by positivity)
  have hAux := hScaleFun _ hδ (min_le_left _ _)
  have hMinMulLe : min 1 (θ / (growthConst4 + 1)) * growthConst4 ≤ θ := by
    calc min 1 (θ / (growthConst4 + 1)) * growthConst4 ≤ θ / (growthConst4 + 1) * (growthConst4 + 1) :=
          mul_le_mul (min_le_right _ _) (by linarith) hMTermNonneg (by positivity)
      _ = θ := by field_simp
  rw [map_sub]
  linarith

theorem homogeneous_derivative_step : DirectionalDerivativeLimitStep := by
  intro hdiff n c v x k q A _ hx hd hom H
  obtain ⟨K, hK⟩ := derivative_binomial_bound hdiff hx hd hom H
  have := half_le_of_binomial_bounds hK
  simp only [map_sub, map_smul, smul_eq_mul] at this ⊢
  linarith

end ArithmeticCore.MilnorWood2.Normalization2
