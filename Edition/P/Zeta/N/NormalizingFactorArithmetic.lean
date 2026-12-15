/- Reading edition
Proves elementary inequalities for a normalizing factor κ between one and two, controlling
degree, radius, offset, error and level losses in the final parameters.
-/

module
public import P.Zeta.T.TruncationErrorBudgetEstimates
public import P.Zeta.S.StageDegreeWeightIdentities

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace ZetaTheory.MatrixExpBound.IterationAssembly.KappaArithmetic

theorem kappa_bounds_of_mul_eq_one {κ a : ℝ} (hκ : 0 ≤ κ) (ha : 0 ≤ a) (hALeTwo2 : a ≤ 1 / 2) (h : κ * (1 - a) = 1) :
    1 ≤ κ ∧ κ ≤ 2 ∧ κ - 1 ≤ 2 * a := by
  have h1 : 1 ≤ κ := by nlinarith [mul_nonneg hκ ha]
  have h2 : κ ≤ 2 := by nlinarith [mul_le_mul_of_nonneg_left hALeTwo2 hκ]
  exact ⟨h1, h2, by nlinarith [mul_le_mul_of_nonneg_right h2 ha]⟩

theorem mul_le_two_mul_of_le {κ X B : ℝ} (h0 : 0 ≤ κ) (h2 : κ ≤ 2) (hX : X ≤ B) (hB : 0 ≤ B) : κ * X ≤ 2 * B := by
  nlinarith [mul_le_mul_of_nonneg_left hX h0, mul_le_mul_of_nonneg_right h2 hB]

theorem kappa_degree_bound {κ D₀ W D' Q₁ len P y Θ : ℝ} (h1 : 1 ≤ κ) (hκ : κ - 1 ≤ 8 * (Θ ^ 9)⁻¹)
    (hΘ : 10 ≤ Θ) (heq : D₀ + W = D') (hD' : D' ≤ 2 * y * Θ ^ 2) (hy : 0 ≤ y)
    (hQ₁ : 0 ≤ Q₁) (hLengthNonneg : 0 ≤ len) (hP : 0 ≤ P) (hsum' : Q₁ + (len + 2) * P ≤ y / (100 * Θ)) :
    κ * (D₀ + W + Q₁ + len * P) + P ≤ D' + y / Θ := by
  have hThetaNonneg11 : 0 < Θ := by linarith
  have hQ : 0 ≤ Q₁ + len * P := add_nonneg hQ₁ (mul_nonneg hLengthNonneg hP)
  have hsum : Q₁ + len * P + P ≤ y / (100 * Θ) := by linarith
  clear hsum'
  generalize len * P = Q₂ at hQ hsum ⊢
  have hYDivNonneg : 0 ≤ y / Θ := div_nonneg hy hThetaNonneg11.le
  have hDivHundred : y / (100 * Θ) = y / Θ / 100 := by rw [div_div, mul_comm]
  rw [hDivHundred] at hsum
  have hDivLeMul : y / Θ ≤ y * Θ ^ 2 := by
    rw [div_le_iff₀ hThetaNonneg11]
    have h3 : 1 ≤ Θ ^ 2 * Θ := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left h3 hy]
  have hX : D₀ + W + Q₁ + Q₂ = D' + (Q₁ + Q₂) := by rw [← heq]; ring
  rw [hX]
  have hB : D' + (Q₁ + Q₂) ≤ 3 * y * Θ ^ 2 := by nlinarith
  have hCardNe2 : 0 ≤ κ - 1 := by linarith
  have hs : (κ - 1) * (D' + (Q₁ + Q₂)) ≤ 8 * (Θ ^ 9)⁻¹ * (3 * y * Θ ^ 2) :=
    (mul_le_mul_of_nonneg_left hB hCardNe2).trans (mul_le_mul_of_nonneg_right hκ (by positivity))
  have hLinLePowSeven : 48 * Θ ≤ Θ ^ 7 := by
    calc 48 * Θ ≤ 10 ^ 6 * Θ := by nlinarith
      _ ≤ Θ ^ 6 * Θ := by gcongr
      _ = Θ ^ 7 := by ring
  have hProdLe : 8 * (Θ ^ 9)⁻¹ * (3 * y * Θ ^ 2) ≤ y / Θ / 2 := by
    have hInvMulCancel : (Θ ^ 2)⁻¹ * Θ ^ 2 = 1 := inv_mul_cancel₀ (by positivity)
    have e : 8 * (Θ ^ 9)⁻¹ * (3 * y * Θ ^ 2) = 24 * y * (Θ ^ 7)⁻¹ := by
      rw [show Θ ^ 9 = Θ ^ 7 * Θ ^ 2 by ring, mul_inv]
      linear_combination (24 * y * (Θ ^ 7)⁻¹) * hInvMulCancel
    have hi : (Θ ^ 7)⁻¹ ≤ (48 * Θ)⁻¹ := inv_anti₀ (by positivity) hLinLePowSeven
    rw [e, show y / Θ / 2 = 24 * y * (48 * Θ)⁻¹ by rw [mul_inv]; ring]
    exact mul_le_mul_of_nonneg_left hi (by positivity)
  nlinarith

theorem kappa_radius_bound {κ ρ sM A N len s2 Θ : ℝ} (h0 : 0 ≤ κ) (h2 : κ ≤ 2) (hΘ : 1000 ≤ Θ) (hOneLeSM : 1 ≤ sM)
    (hρ : ρ ≤ Θ) (hNormNonneg5 : 0 ≤ A) (hA : A ≤ 12 / 1000 * Θ ^ 2 * sM) (hN : N ≤ 2 * Θ)
    (hl : len ≤ 2 * Θ) (hs0 : 0 ≤ s2) (hs1 : s2 ≤ 1) :
    κ * (ρ * sM + N * A + len * s2) + s2 ≤ Θ ^ 3 * sM := by
  have hThetaNonneg11 : 0 ≤ Θ := by linarith
  have hSMNonneg : 0 ≤ sM := by linarith
  have a1 : ρ * sM ≤ Θ * sM := mul_le_mul_of_nonneg_right hρ hSMNonneg
  have a2 : N * A ≤ 2 * Θ * (12 / 1000 * Θ ^ 2 * sM) := mul_le_mul hN hA hNormNonneg5 (by linarith)
  have a3 : len * s2 ≤ 2 * Θ * 1 := mul_le_mul hl hs1 hs0 (by linarith)
  have hB0 : 0 ≤ Θ * sM + 2 * Θ * (12 / 1000 * Θ ^ 2 * sM) + 2 * Θ * 1 := by positivity
  have hκ := mul_le_two_mul_of_le h0 h2 (show ρ * sM + N * A + len * s2 ≤ _ by linarith) hB0
  have hThousandLe2 : 1000 * (Θ * sM) ≤ Θ ^ 3 * sM := by
    have e : Θ ^ 3 * sM = Θ ^ 2 * (Θ * sM) := by ring
    rw [e]; exact mul_le_mul_of_nonneg_right (by nlinarith) (mul_nonneg hThetaNonneg11 hSMNonneg)
  have hThetaLeMul : Θ ≤ Θ * sM := le_mul_of_one_le_right hThetaNonneg11 hOneLeSM
  nlinarith

theorem kappa_offset_bound {κ o N len complement_mul_add s1 r Θ : ℝ} (h0 : 0 ≤ κ) (h2 : κ ≤ 2) (hΘ : 1 ≤ Θ) (ho : 0 ≤ o)
    (hNPos7 : 0 ≤ N) (hN : N ≤ 2 * Θ) (hLengthNonneg : 0 ≤ len) (hl : len ≤ 2 * Θ) (hQNonneg2 : 0 ≤ complement_mul_add)
    (hq : 1000 * Θ * complement_mul_add ≤ s1) (hr0 : 0 ≤ r) (hr : r ≤ 30 * complement_mul_add) :
    κ * (o + N * (100 * complement_mul_add + r) + len * (2 * complement_mul_add)) + complement_mul_add ≤ 2 * o + s1 := by
  have a1 : N * (100 * complement_mul_add + r) ≤ 2 * Θ * (130 * complement_mul_add) :=
    mul_le_mul hN (by linarith) (by linarith) (by linarith)
  have a2 : len * (2 * complement_mul_add) ≤ 2 * Θ * (2 * complement_mul_add) := mul_le_mul_of_nonneg_right hl (by linarith)
  have a3 : 0 ≤ N * (100 * complement_mul_add + r) := mul_nonneg hNPos7 (by linarith)
  have hSquareLower : 0 ≤ len * (2 * complement_mul_add) := mul_nonneg hLengthNonneg (by linarith)
  have hB := mul_le_two_mul_of_le h0 h2 (le_refl (o + N * (100 * complement_mul_add + r) + len * (2 * complement_mul_add))) (by linarith)
  have hMulLe53 : 1 * complement_mul_add ≤ Θ * complement_mul_add := mul_le_mul_of_nonneg_right hΘ hQNonneg2
  nlinarith

theorem kappa_error_bound {κ ε Z₁ Z₂ o₁ q : ℝ} (h0 : 0 ≤ κ) (h2 : κ ≤ 2) (hq : 0 ≤ q) (hε : ε ≤ q / 100)
    (hDataZ : Z₁ + Z₂ ≤ q / 100) (ho : o₁ ≤ q / 100) : κ * (ε + Z₁ + Z₂) + o₁ ≤ q := by
  have := mul_le_two_mul_of_le h0 h2 (show ε + Z₁ + Z₂ ≤ q / 50 by linarith) (by linarith)
  linarith

theorem upper_level_loss_bound {U N len hIgnore ℓ Θ : ℝ} (hΘ : 1000 ≤ Θ) (hNPos7 : 0 ≤ N) (hN : N ≤ 2 * Θ)
    (hl : len ≤ 2 * Θ) (hEllNonneg : 0 ≤ ℓ) (hℓ : 1000000 * ℓ ≤ 3 * Θ) (hk : hIgnore ≤ ℓ) :
    U - Θ ^ 3 ≤ U - (N * (hIgnore + 50 * ℓ) + len * (10 * ℓ)) - 10 * ℓ := by
  have hThetaNonneg11 : 0 ≤ Θ := by linarith
  have a1 : N * (hIgnore + 50 * ℓ) ≤ N * (51 * ℓ) := mul_le_mul_of_nonneg_left (by linarith) hNPos7
  have a2 : N * (51 * ℓ) ≤ 2 * Θ * (51 * ℓ) := mul_le_mul_of_nonneg_right hN (by linarith)
  have a3 : len * (10 * ℓ) ≤ 2 * Θ * (10 * ℓ) := mul_le_mul_of_nonneg_right hl (by linarith)
  have hSquareLower : Θ * (1000000 * ℓ) ≤ Θ * (3 * Θ) := mul_le_mul_of_nonneg_left hℓ hThetaNonneg11
  have hMulLe53 : Θ * Θ * 1000 ≤ Θ * Θ * Θ := mul_le_mul_of_nonneg_left hΘ (mul_nonneg hThetaNonneg11 hThetaNonneg11)
  have hThetaLeSq : Θ * 1 ≤ Θ * Θ := mul_le_mul_of_nonneg_left (by linarith) hThetaNonneg11
  nlinarith

theorem kappa_delta_bound {κ δ N len o s1 o₁ r hCLe8 Θ : ℝ} (h0 : 0 ≤ κ) (h2 : κ ≤ 2) (hΘ : 1000 ≤ Θ)
    (hδ : 0 ≤ δ) (ho : 0 ≤ o) (hNPos7 : 0 ≤ N) (hN : N ≤ 2 * Θ) (hLengthNonneg : 0 ≤ len) (hl : len ≤ 2 * Θ)
    (hs0 : 0 ≤ s1) (hs : s1 ≤ o₁) (hr0 : 0 ≤ r) (hr : r ≤ 100 * o₁) (hη : 0 ≤ hCLe8) :
    κ * (δ + N * (100 * (o + s1 / 4) + 5 * o₁ + r + Θ ^ 4 * hCLe8) + len * o₁) + o₁ ≤
      2 * δ + Θ ^ 6 * (o + o₁ + hCLe8) := by
  have hThetaNonneg11 : 0 ≤ Θ := by linarith
  have hOneLeTheta5 : 1 ≤ Θ := by linarith
  have ho₁ : 0 ≤ o₁ := le_trans hs0 hs
  have hI0 : 0 ≤ 100 * (o + s1 / 4) + 5 * o₁ + r + Θ ^ 4 * hCLe8 := by positivity
  have hI : 100 * (o + s1 / 4) + 5 * o₁ + r + Θ ^ 4 * hCLe8 ≤ 100 * o + 130 * o₁ + Θ ^ 4 * hCLe8 := by
    linarith
  have a1 := mul_le_mul hN hI hI0 (by linarith : (0 : ℝ) ≤ 2 * Θ)
  have a2 : len * o₁ ≤ 2 * Θ * o₁ := mul_le_mul_of_nonneg_right hl ho₁
  have a3 := mul_nonneg hNPos7 hI0
  have hSquareLower : 0 ≤ len * o₁ := mul_nonneg hLengthNonneg ho₁
  have hB := mul_le_two_mul_of_le h0 h2
    (le_refl (δ + N * (100 * (o + s1 / 4) + 5 * o₁ + r + Θ ^ 4 * hCLe8) + len * o₁)) (by linarith)
  have hThousandLePowFive : (1000 : ℝ) ≤ Θ ^ 5 := by
    calc (1000 : ℝ) ≤ Θ := hΘ
      _ = Θ * 1 ^ 4 := by ring
      _ ≤ Θ * Θ ^ 4 := by gcongr
      _ = Θ ^ 5 := by ring
  have hThousandLePowSix : 1000 * Θ ≤ Θ ^ 6 := by
    calc 1000 * Θ ≤ Θ ^ 5 * Θ := mul_le_mul_of_nonneg_right hThousandLePowFive hThetaNonneg11
      _ = Θ ^ 6 := by ring
  have hFourPowLe : 4 * Θ ^ 5 ≤ Θ ^ 6 := by
    calc 4 * Θ ^ 5 ≤ Θ * Θ ^ 5 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = Θ ^ 6 := by ring
  nlinarith [mul_le_mul_of_nonneg_right hThousandLePowSix ho, mul_le_mul_of_nonneg_right hThousandLePowSix ho₁,
    mul_le_mul_of_nonneg_right hFourPowLe hη, mul_le_mul_of_nonneg_right hOneLeTheta5 ho₁]

theorem sqrt_log_term_le {Θ : ℝ} (hΘ : 10 ≤ Θ) : Real.sqrt ((Θ + 2) * Real.log 2 + 1) ≤ Θ := by
  have hLogTwoLtOne : Real.log 2 < 1 := by have := Real.log_two_lt_d9; linarith
  have h1 := mul_le_mul_of_nonneg_left hLogTwoLtOne.le (by linarith : (0 : ℝ) ≤ Θ + 2)
  calc Real.sqrt ((Θ + 2) * Real.log 2 + 1) ≤ Real.sqrt (Θ ^ 2) :=
        Real.sqrt_le_sqrt (by nlinarith)
    _ = Θ := Real.sqrt_sq (by linarith)

theorem product_scale_bound {s z ℓ Θ : ℝ} (hs : 0 ≤ s) (hz : z ≤ Θ) (hΘ : 0 ≤ Θ) (hEllNonneg : 0 ≤ ℓ)
    (hℓ : 1000000 * ℓ ≤ 3 * Θ) : 2000 * (s * z) * (2 * ℓ) ≤ 12 / 1000 * Θ ^ 2 * s := by
  have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hz hs) hEllNonneg
  have h2 := mul_le_mul_of_nonneg_left hℓ (mul_nonneg hs hΘ)
  nlinarith [h1, h2]

end ZetaTheory.MatrixExpBound.IterationAssembly.KappaArithmetic

namespace ZetaTheory.MatrixExpBound.IterationAssembly
open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate ZetaTheory.WeightedStepFiberCompatibility ZetaTheory.ProfileFamilyConstruction ZetaTheory.MatrixExpBound

set_option maxHeartbeats 800000 in
theorem kappa_final_parameters (supportedSet degree10 cS : ℕ) (c₁ : ℝ) (hc₁ : (4 * supportedSet + 20 : ℝ) ≤ c₁) (c : ℕ)
    (hc : 10 ^ 6 * (supportedSet + degree10 + cS + ⌈c₁⌉₊ + 1) ≤ c) {Θ : ℝ} {w : Setup2} {sc : InfiniteDepthScaling} {h η : ℝ}
    {m : ℕ} {Λ : Type} [Fintype Λ] [DecidableEq Λ] [Nonempty Λ] {f : Λ → ℤ → ℕ} {e e' : ℕ → ℕ} {G : ℕ}
    {E ρ o ε lo U δ zc : ℝ} {L : List ℕ}
    (hm : 1 ≤ m) (H : IterationHypotheses (c : ℝ) c Θ w sc h η m f e e' G E ρ o ε lo U δ zc)
    (hL : ∀ S ∈ L, 1 ≤ S ∧ S ≤ m) (hN : L.sum ≤ m * ∑ s ∈ Finset.range (m + 1), (e' s - e s))
    (F : IterationNumericFacts supportedSet c Θ sc h η m (Fintype.card (Λ × Fin (m + 1)) : ℝ) e e' G L.sum L.length) :
    (∀ κ : ℝ≥0, (κ : ℝ) * (1 - 2 * L.sum * smallWeight Θ) = 1 →
    (κ : ℝ) ≤ sc.T ^ 2 ∧ 1 ≤ (κ : ℝ) ∧ sc.e ≤ (sc.T ^ cS)⁻¹ ∧
    (κ * (stageDegreeBound2 h η m f e E + h * Real.log 2 * ∑ s ∈ Finset.range (m + 1), shiftedWeightSum η m f s * ((e' s : ℝ) - e s) +
      L.sum * truncationErrorBudget supportedSet sc h η (Fintype.card (Λ × Fin (m + 1))) (thetaPowerCeil supportedSet Θ) (Θ ^ 4) (scaledHeight3 h Θ) (Θ ^ (-c₁) / 4)
        (sqrtLogRatio (hAdjacentPair sc G (thetaPowerCeil supportedSet Θ))) (jointJetMatrix supportedSet h Θ) ((h * sc.T) ^ 3) (sc.T ^ 2) +
      L.length * ((sc.T ^ 2) ^ 6 * Real.log ((h * sc.T) ^ 3))) + (sc.T ^ 2) ^ 6 * Real.log ((h * sc.T) ^ 3) ≤
      stageDegreeBound2 h η m f e' (E + 1 / Θ)) ∧
    (κ * (ρ * Real.sqrt (Fintype.card (Λ × Fin (m + 1)) : ℝ) + L.sum * (2000 * Real.sqrt ((Fintype.card (Λ × Fin (m + 1)) : ℝ) * ((Θ + 2) * Real.log 2 + 1)) *
      Real.log (sc.T ^ 2)) + L.length * (sc.T ^ 2)⁻¹) + (sc.T ^ 2)⁻¹ ≤ Θ ^ 3 * Real.sqrt (Fintype.card (Λ × Fin (m + 1)) : ℝ)) ∧
    (κ * (o + L.sum * (100 * (sc.T ^ 2)⁻¹ + 30 / (jointJetMatrix supportedSet h Θ : ℝ)) + L.length * (2 * (sc.T ^ 2)⁻¹)) +
      (sc.T ^ 2)⁻¹ ≤ 2 * o + sc.T⁻¹) ∧
    (κ * (ε + L.sum * ((Θ ^ 4) ^ supportedSet * (Real.sqrt (sqrtLogRatio (hAdjacentPair sc G (thetaPowerCeil supportedSet Θ))) + η ^ (1 / 4 : ℝ) + Real.sqrt (o₁ sc)) + 4 * o₁ sc) +
      L.length * o₁ sc) + o₁ sc ≤ Θ ^ (-c₁)) ∧
    (U - Θ ^ 3 ≤ U - (L.sum * (Real.log (thetaPowerCeil supportedSet Θ) + 50 * Real.log sc.T) + L.length * (10 * Real.log sc.T)) -
      10 * Real.log sc.T) ∧
    ∀ δ : ℝ, 0 ≤ δ → κ * (δ + L.sum * (100 * (o + sc.T⁻¹ / 4) + 5 * o₁ sc + 100 / (jointJetMatrix supportedSet h Θ : ℝ) +
      Θ ^ 4 * Real.sqrt η) + L.length * o₁ sc) + o₁ sc ≤ 2 * δ + Θ ^ 6 * (o + o₁ sc + Real.sqrt η)) := by
  intro κ hκ
  have hc' : 1000000 * (supportedSet + degree10 + cS + ⌈c₁⌉₊ + 1) ≤ c := by norm_num at hc; omega
  have hce : 10 ^ 6 * (supportedSet + ⌈c₁⌉₊ + 1) ≤ c := le_trans (Nat.mul_le_mul_left _ (by omega)) hc
  obtain ⟨hK0, hKLower7, hKUpper6, hKControl⟩ := truncationErrorBudget_nonneg_and_small supportedSet c₁ hc₁ c hce F
  have hcLower : 1000000 ≤ c := by omega
  have hcLowerReal : (1000000 : ℝ) ≤ c := by exact_mod_cast hcLower
  have hΘ : (10 : ℝ) ^ 9 ≤ Θ := F.hThetaLarge4
  have hThousandLe : (1000 : ℝ) ≤ Θ := by linarith
  have hTenLe : (10 : ℝ) ≤ Θ := by linarith
  have hOneLeTheta5 : (1 : ℝ) ≤ Θ := by linarith
  have hThetaNonneg11 : (0 : ℝ) < Θ := by linarith
  have hT : (100 : ℝ) ≤ sc.T := sc.hundred_le_T
  have hOneLeT : (1 : ℝ) ≤ sc.T := by linarith
  have hTPos : (0 : ℝ) < sc.T := by linarith
  have hLogTNonneg : 0 ≤ Real.log sc.T := Real.log_nonneg hOneLeT
  have hℓ : 1000000 * Real.log sc.T ≤ 3 * Θ :=
    le_trans (mul_le_mul_of_nonneg_right hcLowerReal hLogTNonneg) F.logT2
  have hNPos7 : (0 : ℝ) ≤ L.sum := Nat.cast_nonneg _
  have hSumLe : (L.sum : ℝ) ≤ 2 * Θ := F.hNLeTwoTheta
  have hLengthNonneg : (0 : ℝ) ≤ L.length := Nat.cast_nonneg _
  have hl : (L.length : ℝ) ≤ 2 * Θ := le_trans F.hLenLeN F.hNLeTwoTheta
  have hOneLeH : (1 : ℝ) ≤ h := (one_le_pow₀ hOneLeT : (1 : ℝ) ≤ sc.T ^ 3).trans (F.T_pow 3 (by omega))
  have hh : (0 : ℝ) ≤ h := by linarith
  have hThetaLeT : 1000 * Θ ≤ sc.T := by
    calc 1000 * Θ ≤ Θ * Θ := mul_le_mul_of_nonneg_right hThousandLe hThetaNonneg11.le
      _ = Θ ^ 2 := by ring
      _ ≤ sc.T := F.hThetaPowLeT7 2 (by omega)
  have hTLeSq : sc.T ≤ sc.T ^ 2 := by
    calc sc.T = sc.T * 1 := by ring
      _ ≤ sc.T * sc.T := mul_le_mul_of_nonneg_left hOneLeT hTPos.le
      _ = sc.T ^ 2 := by ring
  have htT : sc.T ^ 2 ≤ (jointJetMatrix supportedSet h Θ : ℝ) := by
    refine le_trans ?_ F.hAuxCondition4
    rw [le_div_iff₀ (by positivity)]
    calc sc.T ^ 2 * Θ ^ (4 * supportedSet + 10) ≤ sc.T ^ 2 * sc.T :=
          mul_le_mul_of_nonneg_left (F.hThetaPowLeT7 _ (by omega)) (by positivity)
      _ = sc.T ^ 3 := by ring
      _ ≤ h := F.T_pow 3 (by omega)
  have hInvSqLe : (sc.T ^ 2)⁻¹ ≤ sc.T⁻¹ := inv_anti₀ hTPos hTLeSq
  have hInvLeO1 : sc.T⁻¹ ≤ o₁ sc := by
    show sc.T⁻¹ ≤ sc.T ^ (-((1 / 3 : ℝ) ^ 5))
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hOneLeT (by norm_num)
  have hθ : ((smallWeight Θ : ℝ≥0) : ℝ) = (Θ ^ 10)⁻¹ := by
    have hRpowNat : Θ ^ (10 : ℝ) = Θ ^ (10 : ℕ) := by exact_mod_cast Real.rpow_natCast Θ 10
    unfold smallWeight
    rw [Real.coe_toNNReal _ (Real.rpow_nonneg hThetaNonneg11.le _), Real.rpow_neg hThetaNonneg11.le, hRpowNat]
  have hDivPowEq : Θ * (Θ ^ 10)⁻¹ = (Θ ^ 9)⁻¹ := by
    rw [show Θ ^ 10 = Θ * Θ ^ 9 by ring, mul_inv, ← mul_assoc, mul_inv_cancel₀ hThetaNonneg11.ne', one_mul]
  have ha0 : 0 ≤ 2 * (L.sum : ℝ) * (smallWeight Θ : ℝ) := by positivity
  have ha : 2 * (L.sum : ℝ) * (smallWeight Θ : ℝ) ≤ 4 * (Θ ^ 9)⁻¹ := by
    rw [hθ]
    calc 2 * (L.sum : ℝ) * (Θ ^ 10)⁻¹ ≤ 2 * (2 * Θ) * (Θ ^ 10)⁻¹ := by gcongr
      _ = 4 * (Θ * (Θ ^ 10)⁻¹) := by ring
      _ = 4 * (Θ ^ 9)⁻¹ := by rw [hDivPowEq]
  have hInvPowLe : (Θ ^ 9)⁻¹ ≤ 1 / 100 := by
    have hConstLeHundredPow : (100 : ℝ) ≤ Θ ^ 9 := by
      calc (100 : ℝ) ≤ 10 ^ 9 := by norm_num
        _ ≤ Θ ^ 9 := by gcongr
    rw [one_div]; exact inv_anti₀ (by norm_num) hConstLeHundredPow
  obtain ⟨hOneLeK, hkBound, hKSpec⟩ := KappaArithmetic.kappa_bounds_of_mul_eq_one (NNReal.coe_nonneg κ) ha0 (by linarith) hκ
  have hKappaSubLe : (κ : ℝ) - 1 ≤ 8 * (Θ ^ 9)⁻¹ := by linarith
  have hKappaNonneg : (0 : ℝ) ≤ κ := NNReal.coe_nonneg κ
  refine ⟨le_trans hkBound (by linarith), hOneLeK, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact H.env.power_bound.trans (inv_anti₀ (by positivity) (pow_le_pow_right₀ hOneLeT (by omega)))
  ·
    have hEtaLe : η ≤ 1 / 100 := by
      refine F.etaLe.trans ?_
      calc Θ ^ (-(c : ℝ)) ≤ Θ ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hOneLeTheta5 (by linarith)
        _ = Θ⁻¹ := Real.rpow_neg_one Θ
        _ ≤ 1 / 100 := by rw [one_div]; exact inv_anti₀ (by norm_num) (by linarith)
    have hMLeTheta : (m : ℝ) ≤ Θ := by
      have hOneLeM : (1 : ℝ) ≤ m := by exact_mod_cast hm
      calc (m : ℝ) = m * 1 := by ring
        _ ≤ m * m := mul_le_mul_of_nonneg_left hOneLeM (Nat.cast_nonneg m)
        _ = (m : ℝ) ^ 2 := by ring
        _ ≤ Θ := F.hMSqLeTheta
    have hMain := stageDegree_shift_identity_and_bounds hh F.etaPos hEtaLe H.joinShiftedUnit H.stage_identity H.power_bound F.hErrorScaleBound H.hENonneg4 H.E_le_of_singletons hOneLeTheta5 hMLeTheta
    have hOneLeHT : 1 ≤ h * sc.T := one_le_mul_of_one_le_of_one_le hOneLeH hOneLeT
    have hP0 : 0 ≤ (sc.T ^ 2) ^ 6 * Real.log ((h * sc.T) ^ 3) :=
      mul_nonneg (by positivity) (Real.log_nonneg (one_le_pow₀ hOneLeHT))
    have hShiftEq : stageDegreeBound2 h η m f e' (E + 1 / Θ) =
        stageDegreeBound2 h η m f e' E + h * (Fintype.card (Λ × Fin (m + 1)) : ℝ) / Θ := by
      unfold stageDegreeBound2; ring
    rw [hShiftEq]
    exact KappaArithmetic.kappa_degree_bound hOneLeK hKappaSubLe hTenLe hMain.1 (hMain.2.2.1.trans_eq (by ring)) (by positivity)
      (mul_nonneg hNPos7 hK0) hLengthNonneg hP0 hKLower7
  ·
    have hProdCardNonneg : (0 : ℝ) ≤ (Fintype.card (Λ × Fin (m + 1)) : ℝ) := Nat.cast_nonneg _
    have hOneLeSM : 1 ≤ Real.sqrt (Fintype.card (Λ × Fin (m + 1)) : ℝ) := by
      rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt (by linarith [F.hCardLower])
    have hA : 2000 * Real.sqrt ((Fintype.card (Λ × Fin (m + 1)) : ℝ) * ((Θ + 2) * Real.log 2 + 1)) *
        Real.log (sc.T ^ 2) ≤ 12 / 1000 * Θ ^ 2 * Real.sqrt (Fintype.card (Λ × Fin (m + 1)) : ℝ) := by
      rw [Real.sqrt_mul hProdCardNonneg, Real.log_pow]
      push_cast
      exact KappaArithmetic.product_scale_bound (Real.sqrt_nonneg _) (KappaArithmetic.sqrt_log_term_le hTenLe) hThetaNonneg11.le
        hLogTNonneg hℓ
    have hNormNonneg5 : 0 ≤ 2000 * Real.sqrt ((Fintype.card (Λ × Fin (m + 1)) : ℝ) * ((Θ + 2) * Real.log 2 + 1)) *
        Real.log (sc.T ^ 2) := mul_nonneg (by positivity) (Real.log_nonneg (one_le_pow₀ hOneLeT))
    have hs1 : (sc.T ^ 2)⁻¹ ≤ 1 := by
      simpa using inv_anti₀ one_pos (one_le_pow₀ hOneLeT : (1 : ℝ) ≤ sc.T ^ 2)
    exact KappaArithmetic.kappa_radius_bound hKappaNonneg hkBound hThousandLe hOneLeSM H.hRhoLeTheta2 hNormNonneg5 hA hSumLe hl (by positivity) hs1
  ·
    have hq : 1000 * Θ * (sc.T ^ 2)⁻¹ ≤ sc.T⁻¹ := by
      rw [show (sc.T ^ 2)⁻¹ = sc.T⁻¹ * sc.T⁻¹ by rw [sq, mul_inv]]
      calc 1000 * Θ * (sc.T⁻¹ * sc.T⁻¹) ≤ sc.T * (sc.T⁻¹ * sc.T⁻¹) :=
            mul_le_mul_of_nonneg_right hThetaLeT (by positivity)
        _ = sc.T⁻¹ := by rw [← mul_assoc, mul_inv_cancel₀ hTPos.ne', one_mul]
    have hr : 30 / (jointJetMatrix supportedSet h Θ : ℝ) ≤ 30 * (sc.T ^ 2)⁻¹ := by
      rw [div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) htT) (by norm_num)
    exact KappaArithmetic.kappa_offset_bound hKappaNonneg hkBound hOneLeTheta5 H.hONonneg2 hNPos7 hSumLe hLengthNonneg hl (by positivity) hq
      (by positivity) hr
  ·
    have hε : ε ≤ Θ ^ (-c₁) / 100 := by
      refine le_trans H.hEpsilonBound2 ?_
      have hcc : c₁ + 1 ≤ (c : ℝ) := by
        have h1 : ((⌈c₁⌉₊ + 1 : ℕ) : ℝ) ≤ c := by exact_mod_cast (by omega : ⌈c₁⌉₊ + 1 ≤ c)
        push_cast at h1
        linarith [Nat.le_ceil c₁]
      calc Θ ^ (-(c : ℝ)) ≤ Θ ^ (-c₁ + -1) := Real.rpow_le_rpow_of_exponent_le hOneLeTheta5 (by linarith)
        _ = Θ ^ (-c₁) * Θ⁻¹ := by rw [Real.rpow_add hThetaNonneg11, Real.rpow_neg_one]
        _ ≤ Θ ^ (-c₁) / 100 := by
          rw [div_eq_mul_inv]
          exact mul_le_mul_of_nonneg_left (inv_anti₀ (by norm_num) (by linarith))
            (Real.rpow_nonneg hThetaNonneg11.le _)
    exact KappaArithmetic.kappa_error_bound hKappaNonneg hkBound (Real.rpow_nonneg hThetaNonneg11.le _) hε hKUpper6 hKControl
  ·
    have hCardNe2 : (0 : ℝ) < thetaPowerCeil supportedSet Θ := lt_of_lt_of_le (by positivity) F.kLowerBound
    have hPairLeT : (thetaPowerCeil supportedSet Θ : ℝ) ≤ sc.T := by
      refine le_trans F.hKLe11 ?_
      calc 2 * ((Θ ^ 4) ^ supportedSet * Θ ^ 20) ≤ Θ * Θ ^ (4 * supportedSet + 20) := by
            rw [← pow_mul, ← pow_add]
            exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = Θ ^ (4 * supportedSet + 21) := by ring
        _ ≤ sc.T := F.hThetaPowLeT7 _ (by omega)
    exact KappaArithmetic.upper_level_loss_bound hThousandLe hNPos7 hSumLe hl hLogTNonneg hℓ (Real.log_le_log hCardNe2 hPairLeT)
  ·
    intro δ' hDelta
    have hConstLeHundredPow : 100 / (jointJetMatrix supportedSet h Θ : ℝ) ≤ 100 * o₁ sc := by
      rw [div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left ((inv_anti₀ (by positivity) htT).trans (hInvSqLe.trans hInvLeO1))
        (by norm_num)
    exact KappaArithmetic.kappa_delta_bound hKappaNonneg hkBound hThousandLe hDelta H.hONonneg2 hNPos7 hSumLe hLengthNonneg hl
      (inv_nonneg.mpr hTPos.le) hInvLeO1 (by positivity) hConstLeHundredPow (Real.sqrt_nonneg η)

end ZetaTheory.MatrixExpBound.IterationAssembly
