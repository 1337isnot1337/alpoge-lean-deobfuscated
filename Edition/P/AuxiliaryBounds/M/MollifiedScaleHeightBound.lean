/- Reading edition
Sets up a height estimate for a radial mollifier with parameter one twentieth, under
nested scale conditions j0, M, a and smallness of the step parameter η. The conclusion is
elided.
-/

module
public import P.ZeroEstimates.C.ClampedRampPartition
public import P.ZeroEstimates.L.LogarithmicWindowMollifier
public import P.AuxiliaryBounds.E.ExponentialGridApproximationData
public import P.AuxiliaryBounds.L.LogarithmicWindowWeights
public import P.AuxiliaryBounds.L.LogWindowIntegralBounds
public import P.AuxiliaryBounds.L.LogWindowLeafDiscrepancy

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open MeasureTheory
open scoped BigOperators
noncomputable section
namespace ZeroEstimates

open LogWindowWeights in
theorem mollified_height_bound {e : ℝ → ℝ} (he : IsLocalizedCutoff (1 / 20) e) (g : ExtendedGridPoint) {A m : ℕ} (hA : 1 ≤ A) (hm : 2 ≤ m) {j₀ M a : ℝ} (hGridLowerBound : 0 < j₀) (hM : 8 * j₀ ≤ M)
    (ha : 8 * M ≤ a) (hβ : g.β ≤ j₀ / 3) (hK : 2 * a ≤ g.β * Real.exp (g.K * g.η))
    (hη : g.η ≤ ((m : ℝ) ^ 40)⁻¹) :
    let h₀ : ℝ := ((m : ℝ) ^ 40)⁻¹
    let β' : ℝ := j₀ / 2
    let j₂ : ℤ := ⌊Real.log (M / β') / h₀⌋
    let j₃ : ℤ := ⌊Real.log (a / β') / h₀⌋
    let weightFn3 : ℝ → ℝ := logWindowWeight e (1 / 20) h₀ β' 0 j₂
    let cutoffFn : ℝ → ℝ := logWindowWeight e (1 / 20) h₀ β' j₂ j₃
    ∃ (iA tA : ℕ → ℕ),
      (∀ α < A, iA α ≤ tA α ∧ tA α ≤ g.K ∧
        0.8 * M ≤ g.β * Real.exp (iA α * g.η) ∧ g.β * Real.exp (iA α * g.η) ≤ 1.3 * M * Real.exp g.η ∧
        0.8 * a ≤ g.β * Real.exp (tA α * g.η) ∧ g.β * Real.exp (tA α * g.η) ≤ 1.3 * a * Real.exp g.η) ∧
      ∑ α ∈ Finset.range A, ∫ μ in Set.Ioi (0 : ℝ),
          (clippedAffineRamp A α (cutoffFn μ) - g.bandIndicatorProfile (iA α) (tA α) 0 μ) ^ 2 / μ ≤ 2 + 4 * A * g.η ∧
      A * ∫ μ in Set.Ioi (0 : ℝ), cutoffFn μ ≤ ∑ α ∈ Finset.range A, g.β * Real.exp (tA α * g.η) + 2 * a ∧
      ∑ α ∈ Finset.range A, ∫ μ in Set.Ioi j₀,
          (clippedAffineRamp A (A - 1 - α) (weightFn3 μ) - if μ ≤ g.β * Real.exp (iA α * g.η) then 1 else 0) ^ 2 / μ ≤
        2 + 2 * A * g.η ∧
      ∀ μ, μ ≤ j₀ / 3 → weightFn3 μ = 0 := by
  intro h₀ β' j₂ j₃ weightFn3 cutoffFn
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hh : 0 < h₀ := by show 0 < ((m : ℝ) ^ 40)⁻¹; positivity
  have hh' : h₀ ≤ 1 / 40000 := by
    show ((m : ℝ) ^ 40)⁻¹ ≤ 1 / 40000
    have hMPowFortyLower : (40000 : ℝ) ≤ (m : ℝ) ^ 40 :=
      le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hm' 40)
    rw [one_div]
    exact inv_anti₀ (by norm_num) hMPowFortyLower
  have hβ' : 0 < β' := by show 0 < j₀ / 2; positivity
  have hJZeroEqTwiceBeta : j₀ = 2 * β' := by show j₀ = 2 * (j₀ / 2); ring
  have hMPos : 0 < M := by linarith
  have ha0 : 0 < a := by linarith
  have hBetaPos := g.beta_pos
  have hEtaPos := g.eta_pos
  have hEtaBound := g.etaLe2
  have hExpEtaLe : Real.exp g.η ≤ 10 / 9 := exp_le_ten_ninths (by linarith)
  have hρ := windowRadius_mul_le hh
  have hWidthCastNonneg : (0 : ℝ) ≤ (windowRadius (1 / 20) h₀ : ℝ) := Nat.cast_nonneg _
  have hBetaExpLogM : β' * Real.exp (Real.log (M / β')) = M := by
    rw [Real.exp_log (div_pos hMPos hβ')]; field_simp
  have hBetaExpLogA : β' * Real.exp (Real.log (a / β')) = a := by
    rw [Real.exp_log (div_pos ha0 hβ')]; field_simp
  have hj₂ : (j₂ : ℝ) ≤ Real.log (M / β') / h₀ := Int.floor_le _
  have hLogMFloorUpper : Real.log (M / β') / h₀ < (j₂ : ℝ) + 1 := Int.lt_floor_add_one _
  have hj₃ : (j₃ : ℝ) ≤ Real.log (a / β') / h₀ := Int.floor_le _
  have hLogAFloorUpper : Real.log (a / β') / h₀ < (j₃ : ℝ) + 1 := Int.lt_floor_add_one _
  rw [le_div_iff₀ hh] at hj₂ hj₃
  rw [div_lt_iff₀ hh, add_mul, one_mul] at hLogMFloorUpper hLogAFloorUpper
  have hLogMDivBetaLower : 15 / 16 ≤ Real.log (M / β') := by
    have hSixteenLeMDivBeta : (16 : ℝ) ≤ M / β' := by rw [le_div_iff₀ hβ']; linarith
    have h1 := Real.one_sub_inv_le_log_of_pos (show 0 < M / β' by positivity)
    have h2 : (M / β')⁻¹ ≤ 1 / 16 := by rw [one_div]; exact inv_anti₀ (by norm_num) hSixteenLeMDivBeta
    linarith
  have hLogGap : Real.log (M / β') + 7 / 8 ≤ Real.log (a / β') := by
    have e : a / β' = a / M * (M / β') := by field_simp
    have hEightLeADivM : (8 : ℝ) ≤ a / M := by rw [le_div_iff₀ hMPos]; linarith
    have h1 := Real.one_sub_inv_le_log_of_pos (show 0 < a / M by positivity)
    have h2 : (a / M)⁻¹ ≤ 1 / 8 := by rw [one_div]; exact inv_anti₀ (by norm_num) hEightLeADivM
    rw [e, Real.log_mul (by positivity) (by positivity)]
    linarith
  have hWindowSeparation : j₂ + (windowRadius (1 / 20) h₀ : ℤ) < j₃ - windowRadius (1 / 20) h₀ := by
    have : ((j₂ + windowRadius (1 / 20) h₀ : ℤ) : ℝ) < ((j₃ - windowRadius (1 / 20) h₀ : ℤ) : ℝ) := by
      push_cast
      by_contra hc
      push Not at hc
      have := mul_le_mul_of_nonneg_right hc hh.le
      rw [sub_mul, add_mul] at this
      linarith
    exact_mod_cast this
  have hJTwoNonneg : 0 ≤ j₂ := by
    have : (0 : ℝ) ≤ j₂ := by
      by_contra hc
      push Not at hc
      have := mul_neg_of_neg_of_pos hc hh
      linarith
    exact_mod_cast this
  have hj₂₃ : j₂ ≤ j₃ := by omega
  have hJTwoWindow : ∀ s : ℤ, j₂ - (windowRadius (1 / 20) h₀ : ℤ) ≤ s → s ≤ j₂ + windowRadius (1 / 20) h₀ →
      9 / 10 * M ≤ β' * Real.exp (s * h₀) ∧ β' * Real.exp (s * h₀) ≤ 10 / 9 * M := by
    intro s h1 h2
    have hDistConeLe : (j₂ : ℝ) - (windowRadius (1 / 20) h₀ : ℝ) ≤ s := by exact_mod_cast h1
    have h2' : (s : ℝ) ≤ (j₂ : ℝ) + (windowRadius (1 / 20) h₀ : ℝ) := by exact_mod_cast h2
    have m1 := mul_le_mul_of_nonneg_right hDistConeLe hh.le
    have hMeasureEq2 := mul_le_mul_of_nonneg_right h2' hh.le
    rw [sub_mul] at m1
    rw [add_mul] at hMeasureEq2
    exact mul_exp_within_ten_ninths hβ' hBetaExpLogM (by linarith) (by linarith)
  have hJThreeWindow : ∀ s : ℤ, j₃ - (windowRadius (1 / 20) h₀ : ℤ) ≤ s → s ≤ j₃ + windowRadius (1 / 20) h₀ →
      9 / 10 * a ≤ β' * Real.exp (s * h₀) ∧ β' * Real.exp (s * h₀) ≤ 10 / 9 * a := by
    intro s h1 h2
    have hDistConeLe : (j₃ : ℝ) - (windowRadius (1 / 20) h₀ : ℝ) ≤ s := by exact_mod_cast h1
    have h2' : (s : ℝ) ≤ (j₃ : ℝ) + (windowRadius (1 / 20) h₀ : ℝ) := by exact_mod_cast h2
    have m1 := mul_le_mul_of_nonneg_right hDistConeLe hh.le
    have hMeasureEq2 := mul_le_mul_of_nonneg_right h2' hh.le
    rw [sub_mul] at m1
    rw [add_mul] at hMeasureEq2
    exact mul_exp_within_ten_ninths hβ' hBetaExpLogA (by linarith) (by linarith)
  have hScaledExpMono : ∀ s t : ℤ, s ≤ t → β' * Real.exp (s * h₀) ≤ β' * Real.exp (t * h₀) := fun s t hst =>
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.2
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hst) hh.le)) hβ'.le
  have hpq : ∀ α : ℕ, ∃ p q : ℤ, α < A → (j₂ - (windowRadius (1 / 20) h₀ : ℤ) ≤ p ∧
      p ≤ j₂ + windowRadius (1 / 20) h₀ ∧ j₃ - (windowRadius (1 / 20) h₀ : ℤ) ≤ q ∧
      q ≤ j₃ + windowRadius (1 / 20) h₀ ∧ ∀ μ, 0 < μ → ((α : ℝ) + 1 ≤ A * cutoffFn μ ↔
        β' * Real.exp (p * h₀) ≤ μ ∧ μ < β' * Real.exp (q * h₀))) := by
    intro α
    by_cases hα : α < A
    · obtain ⟨p, q, h⟩ := exists_window_threshold_iff he hh hh' hβ' hWindowSeparation hα
      exact ⟨p, q, fun _ => h⟩
    · exact ⟨0, 0, fun h => absurd h hα⟩
  choose p q hpq using hpq
  obtain ⟨u, hu⟩ : ∃ u : ℕ → ℝ, ∀ α, u α = β' * Real.exp (p α * h₀) := ⟨_, fun _ => rfl⟩
  obtain ⟨v, hVEq⟩ : ∃ v : ℕ → ℝ, ∀ α, v α = β' * Real.exp (q α * h₀) := ⟨_, fun _ => rfl⟩
  have hu1 : ∀ α < A, 9 / 10 * M ≤ u α ∧ u α ≤ 10 / 9 * M := fun α hα => by
    rw [hu]; exact hJTwoWindow _ (hpq α hα).1 (hpq α hα).2.1
  have hv1 : ∀ α < A, 9 / 10 * a ≤ v α ∧ v α ≤ 10 / 9 * a := fun α hα => by
    rw [hVEq]; exact hJThreeWindow _ (hpq α hα).2.2.1 (hpq α hα).2.2.2.1
  have hI : ∀ α < A, ∀ μ, 0 < μ → ((α : ℝ) + 1 ≤ A * cutoffFn μ ↔ u α ≤ μ ∧ μ < v α) :=
    fun α hα μ hμ => by rw [hu, hVEq]; exact (hpq α hα).2.2.2.2 μ hμ
  have hVLower : ∀ α < A, β' * Real.exp (((j₃ - windowRadius (1 / 20) h₀ : ℤ) : ℝ) * h₀) ≤ v α :=
    fun α hα => by rw [hVEq]; exact hScaledExpMono _ _ (hpq α hα).2.2.1
  have hBetaLeU : ∀ α < A, g.β ≤ u α := fun α hα => by linarith [(hu1 α hα).1]
  have huv : ∀ α < A, u α ≤ v α := fun α hα => by linarith [(hu1 α hα).2, (hv1 α hα).1]
  have hUPos : ∀ α < A, 0 < u α := fun α hα => by linarith [hBetaLeU α hα]
  have hVPos : ∀ α < A, 0 < v α := fun α hα => by linarith [hBetaLeU α hα, huv α hα]
  obtain ⟨iA, hIAEq⟩ : ∃ iA : ℕ → ℕ, ∀ α, iA α = ⌈Real.log (u α / g.β) / g.η⌉₊ := ⟨_, fun _ => rfl⟩
  obtain ⟨tA, htA⟩ : ∃ tA : ℕ → ℕ, ∀ α, tA α = ⌈Real.log (v α / g.β) / g.η⌉₊ := ⟨_, fun _ => rfl⟩
  have hU : ∀ α < A, u α ≤ g.β * Real.exp (iA α * g.η) ∧
      g.β * Real.exp (iA α * g.η) < u α * Real.exp g.η :=
    fun α hα => by rw [hIAEq]; exact exp_log_ceil_bounds hBetaPos (hBetaLeU α hα) hEtaPos
  have hV : ∀ α < A, v α ≤ g.β * Real.exp (tA α * g.η) ∧
      g.β * Real.exp (tA α * g.η) < v α * Real.exp g.η :=
    fun α hα => by rw [htA]; exact exp_log_ceil_bounds hBetaPos (le_trans (hBetaLeU α hα) (huv α hα)) hEtaPos
  have hIALeUpperIndex : ∀ α < A, iA α ≤ tA α := fun α hα => by
    rw [hIAEq, htA]; exact ceil_log_div_mono hBetaPos (hUPos α hα) (huv α hα) hEtaPos
  have hUpperIndexLeK : ∀ α < A, tA α ≤ g.K := fun α hα => by
    rw [htA]; exact ceil_log_div_le_of_le_exp hBetaPos (hVPos α hα) hEtaPos (by linarith [(hv1 α hα).2])
  have hx : ∀ μ, cutoffFn μ ∈ Set.Icc 0 1 := logWindowWeight_mem_unit he hh hh' j₂ j₃
  have hMuEstimate : ∀ μ, 0 < μ → 0 < cutoffFn μ → cutoffFn μ < 1 →
      (β' * Real.exp (((j₂ - windowRadius (1 / 20) h₀ : ℤ) : ℝ) * h₀) ≤ μ ∧
        μ ≤ β' * Real.exp (((j₂ + windowRadius (1 / 20) h₀ : ℤ) : ℝ) * h₀)) ∨
      (β' * Real.exp (((j₃ - windowRadius (1 / 20) h₀ : ℤ) : ℝ) * h₀) ≤ μ ∧
        μ ≤ β' * Real.exp (((j₃ + windowRadius (1 / 20) h₀ : ℤ) : ℝ) * h₀)) := by
    intro μ hμ h0 h1
    rcases support_logWindowWeight he hh hh' hβ' j₂ j₃ hμ h0 h1 with h | h
    · exact Or.inl ⟨h.1, h.2.le⟩
    · exact Or.inr ⟨h.1, h.2.le⟩
  have hP₁ : 0 < β' * Real.exp (((j₂ - windowRadius (1 / 20) h₀ : ℤ) : ℝ) * h₀) := by positivity
  have hP₂ : 0 < β' * Real.exp (((j₃ - windowRadius (1 / 20) h₀ : ℤ) : ℝ) * h₀) := by positivity
  have hJTwoEndpointLe := hScaledExpMono (j₂ - windowRadius (1 / 20) h₀) (j₂ + windowRadius (1 / 20) h₀) (by omega)
  have hJThreeEndpointLe := hScaledExpMono (j₃ - windowRadius (1 / 20) h₀) (j₃ + windowRadius (1 / 20) h₀) (by omega)
  have hLogWindowDifference : ∀ s : ℤ, Real.log (β' * Real.exp (((s + windowRadius (1 / 20) h₀ : ℤ) : ℝ) * h₀)) -
      Real.log (β' * Real.exp (((s - windowRadius (1 / 20) h₀ : ℤ) : ℝ) * h₀)) ≤ 1 := by
    intro s
    rw [log_mul_exp hβ', log_mul_exp hβ']
    push_cast
    linarith
  have hAMulEtaNonneg : (0 : ℝ) ≤ A * g.η := by positivity
  refine ⟨iA, tA, ?_, ?_, ?_, ?_, ?_⟩
  · intro α hα
    have hFourFifthsEq : (0.8 : ℝ) = 4 / 5 := by norm_num
    have hThirteenTenthsEq : (1.3 : ℝ) = 13 / 10 := by norm_num
    rw [hFourFifthsEq, hThirteenTenthsEq]
    have hUUpperMulExp := mul_le_mul_of_nonneg_right (hu1 α hα).2 (Real.exp_pos g.η).le
    have hae := mul_le_mul_of_nonneg_right (hv1 α hα).2 (Real.exp_pos g.η).le
    have hMExpEtaNonneg : 0 ≤ M * Real.exp g.η := by positivity
    have hAExpEtaNonneg : 0 ≤ a * Real.exp g.η := by positivity
    refine ⟨hIALeUpperIndex α hα, hUpperIndexLeK α hα, ?_, ?_, ?_, ?_⟩
    · linarith [(hu1 α hα).1, (hU α hα).1]
    · linarith [(hU α hα).2]
    · linarith [(hv1 α hα).1, (hV α hα).1]
    · linarith [(hV α hα).2]
  · refine le_trans (sum_integral_ramp_sq_err_le g (φ := cutoffFn) (measurable_logWindowWeight _ _ _ _ _ _) hx hMuEstimate hP₁ hP₂
      hJTwoEndpointLe hJThreeEndpointLe u v iA tA hI hUPos hVPos hU hV hIALeUpperIndex) ?_
    linarith [hLogWindowDifference j₂, hLogWindowDifference j₃]
  · refine integral_profile_le_band_sum g hx (fun μ hμ => ?_) (by linarith) (fun μ hμ h0 => ?_) u v tA hI
      (fun α hα => (hV α hα).1)
    · show logWindowWeight e (1 / 20) h₀ β' j₂ j₃ μ = 0
      rw [logWindowWeight, if_neg (not_lt.2 hμ)]
    · have h1 := lt_of_logWindowWeight_pos he hh hβ' j₂ j₃ hμ h0
      have h2 := (hJThreeWindow (j₃ + windowRadius (1 / 20) h₀) (by omega) le_rfl).2
      linarith
  · refine le_trans (leaf_discrepancy_sum_le g (φ := cutoffFn) (ψ := weightFn3) (measurable_logWindowWeight _ _ _ _ _ _) hx
      hMuEstimate hP₁ hP₂ hJTwoEndpointLe hJThreeEndpointLe u v iA hI hUPos hU hGridLowerBound ?_) ?_
    · intro μ hμ
      have hμ0 : 0 < μ := by linarith
      by_cases hR : μ < β' * Real.exp (((j₃ - windowRadius (1 / 20) h₀ : ℤ) : ℝ) * h₀)
      · left
        refine ⟨logWindowWeight_complement he hh hh' hβ' hJTwoNonneg hj₂₃ hμ0 ?_ hR, fun α hα => lt_of_lt_of_le hR (hVLower α hα)⟩
        have e1 : Real.exp (((windowRadius (1 / 20) h₀ : ℤ) : ℝ) * h₀) ≤ 10 / 9 :=
          exp_le_ten_ninths (by push_cast; linarith)
        have := mul_le_mul_of_nonneg_left e1 hβ'.le
        linarith
      · right
        push Not at hR
        refine ⟨logWindowWeight_eq_zero_above he hh hβ' j₂ hμ0 (le_trans (hScaledExpMono _ _ (by omega)) hR), fun α hα => ?_⟩
        have h1 := (hU α hα).2
        have h2 := mul_le_mul (hu1 α hα).2 hExpEtaLe (Real.exp_pos _).le (by positivity)
        have h3 := (hJThreeWindow (j₃ - windowRadius (1 / 20) h₀) le_rfl (by omega)).1
        linarith
    · linarith [hLogWindowDifference j₂, hLogWindowDifference j₃]
  · intro μ hμ
    refine logWindowWeight_eq_zero_below he hh hβ' j₂ ?_
    have e1 : 9 / 10 ≤ Real.exp (((-(windowRadius (1 / 20) h₀ : ℤ) : ℤ) : ℝ) * h₀) :=
      nine_tenths_le_exp (by push_cast; linarith)
    have := mul_le_mul_of_nonneg_left e1 hβ'.le
    linarith

end ZeroEstimates
