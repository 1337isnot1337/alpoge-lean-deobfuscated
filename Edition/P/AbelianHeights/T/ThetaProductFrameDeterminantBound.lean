/- Reading edition
Bounds products of selected theta constants times powers of the theta vector norm by
powers of frame Jacobian determinants, using rescaling invariance under reduction for
reduced Siegel matrices.
-/

module
public import P.AbelianHeights.T.ThetaLowerBoundOnSiegelDomain
public import P.AbelianHeights.T.ThetaConstantDecayBounds
public import P.AbelianHeights.T.ThetaFrameIntegralDependence

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open Matrix Complex

variable {g : ℕ}

theorem card_contact_derivation_frame_two (g : ℕ) : Fintype.card (ThetaCharacteristic g 2) = 4 ^ g := by
  simp only [ThetaCharacteristic, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, ← mul_pow]
  norm_num

theorem exists_theta_product_frame_bound (g : ℕ) {c : ℝ} (hc : 0 < c) (T r : ℕ) :
    ∃ M₀ : ℕ, ∀ M : ℕ, 0 < M → M₀ ≤ M → 4 ∣ M → ∃ C : ℝ, ∀ τ : Matrix (Fin g) (Fin g) ℂ, IsReducedSiegel c τ →
      ∀ σ : ThetaCharacteristic g 2 → ThetaCharacteristic g M, IsThetaResidueSelector σ →
        ‖selectedThetaConstantProduct M τ σ‖ * ‖thetaConstant M τ‖ ^ r ≤ C * ‖thetaFrameDeterminant M τ‖ ^ T := by
  obtain ⟨M₁, K, hK, hDecay⟩ := theta_lower_bound_large_level g hc
  obtain ⟨C₂, hθ⟩ := thetaConstant_norm_bounded g hc
  obtain ⟨C₁, c', hc', hχ⟩ := thetaProduct_exponential_decay g hc
  refine ⟨max M₁ ⌈K * T / c'⌉₊, fun M hM hThreshold7 h4 => ?_⟩
  obtain ⟨C₃, hC3Pos, hW⟩ := hDecay M (le_trans (le_max_left _ _) hThreshold7)
  have hRatioLe : K * T / (M : ℝ) ^ 2 ≤ c' := by
    have h1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
    have h2 : K * T / c' ≤ M :=
      (Nat.le_ceil _).trans (by exact_mod_cast le_trans (le_max_right _ _) hThreshold7)
    have h3 : c' * (M : ℝ) ≤ c' * (M : ℝ) ^ 2 := mul_le_mul_of_nonneg_left (by nlinarith) hc'.le
    rw [div_le_iff₀ hc'] at h2
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  refine ⟨max C₁ 0 * max C₂ 0 ^ r / C₃ ^ T, fun τ hτ σ hσ => ?_⟩
  have ht : 0 ≤ imaginaryTrace2 τ := Finset.sum_nonneg fun j _ => hc.le.trans (hτ.2.2.1 j)
  have hExpLe : Real.exp (-c' * imaginaryTrace2 τ) ≤ Real.exp (-K * imaginaryTrace2 τ / M ^ 2) ^ T := by
    rw [← Real.exp_nat_mul, Real.exp_le_exp]
    have : (T : ℝ) * (-K * imaginaryTrace2 τ / M ^ 2) = -(K * T / M ^ 2) * imaginaryTrace2 τ := by ring
    rw [this]
    nlinarith [mul_le_mul_of_nonneg_right hRatioLe ht]
  have hχ' : ‖selectedThetaConstantProduct M τ σ‖ ≤ max C₁ 0 * Real.exp (-c' * imaginaryTrace2 τ) :=
    (hχ M hM h4 τ hτ σ hσ).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
  have hThetaPowBound : ‖thetaConstant M τ‖ ^ r ≤ max C₂ 0 ^ r :=
    pow_le_pow_left₀ (norm_nonneg _) ((hθ M τ hτ).trans (le_max_left _ _)) r
  have hW' : (C₃ * Real.exp (-K * imaginaryTrace2 τ / M ^ 2)) ^ T ≤ ‖thetaFrameDeterminant M τ‖ ^ T :=
    pow_le_pow_left₀ (by positivity) (hW τ hτ) T
  have hC₁ : 0 ≤ max C₁ 0 := le_max_right _ _
  have hC₂ : 0 ≤ max C₂ 0 := le_max_right _ _
  have hCThreePowPos : 0 < C₃ ^ T := pow_pos hC3Pos T
  calc ‖selectedThetaConstantProduct M τ σ‖ * ‖thetaConstant M τ‖ ^ r
      ≤ max C₁ 0 * Real.exp (-c' * imaginaryTrace2 τ) * max C₂ 0 ^ r :=
        mul_le_mul hχ' hThetaPowBound (by positivity) (mul_nonneg hC₁ (Real.exp_pos _).le)
    _ ≤ max C₁ 0 * Real.exp (-K * imaginaryTrace2 τ / M ^ 2) ^ T * max C₂ 0 ^ r := by gcongr
    _ = max C₁ 0 * max C₂ 0 ^ r / C₃ ^ T * (C₃ * Real.exp (-K * imaginaryTrace2 τ / M ^ 2)) ^ T := by
        rw [mul_pow]; field_simp
    _ ≤ max C₁ 0 * max C₂ 0 ^ r / C₃ ^ T * ‖thetaFrameDeterminant M τ‖ ^ T :=
        mul_le_mul_of_nonneg_left hW' (by positivity)

theorem IsThetaResidueSelector.conj {M : ℕ} {σ : ThetaCharacteristic g 2 → ThetaCharacteristic g M} (hσ : IsThetaResidueSelector σ)
    (e : Equiv.Perm (ThetaCharacteristic g M)) (e' : Equiv.Perm (ThetaCharacteristic g 2))
    (he : ∀ a s, MatchesHalfLevelResidue a s → MatchesHalfLevelResidue (e a) (e' s)) :
    IsThetaResidueSelector fun s => e (σ (e'.symm s)) := fun s => by
  have h := he _ _ (hσ (e'.symm s))
  rwa [Equiv.apply_symm_apply] at h

theorem theta_product_norm_rescale {M : ℕ} {τ τ' : Matrix (Fin g) (Fin g) ℂ} {μ : ℝ}
    (e : Equiv.Perm (ThetaCharacteristic g M)) (e' : Equiv.Perm (ThetaCharacteristic g 2))
    (hθ : ∀ a, ‖thetaConstant M τ a‖ = μ * ‖thetaConstant M τ' (e a)‖)
    (σ : ThetaCharacteristic g 2 → ThetaCharacteristic g M) :
    ‖selectedThetaConstantProduct M τ σ‖ = μ ^ 4 ^ g * ‖selectedThetaConstantProduct M τ' fun s => e (σ (e'.symm s))‖ := by
  rw [selectedThetaConstantProduct, selectedThetaConstantProduct, norm_prod, norm_prod, Finset.prod_congr rfl fun s _ => hθ (σ s),
    Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, card_contact_derivation_frame_two]
  congr 1
  exact Fintype.prod_equiv e' _ _ fun s => by rw [Equiv.symm_apply_apply]

theorem norm_le_of_pointwise_scaled {ι ι' : Type*} [Fintype ι] [Fintype ι'] {x : ι → ℂ} {y : ι' → ℂ} {μ : ℝ}
    (hμ : 0 ≤ μ) (e : ι → ι') (h : ∀ a, ‖x a‖ = μ * ‖y (e a)‖) : ‖x‖ ≤ μ * ‖y‖ :=
  (pi_norm_le_iff_of_nonneg (mul_nonneg hμ (norm_nonneg _))).2 fun a => by
    rw [h a]; exact mul_le_mul_of_nonneg_left (norm_le_pi_norm _ _) hμ

theorem frame_det_norm_rescale_le {M : ℕ} {τ τ' : Matrix (Fin g) (Fin g) ℂ} {μ : ℝ} (hμ : 0 < μ)
    (e : Equiv.Perm (ThetaCharacteristic g M))
    (hW : ∀ f : Frame g M, ‖thetaFrameDeterminant M τ f‖ = μ ^ thetaFrameExponent g * ‖thetaFrameDeterminant M τ' (e ∘ f)‖) :
    μ ^ thetaFrameExponent g * ‖thetaFrameDeterminant M τ'‖ ≤ ‖thetaFrameDeterminant M τ‖ := by
  have hk : 0 < μ ^ thetaFrameExponent g := pow_pos hμ _
  rw [← le_div_iff₀' hk]
  refine (pi_norm_le_iff_of_nonneg (div_nonneg (norm_nonneg _) hk.le)).2 fun f => ?_
  rw [le_div_iff₀' hk]
  have hf : e ∘ (e.symm ∘ f) = f := funext fun x => e.apply_symm_apply (f x)
  have h := hW (e.symm ∘ f)
  rw [hf] at h
  rw [← h]
  exact norm_le_pi_norm _ _
theorem theta_product_bound_of_reduction (h : thetaReductionScaling) (g T r : ℕ) (hr : 4 ^ g + r = thetaFrameExponent g * T) :
    ∃ M₀ : ℕ, ∀ M : ℕ, 0 < M → M₀ ≤ M → 4 ∣ M → ∃ C : ℝ, ∀ τ : Matrix (Fin g) (Fin g) ℂ, sourceSiegel τ →
      ∀ σ : ThetaCharacteristic g 2 → ThetaCharacteristic g M, IsThetaResidueSelector σ →
        ‖selectedThetaConstantProduct M τ σ‖ * ‖thetaConstant M τ‖ ^ r ≤ C * ‖thetaFrameDeterminant M τ‖ ^ T := by
  obtain ⟨c, hc, hDecayBound⟩ := h g
  obtain ⟨M₀, hThreshold7⟩ := exists_theta_product_frame_bound g hc T r
  refine ⟨M₀, fun M hM hTauCond h4 => ?_⟩
  obtain ⟨C, hC⟩ := hThreshold7 M hM hTauCond h4
  refine ⟨max C 0, fun τ hτ σ hσ => ?_⟩
  obtain ⟨τ', μ, e, e', hτ', hμ, he, hθ, hW⟩ := hDecayBound M hM h4 τ hτ
  have hχ := theta_product_norm_rescale e e' hθ σ
  have hThetaCompare : ‖thetaConstant M τ‖ ^ r ≤ μ ^ r * ‖thetaConstant M τ'‖ ^ r := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_le_of_pointwise_scaled hμ.le e hθ) r
  have hPowCompare : (μ ^ thetaFrameExponent g * ‖thetaFrameDeterminant M τ'‖) ^ T ≤ ‖thetaFrameDeterminant M τ‖ ^ T :=
    pow_le_pow_left₀ (mul_nonneg (pow_pos hμ _).le (norm_nonneg _)) (frame_det_norm_rescale_le hμ e hW) T
  have hMaxNonneg : 0 ≤ max C 0 := le_max_right _ _
  have hBoundMax := (hC τ' hτ' _ (hσ.conj e e' he)).trans
    (mul_le_mul_of_nonneg_right (le_max_left C 0) (pow_nonneg (norm_nonneg (thetaFrameDeterminant M τ')) T))
  have hMuPowNonneg : 0 ≤ μ ^ 4 ^ g := (pow_pos hμ _).le
  have hMuPowTNonneg : 0 ≤ μ ^ (thetaFrameExponent g * T) := (pow_pos hμ _).le
  calc ‖selectedThetaConstantProduct M τ σ‖ * ‖thetaConstant M τ‖ ^ r
      ≤ μ ^ 4 ^ g * ‖selectedThetaConstantProduct M τ' fun s => e (σ (e'.symm s))‖ *
          (μ ^ r * ‖thetaConstant M τ'‖ ^ r) := by
        rw [hχ]; exact mul_le_mul_of_nonneg_left hThetaCompare (mul_nonneg hMuPowNonneg (norm_nonneg _))
    _ = μ ^ (thetaFrameExponent g * T) *
          (‖selectedThetaConstantProduct M τ' fun s => e (σ (e'.symm s))‖ * ‖thetaConstant M τ'‖ ^ r) := by
        rw [← hr, pow_add]; ring
    _ ≤ μ ^ (thetaFrameExponent g * T) * (max C 0 * ‖thetaFrameDeterminant M τ'‖ ^ T) :=
        mul_le_mul_of_nonneg_left hBoundMax hMuPowTNonneg
    _ = max C 0 * (μ ^ thetaFrameExponent g * ‖thetaFrameDeterminant M τ'‖) ^ T := by
        rw [pow_mul, mul_pow]; ring
    _ ≤ max C 0 * ‖thetaFrameDeterminant M τ‖ ^ T := mul_le_mul_of_nonneg_left hPowCompare hMaxNonneg

end ArithmeticCore.AbelianHeights2
