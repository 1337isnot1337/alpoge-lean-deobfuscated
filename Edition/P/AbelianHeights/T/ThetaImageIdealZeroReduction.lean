/- Reading edition
Evaluates the theta map at the base point and monomials times variables, then combines
prior inputs to show zeros of the theta vanishing ideal satisfying nondegeneracy lie in
the theta image.
-/

module

public import P.AbelianHeights.P.PerturbedThetaLocalStatements

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open MvPolynomial

variable {g : ℕ}

private theorem theta_pair_image_subset_zero_locus (g M : ℕ) :
    thetaPointImage g M ⊆ zeroLocus ℂ (thetaImageVanishingIdeal g M) :=
  fun x hx _ hp => (mem_vanishingIdeal_iff.1 hp) x hx

private theorem theta_map_at_base (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (z₀ : Fin g → ℂ) :
    perturbedThetaMap M τ (0, z₀, 1, 1) = thetaConstantsAndValues M τ z₀ := by
  have h0 : perturbedPeriod τ 0 = τ := by simp [perturbedPeriod]
  simp only [perturbedThetaMap, scaledThetaConstantsAndValues, h0, one_smul]
  rfl

private theorem eval_monomial_times_var {M : ℕ} (T : Finset (ThetaCharacteristic g M)) (c : ThetaCharacteristic g M)
    (x : ThetaCharacteristic g M ⊕ ThetaCharacteristic g M → ℂ) :
    eval x (rename Sum.inl (characteristicMonomial T) * X (Sum.inr c)) =
      eval (fun c' => x (Sum.inl c')) (characteristicMonomial T) * x (Sum.inr c) := by
  rw [eval_mul, eval_rename, eval_X]
  rfl

theorem theta_ideal_zero_reduction : LocalPresentationsFromInputs := by
  intro hExistsT hPrime hAnalyticInput hCoverData hHomogeneousAux g
  obtain ⟨M₁, hM₁, hI⟩ := hAnalyticInput g
  obtain ⟨M₂, hM₂, hC⟩ := hCoverData g
  refine ⟨4 * M₁ * M₂, by positivity, fun M hM hdvd τ z₀ hτ hz₀ => ?_⟩
  have h4 : 4 ∣ M := ((dvd_mul_right 4 M₁).mul_right M₂).trans hdvd
  have h1 : M₁ ∣ M := ((dvd_mul_left M₁ 4).mul_right M₂).trans hdvd
  have h2 : M₂ ∣ M := (dvd_mul_left M₂ (4 * M₁)).trans hdvd
  obtain ⟨T, hT, hχ⟩ := hExistsT g M hM h4 τ hτ
  obtain ⟨c, hc⟩ := hz₀
  have hp : thetaConstantsAndValues M τ z₀ ∈ zeroLocus ℂ (thetaImageVanishingIdeal g M) := by
    refine theta_pair_image_subset_zero_locus g M ⟨τ, hτ, z₀, 1, 1, ?_⟩
    simp only [one_smul]
    rfl
  have hEvalProductNeZero : eval (thetaConstantsAndValues M τ z₀) (rename Sum.inl (characteristicMonomial T) * X (Sum.inr c)) ≠ 0 := by
    rw [eval_monomial_times_var]
    exact mul_ne_zero hχ hc
  obtain ⟨ε, hε, hS, hsmooth, hinj⟩ := hI M hM h1 τ z₀ hτ
  have hV : IsOpen (Metric.ball (0 : SymmetricIndex g → ℂ) ε ×ˢ
      (Set.univ : Set ((Fin g → ℂ) × ℂ × ℂ))) :=
    Metric.isOpen_ball.prod isOpen_univ
  have hw₀ : ((0, z₀, 1, 1) : (SymmetricIndex g → ℂ) × (Fin g → ℂ) × ℂ × ℂ) ∈
      Metric.ball (0 : SymmetricIndex g → ℂ) ε ×ˢ (Set.univ : Set ((Fin g → ℂ) × ℂ × ℂ)) :=
    ⟨Metric.mem_ball_self hε, trivial⟩
  have hmaps : ∀ w ∈ Metric.ball (0 : SymmetricIndex g → ℂ) ε ×ˢ
      (Set.univ : Set ((Fin g → ℂ) × ℂ × ℂ)),
      perturbedThetaMap M τ w ∈ zeroLocus ℂ (thetaImageVanishingIdeal g M) := fun w hw =>
    theta_pair_image_subset_zero_locus g M
      ⟨perturbedPeriod τ w.1, hS w.1 (mem_ball_zero_iff.1 hw.1), w.2.1, w.2.2.1, w.2.2.2, rfl⟩
  obtain ⟨d, 𝒢, h𝒢, hD⟩ := hHomogeneousAux _ (thetaImageVanishingIdeal g M) (hPrime g M hM)
    (rename Sum.inl (characteristicMonomial T) * X (Sum.inr c)) (thetaConstantsAndValues M τ z₀) hp hEvalProductNeZero _
    (perturbedThetaMap M τ) _ _ hV hw₀ hsmooth hinj (theta_map_at_base M τ z₀) hmaps
    (hC M hM h2 τ z₀ hτ ⟨c, hc⟩)
  refine ⟨d, 𝒢, rename Sum.inl (characteristicMonomial T) * X (Sum.inr c), h𝒢, fun x hx hxh => ?_, hD⟩
  rw [eval_monomial_times_var] at hxh
  exact ⟨hx, ⟨T, hT, left_ne_zero_of_mul hxh⟩, ⟨c, right_ne_zero_of_mul hxh⟩⟩

end ArithmeticCore.AbelianHeights2
