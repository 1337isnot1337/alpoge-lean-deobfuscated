/- Reading edition
Proves the truncated tensor-power binomial term is homogeneous under scaling, and
transfers uniform approximation through a binomial split of addresses with bound increased
by 3S³⁰ and error by 3/S.
-/

module

public import P.Zeta.U.UniformApproximationTransferLemmas

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField

noncomputable section

namespace ZetaTheory.GridApproximation.UniformApproxTransfer

open ZetaTheory.GridApproximation ZeroEstimates ZeroEstimates.Field ZeroEstimates.Field.Quantitative2 AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone

theorem tensorPowBinomTerm_smul (c t : ℝ≥0) (j : ℕ) (x : ℝ≥0) : tensorPowBinomTerm (c * t) j (c * x) = c * tensorPowBinomTerm t j x := by
  unfold tensorPowBinomTerm
  rw [show (j : ℝ≥0) * (c * t) = c * (j * t) by ring, ← mul_tsub, mul_min_of_nonneg _ _ (by positivity)]

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

open Classical in
theorem hasUniformApprox_binomial_split {w : Setup2 L} {ω : PrimeWeights2} {S G : ℝ} (hreg : w.GrowthScale ω S G) {n r : ℕ} {σ : Type}
    [Fintype σ] {A : Nat.Primes → σ × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} (hA : HasUniformProfileBounds ω S n A) {s : ℝ≥0}
    (hs : 2 * (s : ℝ) ≤ S) (hcard : (2 : ℝ) ^ (r + 2) * (Fintype.card (σ × (L ≃ₐ[ℚ] L)) : ℝ) ≤ S)
    {Q₀ Q₁ Q₂ : σ → ℕ} [∀ α, NeZero (Q₀ α)] [∀ α, NeZero (Q₁ α)] [∀ α, NeZero (Q₂ α)]
    (hQZeroSize : w.SizeParams ω S n Q₀) (hQ₁ : w.SizeParams ω S n Q₁) (hQ₂ : w.SizeParams ω S n Q₂)
    (hPairZeroOne : ∀ α, (Q₁ α : ℝ) * S ^ 20 ≤ Q₀ α) (h12 : ∀ α, (Q₂ α : ℝ) * S ^ 20 ≤ Q₁ α)
    (hCardPowLeQTwo : ∀ α, ∀ P ∈ ω.S, (Fintype.card w.D : ℝ) * (P : ℝ) ^ n * S ^ 20 ≤ Q₂ α) {B e : ℝ} (hB : B + S ^ 30 ≤ G) (he : e + 1 / S ≤ 1)
    (h : HasUniformApprox w ω S n (fun P (i : (σ × Fin (2 ^ r)) × (L ≃ₐ[ℚ] L)) m μ =>
      tensorPowBinomTerm (2 * s) i.1.2 (A P (i.1.1, i.2) m μ)) (fun i => Q₀ i.1) B e) :
    HasUniformApprox w ω S n (fun P (i : (σ × Fin (2 ^ (r + 1))) × (L ≃ₐ[ℚ] L)) m μ =>
      tensorPowBinomTerm s i.1.2 (A P (i.1.1, i.2) m μ)) (fun i => Q₂ i.1) (B + 3 * S ^ 30) (e + 3 / S) := by
  have hS : (100 : ℝ) ≤ S := hreg.1.1
  have hS0 : (0 : ℝ) < S := by linarith
  have hG : (0 : ℝ) ≤ G := le_trans (by positivity) hreg.1.2.1
  have hSPowThirtyNonneg : (0 : ℝ) ≤ S ^ 30 := by positivity
  have hOneDivSNonneg : (0 : ℝ) ≤ 1 / S := by positivity
  have hs0 : (0 : ℝ) ≤ s := s.2
  set c : ℝ := (Fintype.card (σ × (L ≃ₐ[ℚ] L)) : ℝ) with hc
  have hc0 : 0 ≤ c := Nat.cast_nonneg _
  have hpr : (0 : ℝ) ≤ 2 ^ r * c := by positivity
  have h4 : (2 : ℝ) ^ (r + 2) * c = 4 * (2 ^ r * c) := by ring
  have hIndexCardEq : (Fintype.card ((σ × Fin (2 ^ r)) × (L ≃ₐ[ℚ] L)) : ℝ) = 2 ^ r * c := by
    rw [hc]
    simp only [Fintype.card_prod, Fintype.card_fin]
    push_cast
    ring
  have hF : HasUniformProfileBounds ω S n fun P (i : (σ × Fin (2 ^ r)) × (L ≃ₐ[ℚ] L)) m μ =>
      tensorPowBinomTerm (2 * s) i.1.2 (A P (i.1.1, i.2) m μ) := by
    refine ⟨fun P hP => ⟨fun i => ((hA.1 P hP).1 (i.1.1, i.2)).tensorPowBinomTerm _ _, fun i m μ => ?_⟩, ?_, hA.2.2⟩
    · have := NNReal.coe_le_coe.2 (tensor_pow_binom_term_le (2 * s) i.1.2 (A P (i.1.1, i.2) m μ))
      push_cast at this
      linarith
    · rw [hIndexCardEq]
      linarith
  have hTwiceIndexCardLeS : 2 * (Fintype.card ((σ × Fin (2 ^ r)) × (L ≃ₐ[ℚ] L)) : ℝ) ≤ S := by
    rw [hIndexCardEq]
    linarith
  have hCardDPowScaleLeQOne : ∀ α : σ × Fin (2 ^ r), ∀ P ∈ ω.S, (Fintype.card w.D : ℝ) * (P : ℝ) ^ n * S ^ 20 ≤ Q₁ α.1 := by
    intro α P hP
    have hOneLeSPowTwenty : (1 : ℝ) ≤ S ^ 20 := one_le_pow₀ (by linarith)
    have := h12 α.1
    have := hCardPowLeQTwo α.1 P hP
    have : (Q₂ α.1 : ℝ) ≤ Q₂ α.1 * S ^ 20 := le_mul_of_one_le_right (Nat.cast_nonneg _) hOneLeSPowTwenty
    linarith
  have hSmallSLeS : (s : ℝ) ≤ S := by linarith
  have hBLeThreeG : B ≤ 3 * G := by linarith
  have hELeFiveHalves : e ≤ 5 / 2 := by linarith
  have h1 := HasUniformApprox.split hreg hF hTwiceIndexCardLeS (q := fun i => Q₀ i.1) (q' := fun i => Q₁ i.1) (fun i => hQZeroSize i.1)
    (fun i => hQ₁ i.1) (fun i => hPairZeroOne i.1) hCardDPowScaleLeQOne (θ := s) hSmallSLeS hBLeThreeG hELeFiveHalves h
  have hF₁ := uniform_bounds_split_profiles hF hTwiceIndexCardLeS s
  have hDoubleCardLeS : 2 * (Fintype.card (((σ × Fin (2 ^ r)) ⊕ (σ × Fin (2 ^ r))) × (L ≃ₐ[ℚ] L)) : ℝ) ≤ S := by
    have : (Fintype.card (((σ × Fin (2 ^ r)) ⊕ (σ × Fin (2 ^ r))) × (L ≃ₐ[ℚ] L)) : ℝ) =
        2 * Fintype.card ((σ × Fin (2 ^ r)) × (L ≃ₐ[ℚ] L)) := by
      simp only [Fintype.card_prod, Fintype.card_sum]
      push_cast
      ring
    rw [this, hIndexCardEq]
    linarith
  have hfst : ∀ x : (σ × Fin (2 ^ r)) ⊕ (σ × Fin (2 ^ r)),
      (sumProdFinTwoPowEquiv σ r x).1 = Sum.elim (fun i => i.1) (fun i => i.1) x := by
    rintro (⟨α, j⟩ | ⟨α, j⟩) <;> simp [addressSplit_inl, addressSplit_inr]
  have hSumModuli : w.SizeParams ω S n (Sum.elim (fun i : σ × Fin (2 ^ r) => Q₀ i.1) fun i : σ × Fin (2 ^ r) => Q₁ i.1) := by
    rintro (x | x)
    exacts [hQZeroSize x.1, hQ₁ x.1]
  have hQTwoScaledLe : ∀ x, ((Q₂ (sumProdFinTwoPowEquiv σ r x).1 : ℕ) : ℝ) * S ^ 20 ≤
      (Sum.elim (fun i : σ × Fin (2 ^ r) => Q₀ i.1) (fun i : σ × Fin (2 ^ r) => Q₁ i.1) x : ℕ) := by
    intro x
    rw [hfst x]
    rcases x with x | x
    · have hOneLeSPowTwenty : (1 : ℝ) ≤ S ^ 20 := one_le_pow₀ (by linarith)
      have := h12 x.1
      have := hPairZeroOne x.1
      have : (Q₁ x.1 : ℝ) ≤ Q₁ x.1 * S ^ 20 := le_mul_of_one_le_right (Nat.cast_nonneg _) hOneLeSPowTwenty
      simp only [Sum.elim_inl]
      linarith
    · exact h12 x.1
  have h2 := HasUniformApprox.of_smaller_moduli hreg hF₁ hDoubleCardLeS hSumModuli (q' := fun x : (σ × Fin (2 ^ r)) ⊕ (σ × Fin (2 ^ r)) => Q₂ (sumProdFinTwoPowEquiv σ r x).1) (fun x => hQ₂ _) hQTwoScaledLe
    (fun x => hCardPowLeQTwo _) (by linarith) (by linarith) h1
  have h3 := hasUniformApprox_reindex hF₁ (sumProdFinTwoPowEquiv σ r) (q' := fun i => Q₂ i.1) h2
  have key : ∀ P (x : (σ × Fin (2 ^ r)) ⊕ (σ × Fin (2 ^ r))) (τ : L ≃ₐ[ℚ] L) m μ,
      Sum.elim (fun α (j : ℕ) μ => min (tensorPowBinomTerm (2 * s) α.2 (A P (α.1, τ) j μ)) s)
        (fun α (j : ℕ) μ => tensorPowBinomTerm (2 * s) α.2 (A P (α.1, τ) j μ) - s) x m μ =
      tensorPowBinomTerm s (sumProdFinTwoPowEquiv σ r x).2 (A P ((sumProdFinTwoPowEquiv σ r x).1, τ) m μ) := by
    rintro P (⟨α, j⟩ | ⟨α, j⟩) τ m μ
    · simp only [Sum.elim_inl, addressSplit_inl, dyadic_interleave_inl_val, ramp_double_min_eq]
    · simp only [Sum.elim_inr, addressSplit_inr, dyadic_interleave_inr_val, ramp_double_sub_eq]
  refine hasUniformApprox_mono (hasUniformApprox_congr h3 fun P _ => ?_) (by linarith) (by
    have : (3 : ℝ) / S = 1 / S + 2 / S := by ring
    linarith)
  funext i m μ
  obtain ⟨k, τ⟩ := i
  have := key P ((sumProdFinTwoPowEquiv σ r).symm k) τ m μ
  rw [Equiv.apply_symm_apply] at this
  exact this

end ZetaTheory.GridApproximation.UniformApproxTransfer
