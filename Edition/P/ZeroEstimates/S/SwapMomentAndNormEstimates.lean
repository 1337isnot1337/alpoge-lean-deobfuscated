/- Reading edition
Relates extended profile moments to slot weights and uses these identities to bound
reduced squared norms, their changes under swaps, and Gram pairings.
-/

module
public import P.ZeroEstimates.S.ShiftedModelSwapData
public import P.ZeroEstimates.S.ShiftedModelReductionInvariance
public import P.ZeroEstimates.B.BinaryBandProfileValues
public import P.ZeroEstimates.B.BandProfileWeightBounds
public import P.ZeroEstimates.S.SecondShiftedModelAtZero
public import P.ZeroEstimates.S.SwapMomentGramEstimates

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal BigOperators NumberField

namespace ZeroEstimates.Field.Quantitative2.LowerBound

open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone LocalModels ZeroEstimates ZeroEstimates.Field ZeroEstimates.Field.Quantitative2 ZeroEstimates.Field.Quantitative2.LowerBound.HeightEstimates14

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace Smallness

theorem galoisMomentSum_extendProfile (sc : InfiniteDepthScaling) {κ ν : Type} (pos : κ → ν) (σ : L ≃ₐ[ℚ] L) (weights7 : κ → ℕ → ℝ → ℝ≥0)
    (γ : ν) : Setup2.galoisMomentSum sc (Setup2.extendProfile pos σ weights7) γ = totalWeight5 sc.n (Function.extend pos weights7 0 γ) := by
  unfold Setup2.galoisMomentSum
  rw [Finset.sum_eq_single σ]
  · simp [Setup2.extendProfile]
  · intro τ' _ h
    simp [Setup2.extendProfile, h, totalWeight5]
  · intro h
    exact absurd (Finset.mem_univ σ) h

theorem totalWeight_zero (n : ℕ) : totalWeight5 n (0 : ℕ → ℝ → ℝ≥0) = 0 := by
  simp [totalWeight5]

theorem sum_galoisMomentSum_extendProfile (sc : InfiniteDepthScaling) {κ ν : Type} [Fintype κ] [Fintype ν] [DecidableEq ν] {pos : κ → ν}
    (hpos : Function.Injective pos) (σ : L ≃ₐ[ℚ] L) (weights7 : κ → ℕ → ℝ → ℝ≥0) :
    ∑ γ, Setup2.galoisMomentSum sc (Setup2.extendProfile pos σ weights7) γ = ∑ α, totalWeight5 sc.n (weights7 α) := by
  simp only [galoisMomentSum_extendProfile]
  have hz : ∀ γ ∈ (Finset.univ : Finset ν), γ ∉ Finset.univ.image pos →
      totalWeight5 sc.n (Function.extend pos weights7 0 γ) = 0 := by
    intro γ _ hγ
    have h : ¬ ∃ α, pos α = γ := by simpa using hγ
    rw [Function.extend_apply' _ _ _ h]
    exact totalWeight_zero sc.n
  rw [← Finset.sum_subset (Finset.subset_univ _) hz, Finset.sum_image fun a _ b _ h => hpos h]
  simp [hpos.extend_apply]

theorem extendProfile_eq_zero_or_one {κ ν : Type} {pos : κ → ν} (hpos : Function.Injective pos) (σ : L ≃ₐ[ℚ] L)
    (g : ExtendedGridPoint) (iA : κ → ℕ) (Q : ℝ) (i : ν × (L ≃ₐ[ℚ] L)) (m : ℕ) (μ : ℝ) :
    Setup2.extendProfile pos σ (fun α => interiorBandProfile g (iA α) Q) i m μ = 0 ∨
      Setup2.extendProfile pos σ (fun α => interiorBandProfile g (iA α) Q) i m μ = 1 := by
  unfold Setup2.extendProfile
  split_ifs
  · by_cases h : ∃ α, pos α = i.1
    · obtain ⟨α, hα⟩ := h
      rw [← hα, hpos.extend_apply]
      exact profile_eq_zero_or_one g (iA α) Q m μ
    · rw [Function.extend_apply' _ _ _ h]
      left
      rfl
  · left
    rfl

theorem injective_update_of_not_mem {κ ν : Type} [DecidableEq κ] {pos : κ → ν} (hpos : Function.Injective pos) (α₀ : κ)
    {y : ν} (hy : y ∉ Set.range pos) : Function.Injective (Function.update pos α₀ y) := by
  intro a b h
  by_cases ha : a = α₀ <;> by_cases hb : b = α₀
  · rw [ha, hb]
  · simp [Function.update_apply, ha, hb] at h
    exact absurd ⟨b, h.symm⟩ hy
  · simp [Function.update_apply, ha, hb] at h
    exact absurd ⟨a, h⟩ hy
  · simp [Function.update_apply, ha, hb] at h
    exact hpos h

theorem graded_piece_map_le {cardBound T N : ℝ} (hT : T = cardBound ^ 30) (hBaseBound12 : 100 ≤ cardBound) (hN : N ≤ cardBound ^ 4) :
    N * (T ^ 5)⁻¹ ≤ cardBound ^ (-146 : ℤ) := by
  have h0 : 0 < cardBound := by linarith
  subst hT
  have e : cardBound ^ (-146 : ℤ) = cardBound ^ 4 * ((cardBound ^ 30) ^ 5)⁻¹ := by
    rw [zpow_neg, show (146 : ℤ) = ((146 : ℕ) : ℤ) from rfl, zpow_natCast]
    field_simp
  rw [e]
  exact mul_le_mul_of_nonneg_right hN (by positivity)

theorem small {cardBound : ℝ} (hBaseBound12 : 100 ≤ cardBound) :
    0 ≤ cardBound ^ (-146 : ℤ) ∧ 2 * cardBound ^ (-146 : ℤ) ≤ cardBound ^ (-145 : ℤ) ∧ cardBound ^ (-146 : ℤ) ≤ 1 := by
  have h0 : 0 < cardBound := by linarith
  have hp : 0 < cardBound ^ (-146 : ℤ) := zpow_pos h0 _
  have e : cardBound ^ (-145 : ℤ) = cardBound * cardBound ^ (-146 : ℤ) := by
    rw [← zpow_one_add₀ h0.ne']
    norm_num
  refine ⟨hp.le, by rw [e]; nlinarith, ?_⟩
  exact zpow_le_one_of_nonpos₀ (by linarith) (by norm_num)

theorem sq_add_one_le_pow_six {cardBound : ℝ} (hBaseBound12 : 100 ≤ cardBound) : cardBound ^ 2 + 1 ≤ cardBound ^ 6 := by
  have a2 : 1 ≤ cardBound ^ 2 := by nlinarith
  have a3 : cardBound ^ 6 = cardBound ^ 2 * cardBound ^ 4 := by ring
  have hTwoLeFourthPow : 2 ≤ cardBound ^ 4 := by nlinarith
  nlinarith

variable {w : Setup2 L} {c cF : ℕ} {sc : InfiniteDepthScaling} {g : ExtendedGridPoint} {cardBound : ℝ} {σ : L ≃ₐ[ℚ] L} {p : Place2 L} {κ : Type}
  [Fintype κ] [DecidableEq κ] {K : PrimePowerSetup w c cF sc g cardBound σ p κ} {ν : Type} [Fintype ν] [DecidableEq ν]
  {AlgNumbers : ν → ℕ} [∀ γ, NeZero (AlgNumbers γ)] {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {tolerance2 : ℝ} {Λ : w.StructuralData sc ν AlgNumbers a tolerance2}
  {X : ∀ γ, SampleDomain → ResidueVector w.D (AlgNumbers γ)} {x y : ν} {lo hi : ℝ} {pos : κ → ν} {α₀ : κ} {lo' hi' : ℝ}
  {I : SwapHypotheses K AlgNumbers a tolerance2 Λ X x y lo hi pos α₀ lo' hi'} {automorphism : L ≃ₐ[ℚ] L} (construction3 : ShiftedModelComparison I automorphism)

theorem sum_totalWeight_le_sq : ∑ α, totalWeight5 sc.n (slotProfiles K α) ≤ cardBound ^ 2 := by
  calc ∑ α, totalWeight5 sc.n (slotProfiles K α) ≤ ∑ _α : κ, cardBound := Finset.sum_le_sum fun α _ => band_total_weight_le_setup_bound K α
    _ = Fintype.card κ * cardBound := by simp
    _ ≤ cardBound * cardBound := mul_le_mul_of_nonneg_right K.card (by linarith [K.cardBound_ge_hundred])
    _ = cardBound ^ 2 := by ring

theorem abs_norm_sq_sub_weights_le {pos' : κ → ν} (Λ' : w.StructuralData sc ν AlgNumbers (Setup2.extendProfile pos' σ (slotProfiles K)) (sc.T ^ 5)⁻¹)
    (hInjective25 : Function.Injective pos') (hX : Uniform2 fun t γ => X γ t) (hc : (Fintype.card ν : ℝ) ≤ cardBound ^ 4) :
    |norm2 (Λ'.point2 X) ^ 2 - ∑ α, totalWeight5 sc.n (slotProfiles K α)| ≤ cardBound ^ (-146 : ℤ) := by
  have h := Λ'.abs_normSq_sum_sub_le σ (fun γ τ' h => by simp [Setup2.extendProfile, h])
    (fun γ m μ => extendProfile_eq_zero_or_one hInjective25 σ g K.iA (residuePrimePower p) (γ, σ) m μ) hX
  rw [sum_galoisMomentSum_extendProfile sc hInjective25] at h
  exact h.trans (graded_piece_map_le K.T_eq K.cardBound_ge_hundred hc)

theorem moments_split_identity : construction3.E.baseAndLeftWeightMass + construction3.E.hDigitSumMem = ∑ α, totalWeight5 sc.n (slotProfiles K α) ∧ construction3.E.hDigitSumMem = 0 ∧
    construction3.E.baseWeightMass = totalWeight5 sc.n (slotProfiles K α₀) := by
  have hx := HeightEstimates14.totalWeight_none_eq_moment_x construction3.hE
  have hy := HeightEstimates14.totalWeight_inr_eq_moment_y construction3.hE
  have hr := HeightEstimates14.totalWeight_inl_eq_remaining_moments construction3.hE
  have hy0 : Setup2.galoisMomentSum sc (Setup2.extendProfile pos σ (slotProfiles K)) y = 0 := by
    rw [galoisMomentSum_extendProfile, Function.extend_apply' _ _ _ fun h => I.hYNotInRange h]
    exact totalWeight_zero sc.n
  have hx0 : Setup2.galoisMomentSum sc (Setup2.extendProfile pos σ (slotProfiles K)) x = totalWeight5 sc.n (slotProfiles K α₀) := by
    rw [galoisMomentSum_extendProfile, ← I.hPosEqX, I.hPosInjective.extend_apply]
  have hsum := sum_galoisMomentSum_extendProfile sc I.hPosInjective σ (slotProfiles K)
  have h1 := Finset.add_sum_erase Finset.univ (Setup2.galoisMomentSum sc (Setup2.extendProfile pos σ (slotProfiles K)))
    (Finset.mem_univ x)
  have h2 := Finset.add_sum_erase (Finset.univ.erase x) (Setup2.galoisMomentSum sc (Setup2.extendProfile pos σ (slotProfiles K)))
    (Finset.mem_erase.mpr ⟨I.hxy.symm, Finset.mem_univ y⟩)
  have hDigitSumZero : construction3.E.hDigitSumMem = 0 := by
    simp only [SphereCapData.hDigitSumMem]
    rw [hy, hy0]
  have hApproachComponentEq : construction3.E.baseWeightMass = totalWeight5 sc.n (slotProfiles K α₀) := by
    simp only [SphereCapData.baseWeightMass]
    rw [hx, hx0]
  refine ⟨?_, hDigitSumZero, hApproachComponentEq⟩
  simp only [SphereCapData.baseAndLeftWeightMass, SphereCapData.baseWeightMass, SphereCapData.hDigitSumMem]
  rw [hx, hr, hy, ← hsum]
  linarith

end Smallness

namespace ShiftedModelComparison

variable {w : Setup2 L} {c cF : ℕ} {sc : InfiniteDepthScaling} {g : ExtendedGridPoint} {cardBound : ℝ} {σ : L ≃ₐ[ℚ] L} {p : Place2 L} {κ : Type}
  [Fintype κ] [DecidableEq κ] {K : PrimePowerSetup w c cF sc g cardBound σ p κ} {ν : Type} [Fintype ν] [DecidableEq ν]
  {AlgNumbers : ν → ℕ} [∀ γ, NeZero (AlgNumbers γ)] {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {tolerance2 : ℝ} {Λ : w.StructuralData sc ν AlgNumbers a tolerance2}
  {X : ∀ γ, SampleDomain → ResidueVector w.D (AlgNumbers γ)} {x y : ν} {lo hi : ℝ} {pos : κ → ν} {α₀ : κ} {lo' hi' : ℝ}
  {I : SwapHypotheses K AlgNumbers a tolerance2 Λ X x y lo hi pos α₀ lo' hi'} {automorphism : L ≃ₐ[ℚ] L} (construction3 : ShiftedModelComparison I automorphism)

theorem norm_sq_pulled_le : norm2 (w.restrictValue p (construction3.shiftedPointToModel construction3.D.c₀)) ^ 2 ≤ cardBound ^ 6 := by
  rw [(LocalExpansionData.degree_reduce w.toLocalExpansionData p _).2, construction3.first_model_base_eq_pointToModel]
  exact I.dyadic_indicator_sum_le_four_mul_sq

theorem norm_sq_scaled_le : norm2 (w.restrictValue p (construction3.shiftedModelPoint construction3.D.c₀)) ^ 2 ≤ cardBound ^ 6 := by
  rw [(LocalExpansionData.degree_reduce w.toLocalExpansionData p _).2, Smallness.scaledHeight_base_eq_modelPoint construction3]
  have h := (abs_le.mp (Smallness.abs_norm_sq_sub_weights_le construction3.graded2 I.hPosInjective I.exists_uniform_multiplier_of_lifts I.card)).2
  have hS := Smallness.sum_totalWeight_le_sq (K := K)
  have hs := Smallness.small K.cardBound_ge_hundred
  linarith [Smallness.sq_add_one_le_pow_six K.cardBound_ge_hundred]

theorem norm_sq_updated_le : norm2 (w.restrictValue p construction3.u') ^ 2 ≤ cardBound ^ 6 := by
  rw [(LocalExpansionData.degree_reduce w.toLocalExpansionData p _).2]
  have h := (abs_le.mp (Smallness.abs_norm_sq_sub_weights_le construction3.updatedFamily
    (Smallness.injective_update_of_not_mem I.hPosInjective α₀ I.hYNotInRange) I.exists_uniform_multiplier_of_lifts I.card)).2
  have hS := Smallness.sum_totalWeight_le_sq (K := K)
  have hs := Smallness.small K.cardBound_ge_hundred
  have e : construction3.u' = construction3.updatedFamily.point2 X := rfl
  rw [e]
  linarith [Smallness.sq_add_one_le_pow_six K.cardBound_ge_hundred]

theorem abs_norm_sq_updated_sub_scaled_le :
    |norm2 (w.restrictValue p construction3.u') ^ 2 - norm2 (w.restrictValue p (construction3.shiftedModelPoint construction3.D.c₀)) ^ 2| ≤ cardBound ^ (-145 : ℤ) := by
  rw [(LocalExpansionData.degree_reduce w.toLocalExpansionData p _).2, (LocalExpansionData.degree_reduce w.toLocalExpansionData p _).2, Smallness.scaledHeight_base_eq_modelPoint construction3]
  have h1 := abs_le.mp (Smallness.abs_norm_sq_sub_weights_le construction3.updatedFamily
    (Smallness.injective_update_of_not_mem I.hPosInjective α₀ I.hYNotInRange) I.exists_uniform_multiplier_of_lifts I.card)
  have h2 := abs_le.mp (Smallness.abs_norm_sq_sub_weights_le construction3.graded2 I.hPosInjective I.exists_uniform_multiplier_of_lifts I.card)
  have hs := Smallness.small K.cardBound_ge_hundred
  have e : construction3.u' = construction3.updatedFamily.point2 X := rfl
  rw [e, abs_le]
  constructor <;> linarith

theorem mass_le_one : norm2 (w.restrictValue p (construction3.shiftedModelPoint construction3.D.c₀)) ^ 2 ≤ construction3.E.baseAndLeftWeightMass + cardBound ^ (-145 : ℤ) := by
  rw [(LocalExpansionData.degree_reduce w.toLocalExpansionData p _).2, Smallness.scaledHeight_base_eq_modelPoint construction3]
  have h := (abs_le.mp (Smallness.abs_norm_sq_sub_weights_le construction3.graded2 I.hPosInjective I.exists_uniform_multiplier_of_lifts I.card)).2
  have hm := Smallness.moments_split_identity construction3
  have hs := Smallness.small K.cardBound_ge_hundred
  linarith [hm.1, hm.2.1]

theorem moments_le_norm_sq_scaled : construction3.E.baseAndLeftWeightMass + construction3.E.hDigitSumMem ≤ norm2 (w.restrictValue p (construction3.shiftedModelPoint construction3.D.c₀)) ^ 2 + cardBound ^ (-145 : ℤ) := by
  rw [(LocalExpansionData.degree_reduce w.toLocalExpansionData p _).2, Smallness.scaledHeight_base_eq_modelPoint construction3]
  have h := (abs_le.mp (Smallness.abs_norm_sq_sub_weights_le construction3.graded2 I.hPosInjective I.exists_uniform_multiplier_of_lifts I.card)).1
  have hm := Smallness.moments_split_identity construction3
  have hs := Smallness.small K.cardBound_ge_hundred
  linarith [hm.1]

theorem gram_pulled_le_baseMoment : pairing2 (w.restrictValue p (construction3.shiftedPointToModel construction3.D.c₀)) (construction3.D.stepFiber construction3.D.transfer16.X) ≤ construction3.D.baseWeightMass + cardBound ^ (-145 : ℤ) :=
  Smallness.gram_pulled_signature_x_le construction3

theorem gram_updated_le_baseMoment : pairing2 (w.restrictValue p construction3.u') (construction3.D.stepFiber construction3.D.Y) ≤ construction3.E.baseWeightMass + cardBound ^ (-145 : ℤ) :=
  Smallness.gram_reduced_u_y_le construction3

theorem baseMoment_le : construction3.E.baseWeightMass ≤ cardBound := by
  rw [(Smallness.moments_split_identity construction3).2.2]
  exact Smallness.band_total_weight_le_setup_bound K α₀

theorem norm_sq_partition_X_le : norm2 (construction3.D.stepFiber construction3.D.transfer16.X) ^ 2 ≤ cardBound := by
  have hX : Uniform2 (X x) := (nondegenerate_family_iff.mp I.exists_uniform_multiplier_of_lifts).1 x
  show norm2 (partitionValue (w.A.res p.1.P) construction3.D.transfer16.X) ^ 2 ≤ cardBound
  rw [construction3.hD.2.2.1, normFromZero_partitionElement_sq hX.1, hX.H]
  simp only [ResidueVector, Fintype.card_fun, ZMod.card, Nat.cast_pow, Real.log_pow]
  exact I.hApproxX2.2.2.2

theorem norm_sq_partition_Y_le : norm2 (construction3.D.stepFiber construction3.D.Y) ^ 2 ≤ cardBound := by
  have hY : Uniform2 (X y) := (nondegenerate_family_iff.mp I.exists_uniform_multiplier_of_lifts).1 y
  show norm2 (partitionValue (w.A.res p.1.P) (construction3.D.transfer16.U (.inr ()))) ^ 2 ≤ cardBound
  rw [construction3.hD.2.2.2.2.2.1]
  show norm2 (partitionValue (w.A.res p.1.P) (X y)) ^ 2 ≤ cardBound
  rw [normFromZero_partitionElement_sq hY.1, hY.H]
  simp only [ResidueVector, Fintype.card_fun, ZMod.card, Nat.cast_pow, Real.log_pow]
  exact I.hYAdmissible2.2.2.2

end ShiftedModelComparison

end ZeroEstimates.Field.Quantitative2.LowerBound
