/- Reading edition
Establishes an approximation estimate for dyadic slices of rescaled profiles, with
explicit changes to the modulus, size budget and error.
-/

module

public import P.Zeta.S.ShiftedProfileWeights
public import P.ZeroEstimates.Q.QuantitativeApproximationPredicates
public import P.Zeta.B.BinomialTermSplittingApproximation
public import P.Zeta.S.ShiftChainAndScaledApproximation

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField

noncomputable section

namespace ZetaTheory.GridApproximation

open ZeroEstimates ZeroEstimates.Field ZeroEstimates.Field.Quantitative2 AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

set_option maxHeartbeats 800000 in
open Classical in
theorem HasUniformApprox.dyadic_slice {w : Setup2 L} {ω : PrimeWeights2} {S G Θ B e : ℝ} {n g : ℕ} (hreg : w.GrowthScale ω S G)
    (hg : (2 : ℝ) ^ g ≤ S ^ ((1 : ℝ) / 4)) (hΘ : 1 ≤ Θ) (hThetaLeS3 : Θ ≤ S) {σ : Type} [Fintype σ]
    (hCardLe51 : (2 : ℝ) ^ (g + 1) * Fintype.card (σ × (L ≃ₐ[ℚ] L)) ≤ S)
    {q q₁ : σ → ℕ} [∀ α, NeZero (q α)] [∀ α, NeZero (q₁ α)] (hq₁ : ∀ α, q₁ α = q α * ⌈S ^ 20⌉₊ ^ (2 * g))
    (hConstantCase2 : w.SizeParams ω S n fun i : σ × Fin (2 ^ g) => q i.1) (hSizeQ3 : w.SizeParams ω S n q₁)
    (hEventually17 : ∀ α, ∀ P ∈ ω.S, (Fintype.card w.D : ℝ) * (P : ℝ) ^ n * S ^ 20 ≤ q α)
    {a : Nat.Primes → σ × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} (ha : HasUniformProfileBounds ω S n a)
    (hALe10 : ∀ P ∈ ω.S, ∀ i m μ, (a P i m μ : ℝ) ≤ Θ) {c₀ : ℝ≥0} (hc₀ : 0 < c₀) (hCZeroLe3 : c₀ ≤ 1)
    (hB : B + g * S ^ 46 ≤ G) (he : (2 : ℝ) ^ g * (e + 3 * g / S) ≤ 1)
    (h : HasUniformApprox w ω S n (fun P i => c₀ • a P i) q₁ B e) :
    HasUniformApprox w ω S n (fun P (i : (σ × Fin (2 ^ g)) × (L ≃ₐ[ℚ] L)) m μ =>
        c₀ * min 1 (Real.toNNReal ((2 : ℝ) ^ g * a P (i.1.1, i.2) m μ / Θ - i.1.2)))
      (fun i => q i.1) ((2 : ℝ) ^ g / Θ * (B + g * S ^ 46)) ((2 : ℝ) ^ g / Θ * (e + 3 * g / S) + 1 / S) := by
  have hS : (100 : ℝ) ≤ S := hreg.1.1
  have hS0 : (0 : ℝ) < S := by linarith
  have hS1 : (1 : ℝ) ≤ S := by linarith
  have hThetaNonneg : (0 : ℝ) ≤ Θ := by linarith
  have hThetaPos2 : (0 : ℝ) < Θ := by linarith
  have hSPowNonneg : (0 : ℝ) ≤ S ^ 30 := by positivity
  have hc0Nonneg : (0 : ℝ) ≤ c₀ := c₀.2
  have hc0LeOne : (c₀ : ℝ) ≤ 1 := hCZeroLe3
  set cardSize : ℝ := (Fintype.card (σ × (L ≃ₐ[ℚ] L)) : ℝ) with hCardCast2
  have hCardNonneg : 0 ≤ cardSize := Nat.cast_nonneg _
  have hCardDouble : ∀ r : ℕ, (Fintype.card ((σ × Fin (2 ^ r)) × (L ≃ₐ[ℚ] L)) : ℝ) = 2 ^ r * cardSize := fun r => by
    rw [hCardCast2]
    simp only [Fintype.card_prod, Fintype.card_fin]
    push_cast
    ring
  have hTwoPowLeS : (2 : ℝ) ^ g ≤ S := by
    refine hg.trans ?_
    have := Real.rpow_le_rpow_of_exponent_le hS1 (by norm_num : (1 : ℝ) / 4 ≤ 1)
    rwa [Real.rpow_one] at this
  have he1 : e + 3 * g / S ≤ 1 := by
    rcases le_or_gt (e + 3 * g / S) 0 with hx | hx
    · linarith
    · have : (1 : ℝ) ≤ 2 ^ g := one_le_pow₀ (by norm_num)
      nlinarith
  have h3g : (3 * g : ℝ) * S ^ 30 ≤ g * S ^ 46 := by
    have hSPowLe : 3 * S ^ 30 ≤ S ^ 46 := by
      have hSLeSPow : S ≤ S ^ 16 := le_self_pow₀ hS1 (by norm_num)
      have : S ^ 46 = S ^ 30 * S ^ 16 := by ring
      rw [this]
      nlinarith
    have : (0 : ℝ) ≤ g := Nat.cast_nonneg _
    nlinarith
  obtain ⟨c0, hc0⟩ : ∃ c : ℕ, c = ⌈S ^ 20⌉₊ := ⟨_, rfl⟩
  have hSPowLeC0 : S ^ 20 ≤ c0 := hc0 ▸ Nat.le_ceil _
  have hc0Pos : 0 < c0 := hc0 ▸ Nat.ceil_pos.2 (by positivity)
  have hqPos : ∀ α, 0 < q α := fun α => Nat.pos_of_ne_zero (NeZero.ne (q α))
  have hNeZero : ∀ k α, NeZero (q α * c0 ^ k) := fun k α => ⟨(Nat.mul_pos (hqPos α) (pow_pos hc0Pos k)).ne'⟩
  have hCardDNonneg : (0 : ℝ) ≤ Fintype.card w.D := Nat.cast_nonneg _
  have hScaledSizeParams : ∀ k ≤ 2 * g, w.SizeParams ω S n fun α => q α * c0 ^ k := fun k hk α => by
    have hlo : q α ≤ q α * c0 ^ k := Nat.le_mul_of_pos_right _ (pow_pos hc0Pos k)
    have hhi : q α * c0 ^ k ≤ q₁ α := by
      rw [hq₁ α, ← hc0]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hc0Pos hk)
    refine ⟨(mul_le_mul_of_nonneg_left (Real.log_le_log (by exact_mod_cast (hqPos α).trans_le hlo)
      (by exact_mod_cast hhi)) hCardDNonneg).trans (hSizeQ3 α).1, fun P hP => ((hConstantCase2 (α, ⟨0, by positivity⟩)).2 P hP).trans ?_⟩
    exact_mod_cast hlo
  have hStepBound : ∀ k α, ((q α * c0 ^ k : ℕ) : ℝ) * S ^ 20 ≤ ((q α * c0 ^ (k + 1) : ℕ) : ℝ) := fun k α => by
    push_cast
    have : (0 : ℝ) ≤ q α * c0 ^ k := by positivity
    calc (q α : ℝ) * c0 ^ k * S ^ 20 ≤ q α * c0 ^ k * c0 := mul_le_mul_of_nonneg_left hSPowLeC0 this
      _ = q α * c0 ^ (k + 1) := by ring
  have hScaledQLowerBound : ∀ k α, ∀ P ∈ ω.S, (Fintype.card w.D : ℝ) * (P : ℝ) ^ n * S ^ 20 ≤ ((q α * c0 ^ k : ℕ) : ℝ) :=
    fun k α P hP => (hEventually17 α P hP).trans (by exact_mod_cast Nat.le_mul_of_pos_right _ (pow_pos hc0Pos k))
  set A : Nat.Primes → σ × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0 := fun P i => c₀ • a P i with hAEq5
  set T : ℝ≥0 := c₀ * Θ.toNNReal with hT
  have hTLeTheta : (T : ℝ) ≤ Θ := by
    rw [hT, NNReal.coe_mul, Real.coe_toNNReal _ hThetaNonneg]
    nlinarith
  have hA : HasUniformProfileBounds ω S n A := by
    refine ⟨fun P hP => ⟨fun i => ((ha.1 P hP).1 i).const_mul2 c₀, fun i m μ => ?_⟩, ha.2.1, ha.2.2⟩
    have h1 := (ha.1 P hP).2 i m μ
    have h0 : (0 : ℝ) ≤ a P i m μ := (a P i m μ).2
    show ((c₀ * a P i m μ : ℝ≥0) : ℝ) ≤ S
    push_cast
    nlinarith
  have hALeT : ∀ P ∈ ω.S, ∀ i m μ, A P i m μ ≤ T := fun P hP i m μ => by
    have : a P i m μ ≤ Θ.toNNReal := by
      rw [Real.le_toNNReal_iff_coe_le hThetaNonneg]
      exact hALe10 P hP i m μ
    exact mul_le_mul_of_nonneg_left this (by positivity)
  have hInduction : ∀ r, r ≤ g → HasUniformApprox w ω S n (fun P (i : (σ × Fin (2 ^ r)) × (L ≃ₐ[ℚ] L)) m μ =>
      tensorPowBinomTerm (T / 2 ^ r) i.1.2 (A P (i.1.1, i.2) m μ)) (fun i => q i.1 * c0 ^ (2 * (g - r)))
      (B + 3 * r * S ^ 30) (e + 3 * r / S) := by
    intro r
    induction r with
    | zero =>
      intro _
      let e0 : σ ≃ σ × Fin (2 ^ 0) := ⟨fun α => (α, ⟨0, by norm_num⟩), Prod.fst, fun _ => rfl, fun x =>
        Prod.ext rfl (Fin.ext (by have := x.2.2; simp only [pow_zero, Nat.lt_one_iff] at this; simp))⟩
      have h0 : HasUniformApprox w ω S n A (fun α => q (e0 α).1 * c0 ^ (2 * (g - 0))) B e :=
        UniformApproxTransfer.hasUniformApprox_congr_modulus h fun α => by simp [e0, hq₁, hc0]
      have h1 := UniformApproxTransfer.hasUniformApprox_reindex hA e0 (q' := fun i => q i.1 * c0 ^ (2 * (g - 0))) h0
      refine UniformApproxTransfer.hasUniformApprox_mono (UniformApproxTransfer.hasUniformApprox_congr h1 fun P hP => ?_) (by simp) (by simp)
      funext ⟨⟨α, k⟩, τ⟩ m μ
      have hk : (k : ℕ) = 0 := by
        have := k.2
        simp only [pow_zero, Nat.lt_one_iff] at this
        exact this
      show A P (α, τ) m μ = tensorPowBinomTerm (T / 2 ^ 0) (k : ℕ) (A P (α, τ) m μ)
      simp only [tensorPowBinomTerm, hk, pow_zero, div_one, Nat.cast_zero, zero_mul, tsub_zero]
      exact (min_eq_right (hALeT P hP _ m μ)).symm
    | succ r ih =>
      intro hr1
      have hHalfEq : T / 2 ^ r = 2 * (T / 2 ^ (r + 1)) := by
        apply NNReal.eq
        push_cast
        ring
      have ih' := UniformApproxTransfer.hasUniformApprox_congr (ih (by omega)) (b := fun P (i : (σ × Fin (2 ^ r)) × (L ≃ₐ[ℚ] L)) m μ =>
        tensorPowBinomTerm (2 * (T / 2 ^ (r + 1))) i.1.2 (A P (i.1.1, i.2) m μ)) fun P _ => by rw [hHalfEq]
      have hRLeG : (r : ℝ) + 1 ≤ g := by exact_mod_cast hr1
      have hs : 2 * ((T / 2 ^ (r + 1) : ℝ≥0) : ℝ) ≤ S := by
        have h1 : 2 * ((T / 2 ^ (r + 1) : ℝ≥0) : ℝ) = T / 2 ^ r := by
          push_cast
          ring
        rw [h1]
        have : (T : ℝ) / 2 ^ r ≤ T := div_le_self T.2 (one_le_pow₀ (by norm_num))
        linarith
      have hcard : (2 : ℝ) ^ (r + 2) * cardSize ≤ S := by
        have := mul_le_mul_of_nonneg_right
          (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (show r + 2 ≤ g + 1 by omega)) hCardNonneg
        linarith
      have e1 : 2 * (g - r) = (2 * (g - r) - 1) + 1 := by omega
      have e2 : 2 * (g - r) - 1 = 2 * (g - (r + 1)) + 1 := by omega
      have hB' : B + 3 * r * S ^ 30 + S ^ 30 ≤ G := by
        have : (3 * r + 1 : ℝ) * S ^ 30 ≤ 3 * g * S ^ 30 := by
          apply mul_le_mul_of_nonneg_right _ hSPowNonneg
          linarith
        nlinarith
      have hSumLeOne : e + 3 * r / S + 1 / S ≤ 1 := by
        have h1 : (3 * (r : ℝ) + 1) / S ≤ 3 * g / S := by
          gcongr
          linarith
        have h2 : e + 3 * r / S + 1 / S = e + (3 * r + 1) / S := by ring
        linarith
      have hRegStep := UniformApproxTransfer.hasUniformApprox_binomial_split hreg hA hs hcard (Q₀ := fun α => q α * c0 ^ (2 * (g - r)))
        (Q₁ := fun α => q α * c0 ^ (2 * (g - r) - 1)) (Q₂ := fun α => q α * c0 ^ (2 * (g - (r + 1))))
        (hScaledSizeParams _ (by omega)) (hScaledSizeParams _ (by omega)) (hScaledSizeParams _ (by omega))
        (fun α => by have := hStepBound (2 * (g - r) - 1) α; rwa [← e1] at this)
        (fun α => by have := hStepBound (2 * (g - (r + 1))) α; rwa [← e2] at this) (hScaledQLowerBound _) hB' hSumLeOne ih'
      refine UniformApproxTransfer.hasUniformApprox_mono hRegStep ?_ ?_
      · push_cast
        linarith
      · push_cast
        have : 3 * ((r : ℝ) + 1) / S = 3 * r / S + 3 / S := by ring
        linarith
  have hH : HasUniformApprox w ω S n (fun P (i : (σ × Fin (2 ^ g)) × (L ≃ₐ[ℚ] L)) m μ =>
      tensorPowBinomTerm (T / 2 ^ g) i.1.2 (A P (i.1.1, i.2) m μ)) (fun i => q i.1) (B + 3 * g * S ^ 30) (e + 3 * g / S) :=
    UniformApproxTransfer.hasUniformApprox_congr_modulus (hInduction g le_rfl) fun i => by simp
  set cc : ℝ≥0 := ((2 : ℝ) ^ g / Θ).toNNReal with hCcDef
  have hcc : (cc : ℝ) = 2 ^ g / Θ := Real.coe_toNNReal _ (by positivity)
  have hccLe : (cc : ℝ) ≤ 2 ^ g := by
    rw [hcc]
    exact div_le_self (by positivity) hΘ
  have hScaleEq : ∀ (j : ℕ) (x : ℝ≥0), cc * tensorPowBinomTerm (T / 2 ^ g) j (c₀ * x) =
      c₀ * min 1 (Real.toNNReal ((2 : ℝ) ^ g * x / Θ - j)) := fun j x => by
    rw [hT, mul_div_assoc, UniformApproxTransfer.tensorPowBinomTerm_smul, mul_left_comm, hCcDef, scaled_ramp_eq_min_one hThetaPos2 g j x]
  have hFinal : HasUniformProfileBounds ω S n fun P (i : (σ × Fin (2 ^ g)) × (L ≃ₐ[ℚ] L)) m μ =>
      tensorPowBinomTerm (T / 2 ^ g) i.1.2 (A P (i.1.1, i.2) m μ) := by
    refine ⟨fun P hP => ⟨fun i => ((hA.1 P hP).1 (i.1.1, i.2)).tensorPowBinomTerm _ _, fun i m μ => ?_⟩, ?_, hA.2.2⟩
    · have h1 := NNReal.coe_le_coe.2 (tensor_pow_binom_term_le (T / 2 ^ g) i.1.2 (A P (i.1.1, i.2) m μ))
      have h2 : ((T / 2 ^ g : ℝ≥0) : ℝ) ≤ T := by
        push_cast
        exact div_le_self T.2 (one_le_pow₀ (by norm_num))
      linarith
    · rw [hCardDouble]
      have h2 : (2 : ℝ) ^ (g + 1) * cardSize = 2 * (2 ^ g * cardSize) := by ring
      have h0 : (0 : ℝ) ≤ 2 ^ g * cardSize := by positivity
      linarith
  have hSmulFinal : HasUniformProfileBounds ω S n (cc • fun P (i : (σ × Fin (2 ^ g)) × (L ≃ₐ[ℚ] L)) m μ =>
      tensorPowBinomTerm (T / 2 ^ g) i.1.2 (A P (i.1.1, i.2) m μ)) := by
    refine ⟨fun P hP => ⟨fun i => ((hA.1 P hP).1 (i.1.1, i.2)).tensorPowBinomTerm _ _ |>.const_mul2 cc, fun i m μ => ?_⟩,
      hFinal.2.1, hA.2.2⟩
    show ((cc * tensorPowBinomTerm (T / 2 ^ g) i.1.2 (c₀ * a P (i.1.1, i.2) m μ) : ℝ≥0) : ℝ) ≤ S
    rw [hScaleEq]
    have h1 : ((min 1 (Real.toNNReal ((2 : ℝ) ^ g * a P (i.1.1, i.2) m μ / Θ - (i.1.2 : ℕ))) : ℝ≥0) : ℝ) ≤ 1 := by
      exact_mod_cast min_le_left _ _
    have h0 : (0 : ℝ) ≤ ((min 1 (Real.toNNReal ((2 : ℝ) ^ g * a P (i.1.1, i.2) m μ / Θ - (i.1.2 : ℕ))) : ℝ≥0) : ℝ) :=
      NNReal.coe_nonneg _
    rw [NNReal.coe_mul]
    linarith [mul_le_of_le_one_left h0 hc0LeOne]
  have hce : (cc : ℝ) * (e + 3 * g / S) ≤ 1 := by
    rw [hcc]
    rcases le_or_gt (e + 3 * g / S) 0 with hx | hx
    · have : (0 : ℝ) ≤ 2 ^ g / Θ := by positivity
      nlinarith
    · have : (2 : ℝ) ^ g / Θ ≤ 2 ^ g := div_le_self (by positivity) hΘ
      nlinarith
  have hfin := UniformApproxTransfer.hasUniformApprox_smul hreg hFinal (by linarith) hSmulFinal (q := fun i : σ × Fin (2 ^ g) => q i.1) hConstantCase2
    (fun i => hEventually17 i.1) (by linarith) he1 hce hH
  refine UniformApproxTransfer.hasUniformApprox_mono (UniformApproxTransfer.hasUniformApprox_congr hfin fun P _ => ?_) ?_ ?_
  · funext i m μ
    simp only [Pi.smul_apply, smul_eq_mul]
    exact hScaleEq _ _
  · rw [hcc]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  · rw [hcc]

end ZetaTheory.GridApproximation
