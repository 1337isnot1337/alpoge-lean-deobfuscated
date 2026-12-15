/- Reading edition
Establishes the approximation property for the dyadic ramp-leaf profiles built from
iterated shaving of a tent bump with logarithmic window weights. It then assembles these
into a plateau approximation at depth one with explicit bounds.
-/

module
public import P.AuxiliaryBounds.R.RegularParameterRegime
public import P.AuxiliaryBounds.P.PrimeReductionAndWeightedBounds
public import P.AuxiliaryBounds.S.ShortIntervalWeightStatement
public import P.AuxiliaryBounds.N.NumberFieldLogWindowApproximation
public import P.AuxiliaryBounds.G.GaloisSingleLayerStatement
public import P.AuxiliaryBounds.G.GaloisTwistedLayerSlicing
public import P.AuxiliaryBounds.G.GaloisShavedTentBound
public import P.AuxiliaryBounds.F.FieldApproximationMonotonicity
public import P.ZeroEstimates.C.ClampedRampPartition
public import P.ZeroEstimates.Q.QuantitativeScaleAndErrorBounds
public import P.AuxiliaryBounds.S.ShavedTentLogWindowProfiles

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace ZeroEstimates.Field.Quantitative2
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZeroEstimates.Field ZeroEstimates.RectangleRepresentation

private theorem has_rampLeaf_profile {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : Setup2 L) (ω : PrimeWeights2)
    {S : ℝ} (hS : 0 ≤ S) (h : ℕ) (β : L ≃ₐ[ℚ] L) {q : ℕ} [NeZero q] (ℓ h₀ l : ℝ) (j : ℤ) {B e : ℝ}
    (hB : 0 ≤ B) (he : 0 ≤ e) :
    w.Has2 ω S 1 (fun (_ : Nat.Primes) (α : Fin (2 ^ h)) => singleLayerProfile fun μ =>
      (clippedAffineRamp (2 ^ h) α (logWindowWeight (fun x => (iteratedShave (200 * ℓ) (tentBumpNN (1 / 20)) x : ℝ)) (1 / 20)
        h₀ l j j μ)).toNNReal) β (fun _ => q) B e := by
  have hPrimeIndexedFunction : (fun (_ : Nat.Primes) (α : Fin (2 ^ h)) => singleLayerProfile fun μ =>
      (clippedAffineRamp (2 ^ h) α (logWindowWeight (fun x => (iteratedShave (200 * ℓ) (tentBumpNN (1 / 20)) x : ℝ)) (1 / 20)
        h₀ l j j μ)).toNNReal) = 0 := by
    funext P α n μ
    simp only [ShavedTentWindows.log_window_same_endpoints, clippedAffineRamp, singleLayerProfile, mul_zero, zero_sub]
    split_ifs <;> simp
  rw [hPrimeIndexedFunction]
  intro X _
  exact (w.approx_zero_weights ω hS 1 _).mono hB he

set_option maxHeartbeats 800000 in
theorem exists_kappa_single_layer_approx (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (hP : DepthOnePlateauApproximation L) :
    ∃ κ : ℕ, 10 ≤ κ ∧
    ∀ (w : Setup2 L) (ω : PrimeWeights2) (β : L ≃ₐ[ℚ] L) (g : ExtendedGridPoint) (Lp m h k Y q : ℕ) [NeZero q] (ℓ S G wd : ℝ)
      (j₁ j₂ : ℤ),
      w.FieldRegimeParams κ ω g Lp m h k Y ℓ S G wd → IsAdmissibleModulus κ ω m ℓ S wd 1 q → 0 ≤ j₁ → j₁ ≤ j₂ →
      g.scaledLevel2 Lp / 2 * Real.exp (((j₂ : ℝ) + windowRadius (1 / 20) ((m : ℝ) ^ 40)⁻¹) * ((m : ℝ) ^ 40)⁻¹) ≤
        4 * ((m : ℝ) ^ 2 * wd) →
      w.Has2 ω S 1 (fun (_ : Nat.Primes) (α : Fin (2 ^ h)) => singleLayerProfile fun μ =>
          (clippedAffineRamp (2 ^ h) α (logWindowWeight ((fun x => (iteratedShave (200 * ℓ) (tentBumpNN (1 / 20)) x : ℝ))) (1 / 20)
            ((m : ℝ) ^ 40)⁻¹ (g.scaledLevel2 Lp / 2) j₁ j₂ μ)).toNNReal) β (fun _ => q)
        ((2 : ℝ) ^ h * (Real.log q * (∫ μ, logWindowWeight ((fun x => (iteratedShave (200 * ℓ) (tentBumpNN (1 / 20)) x : ℝ)))
            (1 / 20) ((m : ℝ) ^ 40)⁻¹ (g.scaledLevel2 Lp / 2) j₁ j₂ μ) +
          g.scaledLevel2 Lp / 2 * Real.exp (((j₂ : ℝ) + windowRadius (1 / 20) ((m : ℝ) ^ 40)⁻¹) * ((m : ℝ) ^ 40)⁻¹) *
            (200 * ℓ) ^ κ))
        ((m : ℝ) ^ 30)⁻¹ := by
  obtain ⟨c, hc⟩ := log_window_approximation_bound L hP
  refine ⟨c + 50, by omega, ?_⟩
  intro w ω β g Lp m h k Y q _ ℓ S G wd j₁ j₂ hSizeAux hIndexParams hj₁ hj₁₂ htop
  have hR := hSizeAux.1
  have hreg : w.GrowthScale ω S G := hSizeAux.growth_scale
  rcases hj₁₂.lt_or_eq with hlt | heq
  swap
  · subst heq
    have hj0 : 0 ≤ g.scaledLevel2 Lp := by
      unfold ExtendedGridPoint.scaledLevel2 ExtendedGridPoint.levelScale2
      have := g.beta_pos
      positivity
    have hScaledEllNonneg : (0 : ℝ) ≤ 200 * ℓ := by linarith [hR.hBaseBound9]
    have hLogQNonneg : (0 : ℝ) ≤ Real.log q := Real.log_natCast_nonneg q
    refine has_rampLeaf_profile w ω (by linarith [hR.growth_scale.1]) h β _ _ _ j₁ ?_ (by positivity)
    simp only [ShavedTentWindows.log_window_same_endpoints, integral_zero, mul_zero, zero_add]
    positivity
  set h₀ : ℝ := ((m : ℝ) ^ 40)⁻¹ with hh₀
  set ρ : ℕ := windowRadius (1 / 20) h₀ with hρ
  set j₀ : ℝ := g.scaledLevel2 Lp with hGridLowerBound
  set T : ℝ := 4 * ((m : ℝ) ^ 2 * wd) with hT
  set t : ℝ := j₀ / 2 * Real.exp (((j₂ : ℝ) + ρ) * h₀) with ht
  set φ : ℝ → ℝ := logWindowWeight (fun x => (iteratedShave (200 * ℓ) (tentBumpNN (1 / 20)) x : ℝ)) (1 / 20) h₀
    (j₀ / 2) j₁ j₂ with hφ
  have hm : (10 : ℝ) ^ 6 ≤ m := hR.m_ge
  have hm1 : (1 : ℝ) ≤ m := le_trans (by norm_num) hm
  have hm0 : (0 : ℝ) < m := by linarith
  have hMPowFortyPos : (0 : ℝ) < (m : ℝ) ^ 40 := by positivity
  have hMPowFourHundredLeS : (m : ℝ) ^ 400 ≤ S := (pow_le_pow_right₀ hm1 (by omega)).trans hR.hMPowLe3
  have hS : (100 : ℝ) ≤ S := hR.growth_scale.1
  have hS1 : (1 : ℝ) ≤ S := by linarith
  have hMLeS : (m : ℝ) ≤ S := (le_self_pow₀ hm1 (by norm_num)).trans hMPowFourHundredLeS
  have hℓ : (200 : ℝ) ≤ ℓ := hR.hBaseBound9
  have hOneLeScaledEll : (1 : ℝ) ≤ 200 * ℓ := by linarith
  have hScaledEllPowLeM : (200 * ℓ) ^ c ≤ (m : ℝ) := (pow_le_pow_right₀ hOneLeScaledEll (by omega)).trans hR.hEllSqBound
  have hEllLeM : ℓ ≤ (m : ℝ) := by
    have := (le_self_pow₀ hOneLeScaledEll (by omega : c + 50 ≠ 0)).trans hR.hEllSqBound
    linarith
  have hLogSLeEll := hR.hLogBound32
  have hLogMLeEll : Real.log m ≤ ℓ := (Real.log_le_log hm0 hMLeS).trans hLogSLeEll
  have hHLeTenEll : (h : ℝ) ≤ 10 * ℓ := ShavedTentWindows.dyadic_exponent_le_ten_mul_log_bound hm0 (by linarith) hR.hCastBound3 hLogMLeEll
  have hpr : 1 ≤ g.levelScale2 Lp := by
    unfold ExtendedGridPoint.levelScale2
    exact Real.one_le_exp (by have := g.eta_pos; positivity)
  have hOneLeSPow : (1 : ℝ) ≤ S ^ (c + 50) := one_le_pow₀ hS1
  have hSPowLeJZero : S ^ (c + 50) ≤ j₀ := by
    have h1 : S ^ (c + 50) ≤ (S * g.levelScale2 Lp) ^ (c + 50) :=
      pow_le_pow_left₀ (by linarith) (le_mul_of_one_le_right (by linarith) hpr) _
    have h2 := hR.hSPowLeBeta2
    have h3 : g.β ≤ j₀ := by
      rw [hGridLowerBound]; unfold ExtendedGridPoint.scaledLevel2; exact le_mul_of_one_le_right g.beta_pos.le hpr
    linarith
  have hSPowLeHigherPow : S ^ 50 ≤ S ^ (c + 50) := pow_le_pow_right₀ hS1 (by omega)
  have hHundredPowLeSPow : (100 : ℝ) ^ 50 ≤ S ^ 50 := pow_le_pow_left₀ (by norm_num) hS 50
  have hOneLeHalfJZero : 1 ≤ j₀ / 2 := by norm_num at hHundredPowLeSPow; linarith
  have hHalfJZeroPos : 0 < j₀ / 2 := by linarith
  have hJTwoNonneg : (0 : ℝ) ≤ j₂ := by exact_mod_cast hj₁.trans hj₁₂
  have hOneLeExp : 1 ≤ Real.exp (((j₂ : ℝ) + ρ) * h₀) :=
    Real.one_le_exp (by positivity)
  have hHalfJZeroLeT : j₀ / 2 ≤ t := le_mul_of_one_le_right hHalfJZeroPos.le hOneLeExp
  have hTNonneg : 0 ≤ t := by linarith
  have htS : S ^ 50 / 2 ≤ t := by linarith
  have htT : t ≤ T := htop
  have hTwoLeT : 2 ≤ T := by norm_num at hHundredPowLeSPow; linarith
  have hTFourthLeG2 : T ^ 4 ≤ G := hR.hPowFourLe
  have hLogTLeEll : Real.log T ≤ ℓ := by
    have h1 : Real.log (T ^ 4) ≤ Real.log G := Real.log_le_log (by positivity) hTFourthLeG2
    rw [Real.log_pow] at h1
    have h2 : 0 ≤ Real.log T := Real.log_nonneg (by linarith)
    have := hR.hLogLeBound
    push_cast at h1
    linarith
  have hExponentLeEll : ((j₂ : ℝ) + ρ) * h₀ ≤ ℓ := by
    have h1 : Real.exp (((j₂ : ℝ) + ρ) * h₀) ≤ T :=
      calc Real.exp (((j₂ : ℝ) + ρ) * h₀) ≤ j₀ / 2 * Real.exp (((j₂ : ℝ) + ρ) * h₀) :=
            le_mul_of_one_le_left (Real.exp_pos _).le hOneLeHalfJZero
        _ ≤ T := htT
    have h2 := Real.log_le_log (Real.exp_pos _) h1
    rw [Real.log_exp] at h2
    linarith
  have hD0 : (0 : ℝ) ≤ (((j₂ - j₁ : ℤ) : ℝ)) := by exact_mod_cast sub_nonneg.mpr hj₁₂
  have hIndexDiffLeEllMulMPow : (((j₂ - j₁ : ℤ) : ℝ)) ≤ ℓ * (m : ℝ) ^ 40 := by
    have h1 : (((j₂ - j₁ : ℤ) : ℝ)) ≤ (j₂ : ℝ) + ρ := by
      push_cast
      have : (0 : ℝ) ≤ j₁ := by exact_mod_cast hj₁
      have : (0 : ℝ) ≤ ρ := Nat.cast_nonneg _
      linarith
    calc (((j₂ - j₁ : ℤ) : ℝ)) ≤ (j₂ : ℝ) + ρ := h1
      _ = ((j₂ : ℝ) + ρ) * h₀ * (m : ℝ) ^ 40 := by rw [hh₀, inv_mul_cancel_right₀ hMPowFortyPos.ne']
      _ ≤ ℓ * (m : ℝ) ^ 40 := mul_le_mul_of_nonneg_right hExponentLeEll hMPowFortyPos.le
  obtain ⟨P₀, hP₀⟩ : ω.S.Nonempty := by
    by_contra hNonzero
    rw [Finset.not_nonempty_iff_eq_empty] at hNonzero
    have := ω.weightSum3
    rw [hNonzero, Finset.sum_empty] at this
    norm_num at this
  have hThin := hR.thin
  have hTS : 1 ≤ T * S := one_le_mul_of_one_le_of_one_le (by linarith) hS1
  have hSPowLeTSPow : S ^ (c + 50) ≤ (T * S) ^ (c + 50) :=
    pow_le_pow_left₀ (by linarith) (le_mul_of_one_le_left (by linarith) (by linarith)) _
  have hTSPowLeY : (T * S) ^ (c + 50) ≤ (Y : ℝ) := hR.hXLo
  have hOneLeY : (1 : ℝ) ≤ Y := by linarith
  have hPrimeBounds : ∀ P ∈ ω.S, (Y : ℝ) < P ∧ (P : ℝ) ≤ 2 * Y := by
    intro P hP
    obtain ⟨h1, h2⟩ := hThin P hP
    refine ⟨by exact_mod_cast h1, h2.trans ?_⟩
    have : (S ^ (c + 50))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hOneLeSPow
    calc (Y : ℝ) * (1 + (S ^ (c + 50))⁻¹) ≤ Y * (1 + 1) := by gcongr
      _ = 2 * Y := by ring
  have hLogYLeEll : Real.log Y ≤ ℓ :=
    (Real.log_le_log (by linarith) (hPrimeBounds P₀ hP₀).1.le).trans (hR.hLogPrimeLe2 P₀ hP₀)
  obtain ⟨hPrimeGrowth, hGrowthAux⟩ := hIndexParams
  have hYMulTSPowLeQ : (Y : ℝ) * (T * S) ^ (c + 50) ≤ q := by
    have := hPrimeGrowth P₀ hP₀
    rw [pow_one] at this
    exact (mul_le_mul_of_nonneg_right (hPrimeBounds P₀ hP₀).1.le (by positivity)).trans this
  have hOneLeQ : (1 : ℝ) ≤ q := (one_le_mul_of_one_le_of_one_le hOneLeY (one_le_pow₀ hTS)).trans hYMulTSPowLeQ
  have hLogQNonneg2 : 0 ≤ Real.log q := Real.log_nonneg hOneLeQ
  have hFourSPowLeTSPow : 4 * S ^ 20 ≤ (T * S) ^ (c + 50) :=
    calc 4 * S ^ 20 ≤ S * S ^ 20 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = S ^ 21 := by ring
      _ ≤ S ^ (c + 50) := pow_le_pow_right₀ hS1 (by omega)
      _ ≤ (T * S) ^ (c + 50) := hSPowLeTSPow
  have hFourPMulSPowLeQ : ∀ P ∈ ω.S, 4 * (P : ℝ) ^ 1 * S ^ 20 ≤ q := by
    intro P hP
    have h1 := hPrimeGrowth P hP
    have hP0 : (0 : ℝ) ≤ P := Nat.cast_nonneg _
    rw [pow_one] at h1 ⊢
    calc 4 * (P : ℝ) * S ^ 20 = P * (4 * S ^ 20) := by ring
      _ ≤ P * (T * S) ^ (c + 50) := mul_le_mul_of_nonneg_left hFourSPowLeTSPow hP0
      _ ≤ q := h1
  obtain ⟨hQLeQOne, D₁, hDOneSpec, hDBound, hZEq⟩ := ShavedTentWindows.enlarged_modulus_log_increment_bound (q := q) (h := h) hOneLeQ hS1 (by linarith) hLogSLeEll hHLeTenEll
  set q₁ : ℕ := q * ⌈S ^ 20⌉₊ ^ (2 * h) with hq₁
  have : NeZero q₁ := ⟨by
    intro h0
    have : (q₁ : ℝ) = 0 := by exact_mod_cast h0
    linarith⟩
  set z : ℝ := Real.log q₁ with hz
  have hZNonneg : 0 ≤ z := by rw [hZEq]; linarith
  have hMEllSqLeMCube : (m : ℝ) * ℓ ^ 2 ≤ (m : ℝ) ^ 3 := by
    have : ℓ ^ 2 ≤ (m : ℝ) ^ 2 := pow_le_pow_left₀ (by linarith) hEllLeM 2
    calc (m : ℝ) * ℓ ^ 2 ≤ m * (m : ℝ) ^ 2 := mul_le_mul_of_nonneg_left this hm0.le
      _ = (m : ℝ) ^ 3 := by ring
  have hz2 : z ≤ 2 * (m : ℝ) ^ 3 := by
    rw [hZEq]
    have : 420 * ℓ ^ 2 ≤ (m : ℝ) ^ 3 := by
      have : ℓ ^ 2 ≤ (m : ℝ) ^ 2 := pow_le_pow_left₀ (by linarith) hEllLeM 2
      calc 420 * ℓ ^ 2 ≤ 420 * (m : ℝ) ^ 2 := by linarith
        _ ≤ m * (m : ℝ) ^ 2 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = (m : ℝ) ^ 3 := by ring
    linarith
  have hTwiceMCubeLeS : 2 * (m : ℝ) ^ 3 ≤ S := by
    calc 2 * (m : ℝ) ^ 3 ≤ m * (m : ℝ) ^ 3 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = (m : ℝ) ^ 4 := by ring
      _ ≤ (m : ℝ) ^ 400 := pow_le_pow_right₀ hm1 (by norm_num)
      _ ≤ S := hMPowFourHundredLeS
  have hd : (Fintype.card w.D : ℝ) ≤ m := (w.card_index_le_scale).trans (hSizeAux.2.2.trans hEllLeM)
  have hCardDNonneg : (0 : ℝ) ≤ Fintype.card w.D := Nat.cast_nonneg _
  have hCardDMulZLeS : (Fintype.card w.D : ℝ) * z ≤ S := by
    have h1 : (Fintype.card w.D : ℝ) * z ≤ m * (2 * (m : ℝ) ^ 3) :=
      mul_le_mul hd hz2 hZNonneg hm0.le
    have h2 : (m : ℝ) * (2 * (m : ℝ) ^ 3) ≤ (m : ℝ) ^ 400 := by
      have h5 : (m : ℝ) * (2 * (m : ℝ) ^ 3) ≤ (m : ℝ) ^ 5 := by
        have : (2 : ℝ) * (m : ℝ) ^ 4 ≤ m * (m : ℝ) ^ 4 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        nlinarith [this]
      exact h5.trans (pow_le_pow_right₀ hm1 (by norm_num))
    linarith
  have hCardDMulLogQLeS : (Fintype.card w.D : ℝ) * Real.log q ≤ S :=
    (mul_le_mul_of_nonneg_left hGrowthAux hCardDNonneg).trans hSizeAux.card_mul_m_mul_sq_le
  have hSizeParamsQOne : w.SizeParams ω S 1 (fun _ : Unit => q₁) := fun _ =>
    ⟨hCardDMulZLeS, fun P hP => (hFourPMulSPowLeQ P hP).trans hQLeQOne⟩
  have hSizeParamsQ : w.SizeParams ω S 1 (fun _ : Fin (2 ^ h) => q) := fun _ =>
    ⟨hCardDMulLogQLeS, hFourPMulSPowLeQ⟩
  obtain ⟨b, hBLower, hBSpec, hPowUpper, hLogLe⟩ := ShavedTentWindows.exists_integer_scale_with_log_bound hOneLeY hS hℓ hLogYLeEll hLogSLeEll
  have : NeZero b := ⟨hBLower.ne'⟩
  have hEightPMulSPowLeB : ∀ P ∈ ω.S, 8 * (P : ℝ) * S ^ 21 ≤ b := by
    intro P hP
    have h1 := (hPrimeBounds P hP).2
    calc 8 * (P : ℝ) * S ^ 21 ≤ 8 * (2 * Y) * S ^ 21 := by gcongr
      _ = 16 * Y * S ^ 21 := by ring
      _ ≤ b := hBSpec
  have hBLeQOne : b ≤ q₁ := by
    have h1 : (2 : ℝ) ^ 25 * S ^ 21 ≤ (T * S) ^ (c + 50) := by
      have h4 : (100 : ℝ) ^ 4 ≤ S ^ 4 := pow_le_pow_left₀ (by norm_num) hS 4
      calc (2 : ℝ) ^ 25 * S ^ 21 ≤ S ^ 4 * S ^ 21 :=
            mul_le_mul_of_nonneg_right (by norm_num at h4 ⊢; linarith) (by positivity)
        _ = S ^ 25 := by ring
        _ ≤ S ^ (c + 50) := pow_le_pow_right₀ hS1 (by omega)
        _ ≤ (T * S) ^ (c + 50) := hSPowLeTSPow
    have h2 : (b : ℝ) ≤ q₁ :=
      calc (b : ℝ) ≤ 2 ^ 25 * Y * S ^ 21 := hPowUpper
        _ = Y * (2 ^ 25 * S ^ 21) := by ring
        _ ≤ Y * (T * S) ^ (c + 50) := mul_le_mul_of_nonneg_left h1 (by positivity)
        _ ≤ q := hYMulTSPowLeQ
        _ ≤ q₁ := hQLeQOne
    exact_mod_cast h2
  have hHZeroPos : 0 < h₀ := by positivity
  have hHZeroSmall : h₀ ≤ (1 / 20) ^ 2 / 100 := by
    calc h₀ ≤ ((10 : ℝ) ^ 6)⁻¹ := inv_anti₀ (by norm_num) (hm.trans (le_self_pow₀ hm1 (by norm_num)))
      _ ≤ (1 / 20) ^ 2 / 100 := by norm_num
  have hScaledEllPowLeSQuarter : (200 * ℓ) ^ c ≤ S ^ ((1 : ℝ) / 4) := by
    apply ShavedTentWindows.le_fourth_root_of_pow_four_le (by positivity)
    calc ((200 * ℓ) ^ c) ^ 4 ≤ (m : ℝ) ^ 4 := pow_le_pow_left₀ (by positivity) hScaledEllPowLeM 4
      _ ≤ (m : ℝ) ^ 400 := pow_le_pow_right₀ hm1 (by norm_num)
      _ ≤ S := hMPowFourHundredLeS
  have hIndexDiffLeSqrt : (((j₂ - j₁ : ℤ) : ℝ)) ≤ √S := by
    rw [Real.le_sqrt hD0 (by linarith)]
    have : ℓ * (m : ℝ) ^ 40 ≤ (m : ℝ) ^ 41 :=
      calc ℓ * (m : ℝ) ^ 40 ≤ m * (m : ℝ) ^ 40 := mul_le_mul_of_nonneg_right hEllLeM hMPowFortyPos.le
        _ = (m : ℝ) ^ 41 := by ring
    calc (((j₂ - j₁ : ℤ) : ℝ)) ^ 2 ≤ ((m : ℝ) ^ 41) ^ 2 := pow_le_pow_left₀ hD0 (hIndexDiffLeEllMulMPow.trans this) 2
      _ = (m : ℝ) ^ 82 := by ring
      _ ≤ (m : ℝ) ^ 400 := pow_le_pow_right₀ hm1 (by norm_num)
      _ ≤ S := hMPowFourHundredLeS
  have hSc : S ^ c ≤ j₀ / 2 * Real.exp (j₁ * h₀) := by
    have h1 : 1 ≤ Real.exp (j₁ * h₀) := Real.one_le_exp (by
      have : (0 : ℝ) ≤ j₁ := by exact_mod_cast hj₁
      positivity)
    have h2 : S ^ c * 2 ≤ S ^ (c + 50) := by
      rw [pow_add]
      have : (2 : ℝ) ≤ S ^ 50 := by norm_num at hHundredPowLeSPow; linarith
      exact mul_le_mul_of_nonneg_left this (by positivity)
    calc S ^ c ≤ j₀ / 2 := by linarith
      _ ≤ j₀ / 2 * Real.exp (j₁ * h₀) := le_mul_of_one_le_right hHalfJZeroPos.le h1
  have htY : t ^ c ≤ (Y : ℝ) :=
    (pow_le_pow_left₀ hTNonneg (htT.trans (le_mul_of_one_le_right (by linarith) hS1)) c).trans
      ((pow_le_pow_right₀ hTS (by omega)).trans hTSPowLeY)
  have hTFourthLeG : t ^ 4 ≤ G := (pow_le_pow_left₀ hTNonneg htT 4).trans hTFourthLeG2
  have hPowerExpProperty : ω.SupportedIn (t ^ c) (Real.exp (200 * ℓ)) := by
    intro P hP
    refine ⟨htY.trans (hPrimeBounds P hP).1.le, ?_⟩
    have hPRealPos : (0 : ℝ) < P := by have := (hPrimeBounds P hP).1; linarith
    rw [← Real.log_le_iff_le_exp hPRealPos]
    have := hR.hLogPrimeLe2 P hP
    linarith
  have hYAtInvSPow : w.HasVanishingLift ω Y (S ^ c)⁻¹ :=
    Setup2.HasVanishingLift.mono (w := w) (inv_anti₀ (by positivity) (pow_le_pow_right₀ hS1 (by omega))) hSizeAux.2.1
  have hZLeSQuarter : z ≤ S ^ ((1 : ℝ) / 4) := by
    apply ShavedTentWindows.le_fourth_root_of_pow_four_le hZNonneg
    calc z ^ 4 ≤ (2 * (m : ℝ) ^ 3) ^ 4 := pow_le_pow_left₀ hZNonneg hz2 4
      _ = 16 * (m : ℝ) ^ 12 := by ring
      _ ≤ (m : ℝ) ^ 400 := by
          have : (m : ℝ) ^ 16 ≤ (m : ℝ) ^ 400 := pow_le_pow_right₀ hm1 (by norm_num)
          have hSixteenLe : (16 : ℝ) ≤ (m : ℝ) ^ 4 := by
            have := pow_le_pow_left₀ (by norm_num) hm 4
            norm_num at this ⊢; linarith
          have : (16 : ℝ) * (m : ℝ) ^ 12 ≤ (m : ℝ) ^ 16 :=
            calc (16 : ℝ) * (m : ℝ) ^ 12 ≤ (m : ℝ) ^ 4 * (m : ℝ) ^ 12 :=
                  mul_le_mul_of_nonneg_right hSixteenLe (by positivity)
              _ = (m : ℝ) ^ 16 := by ring
          linarith
      _ ≤ S := hMPowFourHundredLeS
  have hSizeLeTwoHundredEll : w.supportedSet ≤ 200 * ℓ := by linarith [hSizeAux.2.2]
  have hEstimateAtHalfJ := hc w ω β S G (200 * ℓ) (1 / 20) h₀ (j₀ / 2) z Y b q₁ j₁ j₂ hreg hSizeLeTwoHundredEll (by linarith)
    (hLogSLeEll.trans (by linarith)) (hR.hLogLeBound.trans (by linarith)) hScaledEllPowLeSQuarter (by norm_num) (by norm_num)
    (by rw [one_div_one_div]; linarith) hHZeroPos hHZeroSmall hlt hIndexDiffLeSqrt hHalfJZeroPos hSc htY hTFourthLeG hPowerExpProperty hYAtInvSPow hEightPMulSPowLeB hLogLe hSizeParamsQOne hBLeQOne le_rfl hZLeSQuarter
  have hmem := ShavedTentWindows.logWindowWeight_mem_Icc (β := j₀ / 2) hOneLeScaledEll hHZeroPos hHZeroSmall j₁ j₂
  have hIS := ShavedTentWindows.log_window_integral_bounds hOneLeScaledEll hHZeroPos hHZeroSmall hHalfJZeroPos j₁ j₂
  obtain ⟨hst, hStepAux⟩ := ShavedTentWindows.single_layer_decreasing_and_le_one (β := j₀ / 2) hOneLeScaledEll hHZeroPos hHZeroSmall j₁ j₂
  have hPhiValid : ∀ P ∈ ω.S, IsDecreasingProfile 1 ((fun (_ : Nat.Primes) => singleLayerProfile fun μ => (φ μ).toNNReal) P) :=
    fun _ _ => hst
  have hΘ : ∀ P ∈ ω.S, ∀ n μ, (((fun (_ : Nat.Primes) => singleLayerProfile fun μ => (φ μ).toNNReal) P n μ : ℝ≥0) : ℝ) ≤ 1 :=
    fun _ _ => hStepAux
  have hA : (2 : ℝ) ^ h ≤ S ^ ((1 : ℝ) / 4) := by
    apply ShavedTentWindows.le_fourth_root_of_pow_four_le (by positivity)
    calc ((2 : ℝ) ^ h) ^ 4 ≤ (2 * (m : ℝ) ^ 6) ^ 4 := pow_le_pow_left₀ (by positivity) hR.hCastBound3 4
      _ = 16 * (m : ℝ) ^ 24 := by ring
      _ ≤ (m : ℝ) ^ 400 := by
          have : (m : ℝ) ^ 28 ≤ (m : ℝ) ^ 400 := pow_le_pow_right₀ hm1 (by norm_num)
          have hSixteenLe : (16 : ℝ) ≤ (m : ℝ) ^ 4 := by
            have := pow_le_pow_left₀ (by norm_num) hm 4
            norm_num at this ⊢; linarith
          have : (16 : ℝ) * (m : ℝ) ^ 24 ≤ (m : ℝ) ^ 28 :=
            calc (16 : ℝ) * (m : ℝ) ^ 24 ≤ (m : ℝ) ^ 4 * (m : ℝ) ^ 24 :=
                  mul_le_mul_of_nonneg_right hSixteenLe (by positivity)
              _ = (m : ℝ) ^ 28 := by ring
          linarith
      _ ≤ S := hMPowFourHundredLeS
  have hLambdaNonneg : (0 : ℝ) ≤ (200 * ℓ) ^ c := by positivity
  have hParamBound := ShavedTentWindows.scaled_error_le_inv_pow_thirty (h := h) hm hMPowFourHundredLeS hEllLeM hLambdaNonneg hScaledEllPowLeM hD0 hIndexDiffLeEllMulMPow hR.hCastBound3 hHLeTenEll
  have hInvMPowLeOne : ((m : ℝ) ^ 30)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hm1)
  have hOneDivSNonneg : 0 ≤ 1 / S := by positivity
  have hGLe := ShavedTentWindows.combined_cost_le_global_bound (h := h) (Λ := (200 * ℓ) ^ c) hm hMLeS hS hR.growth_scale.2.1 hTwoLeT hTFourthLeG2 hIS.1 hIS.2 htT hZNonneg hz2 hLambdaNonneg hScaledEllPowLeM
    hEllLeM hHLeTenEll
  have hRegularEstimate := has_approx_of_layer_slicing w hreg hA le_rfl hS1 rfl hSizeParamsQ hSizeParamsQOne hPhiValid hΘ hGLe
    (by rw [div_one] at hParamBound; linarith) hEstimateAtHalfJ
  rw [← ShavedTentWindows.dyadic_split_single_layer_eq_leaves (φ := φ) (fun μ => (hmem μ).1)]
  refine hRegularEstimate.mono48 ?_ ?_
  · rw [div_one]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [pow_add]
    exact ShavedTentWindows.combined_cost_le_log_and_scale_bound hm hMLeS hS hℓ hEllLeM htS hIS.1 hIS.2 hZEq hDBound hz2
      (one_le_pow₀ hOneLeScaledEll) (pow_le_pow_right₀ hOneLeScaledEll (by norm_num)) hHLeTenEll
  · exact hParamBound

end ZeroEstimates.Field.Quantitative2
