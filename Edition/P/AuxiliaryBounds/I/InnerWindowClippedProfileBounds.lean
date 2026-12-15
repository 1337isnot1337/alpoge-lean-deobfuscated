/- Reading edition
Derives approximation bounds for clipped inner window profiles from interval estimates at
a smaller exponent under admissible layer and modulus hypotheses.
-/

module
public import P.AuxiliaryBounds.R.RegularParameterRegime
public import P.AuxiliaryBounds.N.NumberFieldWeightedApproximationConditions
public import P.AuxiliaryBounds.P.PrimePowerReductionCompatibility
public import P.AuxiliaryBounds.Q.QuantitativeHypothesisMonotonicity
public import P.AuxiliaryBounds.S.SingleLayerTentProfileTransfer
public import P.AuxiliaryBounds.C.ColumnSliceAbelianProductBound
public import P.AuxiliaryBounds.S.SingleLayerAndInnerWindowProfiles

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace ZeroEstimates.Field.Quantitative2
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZeroEstimates.Field ZeroEstimates.RectangleRepresentation ZeroEstimates.ParameterBounds4

namespace ParameterBounds4

section ParamFacts
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
variable {w : Setup2 L} {κ : ℕ} {ω : PrimeWeights2} {g : ExtendedGridPoint} {Lp m h k Y : ℕ} {ℓ S G wd : ℝ}
  {iA tA : ℕ → ℕ} {σ : Type} [Fintype σ] [DecidableEq σ] {β : L ≃ₐ[ℚ] L}

theorem has_innerWindow_clip_profiles (hParams9 : w.FieldRegimeParams κ ω g Lp m h k Y ℓ S G wd) (hE : AdmissibleLayerIndices g Lp m h ℓ wd iA tA)
    (indexEquiv2 : σ ≃ Fin (2 ^ h) × Fin (2 ^ h)) {q : ℕ} [NeZero q] (hq : IsAdmissibleModulus κ ω m ℓ S wd (2 * m) q)
    {κ₃ : ℕ} (hTenLeKappa : 10 ≤ κ₃) (hKappaLe9 : κ₃ ≤ κ)
    (H : ∀ j₁ j₂ : ℤ, w.FieldRegimeParams κ₃ ω g Lp m h k Y ℓ S G wd → IsAdmissibleModulus κ₃ ω m ℓ S wd 1 q → 0 ≤ j₁ → j₁ ≤ j₂ →
      g.scaledLevel2 Lp / 2 * Real.exp (((j₂ : ℝ) + windowRadius (1 / 20) ((m : ℝ) ^ 40)⁻¹) * ((m : ℝ) ^ 40)⁻¹) ≤
        4 * ((m : ℝ) ^ 2 * wd) →
      w.Has2 ω S 1 (fun (_ : Nat.Primes) (α : Fin (2 ^ h)) => singleLayerProfile fun μ =>
          (clippedAffineRamp (2 ^ h) α (logWindowWeight ((fun x => (iteratedShave (200 * ℓ) (tentBumpNN (1 / 20)) x : ℝ))) (1 / 20) ((m : ℝ) ^ 40)⁻¹
            (g.scaledLevel2 Lp / 2) j₁ j₂ μ)).toNNReal) β (fun _ => q)
        ((2 : ℝ) ^ h * (Real.log q * (∫ μ, logWindowWeight ((fun x => (iteratedShave (200 * ℓ) (tentBumpNN (1 / 20)) x : ℝ))) (1 / 20) ((m : ℝ) ^ 40)⁻¹
            (g.scaledLevel2 Lp / 2) j₁ j₂ μ) +
          g.scaledLevel2 Lp / 2 * Real.exp (((j₂ : ℝ) + windowRadius (1 / 20) ((m : ℝ) ^ 40)⁻¹) * ((m : ℝ) ^ 40)⁻¹) *
            (200 * ℓ) ^ κ₃))
        ((m : ℝ) ^ 30)⁻¹) :
    w.Has2 ω S (2 * m) (fun (_ : Nat.Primes) (x : σ) => singleLayerProfile fun ν =>
              (clippedAffineRamp (2 ^ h) (2 ^ h - 1 - ((indexEquiv2 x).1 : ℕ)) (innerWindow g Lp m ℓ wd ν)).toNNReal) β (fun _ => q)
        ((2 : ℝ) ^ h * ((2 : ℝ) ^ h * (5 * (m * (m * wd)) * (200 * ℓ) ^ κ)) + S ^ 31)
        ((2 : ℝ) ^ h * ((m : ℝ) ^ 30)⁻¹ + 1 / S) := by
  classical
  have hR1 := hParams9.1
  have hReg := hParams9.growth_scale
  have hreg := hR1.growth_scale
  have hRegAux := hR1.hKappaBound10
  have hmLarge : (10 : ℝ) ^ 6 ≤ m := hR1.m_ge
  have hm1 : (1 : ℝ) ≤ m := le_trans (by norm_num) hmLarge
  have hTwoLeMReal : (2 : ℝ) ≤ m := le_trans (by norm_num) hmLarge
  have hTwoLeM : 2 ≤ m := by exact_mod_cast hTwoLeMReal
  have hS1 : (1 : ℝ) ≤ S := by linarith [hreg.1]
  have hOneLeEll : (1 : ℝ) ≤ ℓ := by linarith [hR1.hBaseBound9]
  have hFactorBound : (1 : ℝ) ≤ 200 * ℓ := by linarith
  have hEllLeM : 200 * ℓ ≤ m := le_trans (le_self_pow₀ hFactorBound (by omega)) hR1.hEllSqBound
  have hMPowLeS : (m : ℝ) ^ 13 ≤ S := le_trans (pow_le_pow_right₀ hm1 (by omega)) hR1.hMPowLe3
  have hSPowLeWd : S ^ 10 ≤ wd := pow_ten_le_width hR1
  have hWdPos : 0 < wd := lt_of_lt_of_le (by positivity) hSPowLeWd
  have hA : (2 : ℝ) ^ h ≤ 2 * (m : ℝ) ^ 6 := hR1.hCastBound3
  have hA1 : (1 : ℝ) ≤ 2 ^ h := one_le_pow₀ (by norm_num)
  have hTwoPowSqLe : (2 : ℝ) ^ h * (2 : ℝ) ^ h ≤ 4 * (m : ℝ) ^ 12 := by
    have := mul_le_mul hA hA (by positivity) (by positivity)
    nlinarith
  have hFourMPowLeS : 4 * (m : ℝ) ^ 12 ≤ S := by
    have : 4 * (m : ℝ) ^ 12 ≤ (m : ℝ) ^ 13 := by
      rw [pow_succ]
      nlinarith [pow_pos (show (0 : ℝ) < m by linarith) 12]
    linarith
  have hCardFinLeS : (Fintype.card (Fin (2 ^ h)) : ℝ) ≤ S := by
    rw [Fintype.card_fin]
    push_cast
    nlinarith
  have hCardProdLeS : (Fintype.card (Fin (2 ^ h) × Fin (2 ^ h)) : ℝ) ≤ S := by
    rw [Fintype.card_prod, Fintype.card_fin]
    push_cast
    linarith
  have hA2 : (((2 ^ h : ℕ) : ℝ)) ^ 2 ≤ S := by
    push_cast
    nlinarith
  have hLogBound : ∀ n : ℕ, n ≤ 2 * m → ∀ P ∈ ω.S, (n : ℝ) * Real.log P ≤ S := by
    intro n hn P hP
    have hl := hR1.hLogPrimeLe2 P hP
    have hLogNonneg : 0 ≤ Real.log P := Real.log_nonneg (by exact_mod_cast P.2.one_lt.le)
    have hn' : (n : ℝ) ≤ 2 * m := by exact_mod_cast hn
    have hEllLeM3 : ℓ ≤ m := by linarith
    calc (n : ℝ) * Real.log P ≤ (2 * m) * m := mul_le_mul hn' (hl.trans hEllLeM3) hLogNonneg (by positivity)
      _ ≤ (m : ℝ) ^ 3 := by nlinarith [sq_nonneg (m : ℝ)]
      _ ≤ (m : ℝ) ^ 13 := pow_le_pow_right₀ hm1 (by norm_num)
      _ ≤ S := hMPowLeS
  have hj : 0 < g.scaledLevel2 Lp := by
    unfold ExtendedGridPoint.scaledLevel2 ExtendedGridPoint.levelScale2
    exact mul_pos g.beta_pos (Real.exp_pos _)
  have hNormLeMWd : g.scaledLevel2 Lp ≤ (m : ℝ) * wd := by
    calc g.scaledLevel2 Lp ≤ g.scaledLevel2 Lp * (m : ℝ) ^ (40 * κ + 2) :=
          le_mul_of_one_le_right hj.le (one_le_pow₀ hm1)
      _ ≤ wd := hR1.hLowerLe
      _ ≤ (m : ℝ) * wd := le_mul_of_one_le_left hWdPos.le hm1
  obtain ⟨hj₂, hJBound⟩ := logCutIndex_bounds hTwoLeMReal hj hNormLeMWd
  have hMWdLeSq : (m : ℝ) * wd ≤ (m : ℝ) ^ 2 * wd := by
    rw [sq, mul_assoc]
    exact le_mul_of_one_le_left (by positivity) hm1
  have hTripleLe := hJBound.trans (show 3 * ((m : ℝ) * wd) ≤ 4 * ((m : ℝ) ^ 2 * wd) by linarith)
  have H1 := H 0 (logCutIndex g Lp m ((m : ℝ) * wd)) (hParams9.mono hTenLeKappa hKappaLe9)
    (admissibleModulus_mono hR1 hKappaLe9 (admissibleModulus_one_of_double hR1 hq)) le_rfl hj₂ hTripleLe
  have hint := integral_innerWindow_le hTwoLeM hOneLeEll hWdPos hj hE
  have hIntNonneg : 0 ≤ ∫ μ, innerWindow g Lp m ℓ wd μ :=
    integral_nonneg fun μ => (innerWindow_mem_unit hTwoLeM hOneLeEll μ).1
  have hOneLeQ : (1 : ℝ) ≤ q := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have hLogQNonneg : 0 ≤ Real.log q := Real.log_nonneg hOneLeQ
  have hlq : Real.log q ≤ m * ℓ ^ 2 := hq.2
  have hPowKappaMono : (200 * ℓ) ^ κ₃ ≤ (200 * ℓ) ^ κ := pow_le_pow_right₀ hFactorBound hKappaLe9
  have hP0 : 0 ≤ (200 * ℓ) ^ κ := by positivity
  have hpow2 : 2 * ℓ ^ 2 ≤ (200 * ℓ) ^ κ := by
    calc 2 * ℓ ^ 2 ≤ (200 * ℓ) ^ 2 := by nlinarith
      _ ≤ (200 * ℓ) ^ κ := pow_le_pow_right₀ hFactorBound (by omega)
  have hMWdNonneg : 0 ≤ (m : ℝ) * wd := by positivity
  have hExpTermNonneg : 0 ≤ g.scaledLevel2 Lp / 2 * Real.exp (((logCutIndex g Lp m ((m : ℝ) * wd) : ℝ) +
      windowRadius (1 / 20) ((m : ℝ) ^ 40)⁻¹) * ((m : ℝ) ^ 40)⁻¹) := by positivity
  have hLogQIntegral : Real.log q * (∫ μ, innerWindow g Lp m ℓ wd μ) +
      g.scaledLevel2 Lp / 2 * Real.exp (((logCutIndex g Lp m ((m : ℝ) * wd) : ℝ) +
        windowRadius (1 / 20) ((m : ℝ) ^ 40)⁻¹) * ((m : ℝ) ^ 40)⁻¹) * (200 * ℓ) ^ κ₃ ≤
      5 * (m * (m * wd)) * (200 * ℓ) ^ κ := by
    have h1 : Real.log q * (∫ μ, innerWindow g Lp m ℓ wd μ) ≤ (m * ℓ ^ 2) * (2 * ((m : ℝ) * wd)) :=
      mul_le_mul hlq hint hIntNonneg (by positivity)
    have h2 := mul_le_mul hJBound hPowKappaMono (by positivity) (by positivity)
    have h3 : (m * ℓ ^ 2) * (2 * ((m : ℝ) * wd)) ≤ (m * ((m : ℝ) * wd)) * (200 * ℓ) ^ κ := by
      calc (m * ℓ ^ 2) * (2 * ((m : ℝ) * wd)) = (m * ((m : ℝ) * wd)) * (2 * ℓ ^ 2) := by ring
        _ ≤ (m * ((m : ℝ) * wd)) * (200 * ℓ) ^ κ := mul_le_mul_of_nonneg_left hpow2 (by positivity)
    have h4 : 3 * ((m : ℝ) * wd) * (200 * ℓ) ^ κ ≤ 4 * (m * ((m : ℝ) * wd)) * (200 * ℓ) ^ κ := by
      have : 3 * ((m : ℝ) * wd) ≤ 4 * (m * ((m : ℝ) * wd)) := by nlinarith
      exact mul_le_mul_of_nonneg_right this hP0
    have h5 : 0 ≤ (m * ((m : ℝ) * wd)) * (200 * ℓ) ^ κ := by positivity
    linarith
  have hScaledBound := mul_le_mul_of_nonneg_left hLogQIntegral (show (0 : ℝ) ≤ 2 ^ h by positivity)
  have hMPowLeWd : (m : ℝ) ^ 7 ≤ wd :=
    le_trans (le_trans (pow_le_pow_right₀ hm1 (by norm_num : 7 ≤ 13)) hMPowLeS)
      (le_trans (le_self_pow₀ hS1 (by norm_num)) hSPowLeWd)
  have hOneLeWd : 1 ≤ wd := le_trans (one_le_pow₀ hm1) hMPowLeWd
  have hEllPowLeM : (200 * ℓ) ^ κ ≤ m := hR1.hEllSqBound
  have hGBound : (2 : ℝ) ^ h * ((2 : ℝ) ^ h * (5 * (m * (m * wd)) * (200 * ℓ) ^ κ)) ≤ G := by
    have h7 : (m : ℝ) ^ 7 ≤ wd ^ 3 := hMPowLeWd.trans (le_self_pow₀ hOneLeWd (by norm_num))
    have hPowNonneg : 0 ≤ (m : ℝ) ^ 8 * wd ^ 4 := by positivity
    calc (2 : ℝ) ^ h * ((2 : ℝ) ^ h * (5 * (m * (m * wd)) * (200 * ℓ) ^ κ))
        = ((2 : ℝ) ^ h * (2 : ℝ) ^ h) * (5 * (m * (m * wd)) * (200 * ℓ) ^ κ) := by ring
      _ ≤ (4 * (m : ℝ) ^ 12) * (5 * (m * (m * wd)) * m) :=
          mul_le_mul hTwoPowSqLe (mul_le_mul_of_nonneg_left hEllPowLeM (by positivity)) (by positivity) (by positivity)
      _ = 20 * ((m : ℝ) ^ 8 * wd) * (m : ℝ) ^ 7 := by ring
      _ ≤ 20 * ((m : ℝ) ^ 8 * wd) * wd ^ 3 := mul_le_mul_of_nonneg_left h7 (by positivity)
      _ = 20 * ((m : ℝ) ^ 8 * wd ^ 4) := by ring
      _ ≤ 256 * ((m : ℝ) ^ 8 * wd ^ 4) := by nlinarith
      _ = (4 * ((m : ℝ) ^ 2 * wd)) ^ 4 := by ring
      _ ≤ G := hR1.hPowFourLe
  have hInnerLeG : (2 : ℝ) ^ h * (5 * (m * (m * wd)) * (200 * ℓ) ^ κ) ≤ G :=
    le_trans (le_mul_of_one_le_left (by positivity) hA1) hGBound
  have hmeas : ∀ α : ℕ, Measurable fun ν => (clippedAffineRamp (2 ^ h) α (innerWindow g Lp m ℓ wd ν)).toNNReal :=
    fun α => measurable_clip_innerWindow g Lp m (2 ^ h) α ℓ wd
  have hToNNRealLe : ∀ (α : ℕ) μ, (clippedAffineRamp (2 ^ h) α (innerWindow g Lp m ℓ wd μ)).toNNReal ≤ 1 :=
    fun α μ => clip_toNNReal_le_one _ _ _
  have H2 : w.Has2 ω S 1 (fun (_ : Nat.Primes) (α : Fin (2 ^ h)) => singleLayerProfile fun ν =>
      (clippedAffineRamp (2 ^ h) α (innerWindow g Lp m ℓ wd ν)).toNNReal) β (fun _ => q)
      ((2 : ℝ) ^ h * (5 * (m * (m * wd)) * (200 * ℓ) ^ κ)) ((m : ℝ) ^ 30)⁻¹ :=
    Setup2.Has2.mono' H1 hScaledBound le_rfl
  have hBoundedOne : HasUniformProfileBounds ω S 1 (fun (_ : Nat.Primes) (α : Fin (2 ^ h)) => singleLayerProfile fun ν =>
      (clippedAffineRamp (2 ^ h) α (innerWindow g Lp m ℓ wd ν)).toNNReal) :=
    uniformProfileBounds_singleLayer le_rfl (fun α => hmeas α) (fun α => hToNNRealLe α) hS1 hCardFinLeS (hLogBound 1 (by omega))
  have hHasTwoM : w.Has2 ω S (2 * m) (fun (_ : Nat.Primes) (α : Fin (2 ^ h)) => singleLayerProfile fun ν =>
      (clippedAffineRamp (2 ^ h) α (innerWindow g Lp m ℓ wd ν)).toNNReal) β (fun _ => q)
      ((2 : ℝ) ^ h * (5 * (m * (m * wd)) * (200 * ℓ) ^ κ)) ((m : ℝ) ^ 30)⁻¹ :=
    fun X hX => Setup2.HasWeightedApprox.raise_order_of_vanishing (by omega) hBoundedOne (H2 X hX)
  have hBoundedTwoM : HasUniformProfileBounds ω S (2 * m) (fun (_ : Nat.Primes) (α : Fin (2 ^ h)) => singleLayerProfile fun ν =>
      (clippedAffineRamp (2 ^ h) α (innerWindow g Lp m ℓ wd ν)).toNNReal) :=
    uniformProfileBounds_singleLayer (by omega) (fun α => hmeas α) (fun α => hToNNRealLe α) hS1 hCardFinLeS (hLogBound (2 * m) le_rfl)
  have hHasTwoM2 : w.Has2 ω S (2 * m) (fun (_ : Nat.Primes) (α : Fin (2 ^ h)) => singleLayerProfile fun ν =>
      (clippedAffineRamp (2 ^ h) (2 ^ h - 1 - (α : ℕ)) (innerWindow g Lp m ℓ wd ν)).toNNReal) β (fun _ => q)
      ((2 : ℝ) ^ h * (5 * (m * (m * wd)) * (200 * ℓ) ^ κ)) ((m : ℝ) ^ 30)⁻¹ := by
    refine HypothesisTransport.has_of_equiv Fin.revPerm (fun _ => rfl) hBoundedTwoM (fun P _ α => ?_) hHasTwoM
    have hα := α.isLt
    have hRevPerm : 2 ^ h - 1 - ((Fin.revPerm α : Fin (2 ^ h)) : ℕ) = (α : ℕ) := by
      simp only [Fin.revPerm_apply, Fin.val_rev]
      omega
    simp only [hRevPerm]
  have hHasAux := Setup2.Has2.abelianProd (w := w) hReg (A := 2 ^ h) hA2
    (s := fun (_ : Fin (2 ^ h)) (_ : Nat.Primes) (α : Fin (2 ^ h)) => singleLayerProfile fun ν =>
      (clippedAffineRamp (2 ^ h) (2 ^ h - 1 - (α : ℕ)) (innerWindow g Lp m ℓ wd ν)).toNNReal)
    (q := fun _ _ => q) (B := fun _ => (2 : ℝ) ^ h * (5 * (m * (m * wd)) * (200 * ℓ) ^ κ))
    (e := fun _ => ((m : ℝ) ^ 30)⁻¹) (fun _ => hInnerLeG)
    (by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      push_cast
      exact hGBound)
    (fun _ => inv_le_one_of_one_le₀ (one_le_pow₀ hm1))
    (fun _ P _ α => singleLayerProfile_decreasing (by omega) (hmeas _) (hToNNRealLe _))
    (fun _ P α d μ => singleLayerProfile_le_one (hToNNRealLe _) d μ)
    (hParams9.size_params_and_prime_power_bound hq hParams9.card_mul_m_mul_sq_le (Fin (2 ^ h) × Fin (2 ^ h))).1 (fun _ => hHasTwoM2)
  have hBoundedPair : HasUniformProfileBounds ω S (2 * m) (fun (_ : Nat.Primes) (y : Fin (2 ^ h) × Fin (2 ^ h)) => singleLayerProfile fun ν =>
      (clippedAffineRamp (2 ^ h) (2 ^ h - 1 - (y.1 : ℕ)) (innerWindow g Lp m ℓ wd ν)).toNNReal) :=
    uniformProfileBounds_singleLayer (by omega) (fun y => hmeas _) (fun y => hToNNRealLe _) hS1 hCardProdLeS (hLogBound (2 * m) le_rfl)
  have hSymm := HypothesisTransport.has_of_equiv indexEquiv2.symm (q := fun _ => q) (fun _ => rfl) hBoundedPair
    (a' := fun (_ : Nat.Primes) (x : σ) => singleLayerProfile fun ν =>
      (clippedAffineRamp (2 ^ h) (2 ^ h - 1 - ((indexEquiv2 x).1 : ℕ)) (innerWindow g Lp m ℓ wd ν)).toNNReal)
    (fun P _ y => by simp only [Equiv.apply_symm_apply]) hHasAux
  refine Setup2.Has2.mono' hSymm (le_of_eq ?_) (le_of_eq ?_)
  · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    ring
  · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    ring

end ParamFacts

end ParameterBounds4

end ZeroEstimates.Field.Quantitative2
