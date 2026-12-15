/- Reading edition
Shows, under an assumed approximation hypothesis, a uniform exponent exists so that
iterated shaved tent bumps satisfy the required bound property for any Galois twist and
admissible parameters.
-/

module
public import P.AuxiliaryBounds.I.IteratedShaveBumpExponent
public import P.AuxiliaryBounds.S.SmoothedBumpProfileTransfer
public import P.AuxiliaryBounds.P.PrimeReductionAndWeightedBounds
public import P.AuxiliaryBounds.T.TentBumpAndIteratedShaving
public import P.AuxiliaryBounds.S.ShavedTentBoundArithmetic

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace ZeroEstimates.Field.Quantitative2
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem Setup2.Has2.mono48 {w : Setup2 L} {ω : PrimeWeights2} {S : ℝ} {n : ℕ} {σ : Type} [Fintype σ] [DecidableEq σ]
    {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0} {β : L ≃ₐ[ℚ] L} {q : σ → ℕ} [∀ α, NeZero (q α)] {B B' e e' : ℝ}
    (h : w.Has2 ω S n a β q B e) (hB : B ≤ B') (he : e ≤ e') : w.Has2 ω S n a β q B' e' := by
  intro X hX
  obtain ⟨y, f, hy, hMapProperty, hfe, hf⟩ := h X hX
  exact ⟨y, f, ⟨hy.fin, hy.mean, hy.range, hy.ht.trans hB⟩, hMapProperty, hfe.trans he, hf⟩

set_option maxHeartbeats 800000 in
theorem exists_shaved_tent_bound (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (hP : DepthOnePlateauApproximation L) :
    ∃ c : ℕ, ∀ (w : Setup2 L) (ω : PrimeWeights2) (β : L ≃ₐ[ℚ] L) (S G xVal2 η l a : ℝ) (Y b q : ℕ) [NeZero b] [NeZero q],
    w.GrowthScale ω S G → w.supportedSet ≤ xVal2 → 100 ≤ xVal2 → Real.log S ≤ xVal2 → Real.log G ≤ xVal2 → xVal2 ^ c ≤ S ^ (1 / 4 : ℝ) →
    0 < η → η ≤ 1 / 5 → 1 / η ≤ xVal2 → S ^ c ≤ l → l ≤ a → a ^ c ≤ Y → a ^ 4 ≤ G →
    ω.SupportedIn (a ^ c) (Real.exp xVal2) → w.HasVanishingLift ω Y (S ^ c)⁻¹ →
    (∀ P ∈ ω.S, 8 * (P : ℝ) * S ^ 21 ≤ b) → Real.log b ≤ 30 * xVal2 →
    w.SizeParams ω S 1 (fun _ : Unit => q) → b ≤ q → Real.log q ≤ S ^ (1 / 4 : ℝ) →
    w.Has2 ω S 1 (fun (_ : Nat.Primes) (_ : Unit) => singleLayerProfile fun μ => iteratedShave xVal2 (tentBumpNN η) (μ / l)) β
      (fun _ => q) (l * (∫ x, (iteratedShave xVal2 (tentBumpNN η) x : ℝ)) * Real.log q + l * xVal2 ^ c) (xVal2 ^ c / S) := by
  obtain ⟨c₁, hc₁⟩ := hP
  obtain ⟨c₂, hc₂⟩ := singleLayer_tent_transfer L (3 * c₁)
  obtain ⟨c₃, hc₃⟩ := exists_smoothed_bump_exponent L (c₂ + 3)
  refine ⟨c₁ + c₂ + c₃ + 60, ?_⟩
  intro w ω β S G xVal2 η l a Y b q _ _ hreg hCLarge hL hLogLeS hGProperty hLc hEta hη hEtaAux hSPowLeL hla hPowerUpper haG hW hT hb hlb hq hbq hlq
  set c := c₁ + c₂ + c₃ + 60 with hcEq
  have hHundredLeS : 100 ≤ S := hreg.1.1
  have hd : (Fintype.card w.D : ℝ) ≤ xVal2 := w.card_index_le_scale.trans hCLarge
  have hCardDNonneg : (0 : ℝ) ≤ Fintype.card w.D := Nat.cast_nonneg _
  have hS1 : 1 ≤ S := by linarith
  have hS0 : 0 ≤ S := by linarith
  have hOneLeL : 1 ≤ xVal2 := by linarith
  have hSc : S ≤ S ^ c := le_self_pow₀ hS1 (by omega)
  have hHundredLeEll : 100 ≤ l := by linarith
  have hOneLeEll : 1 ≤ l := by linarith
  have hOneLeA : 1 ≤ a := hOneLeEll.trans hla
  have hLFourthLeS : xVal2 ^ 4 ≤ S := pow_four_le_of_pow_le_rpow_quarter (by omega) hL hS0 hLc
  have hq4 : S ^ (1 / 4 : ℝ) ≤ S := by
    have := Real.rpow_le_rpow_of_exponent_le hS1 (show (1 / 4 : ℝ) ≤ 1 by norm_num)
    rwa [Real.rpow_one] at this
  have hQuarterPowLeSqrt : S ^ (1 / 4 : ℝ) ≤ √S := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le hS1 (by norm_num)
  have hLPowLePowC : ∀ m : ℕ, m ≤ c → xVal2 ^ m ≤ xVal2 ^ c := fun m hm => pow_le_pow_right₀ hOneLeL hm
  have hScaledLLeS : 250 * xVal2 ≤ S := by nlinarith [pow_le_pow_left₀ (by linarith : (0:ℝ) ≤ 100) hL 3]
  have hPa : ∀ P ∈ ω.S, a ^ c ≤ (P : ℝ) := fun P hP => (hW P hP).1
  have hLogPLeL : ∀ P ∈ ω.S, Real.log P ≤ xVal2 := fun P hP => by
    have hpos : (0 : ℝ) < P := lt_of_lt_of_le (by positivity) (hPa P hP)
    exact (Real.log_le_iff_le_exp hpos).2 (hW P hP).2
  have hASqLePowC : a ^ 2 ≤ a ^ c := pow_le_pow_right₀ hOneLeA (by omega)
  have hEllSqLeP : ∀ P ∈ ω.S, l ^ 2 ≤ (P : ℝ) := fun P hP =>
    (pow_le_pow_left₀ (by linarith) hla 2).trans (hASqLePowC.trans (hPa P hP))
  have hTwiceEllLeP : ∀ P ∈ ω.S, 2 * l ≤ (P : ℝ) := fun P hP => by nlinarith [hEllSqLeP P hP]
  have hPrimeLowerBounds : ∀ P ∈ ω.S, 7 ≤ (P : ℕ) ∧ 2 * l ≤ P := fun P hP => by
    refine ⟨?_, hTwiceEllLeP P hP⟩
    have : (7 : ℝ) ≤ P := by linarith [hTwiceEllLeP P hP]
    exact_mod_cast this
  have hEllSqLeG : l ^ 2 ≤ G := (pow_le_pow_of_base_and_exponent_le hOneLeEll hla (by norm_num)).trans haG
  have hEllCubeLeG : l ^ 3 ≤ G := (pow_le_pow_of_base_and_exponent_le hOneLeEll hla (by norm_num)).trans haG
  have hEllFourthLeG : l ^ 4 ≤ G := (pow_le_pow_left₀ (by linarith) hla 4).trans haG
  have hSPowSixtyLeEll : S ^ 60 ≤ l := (pow_le_pow_right₀ hS1 (by omega)).trans hSPowLeL
  have hBNeZero : b ≠ 0 := NeZero.ne b
  have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hBNeZero
  have hCeilSPowNeZero : ⌈S ^ 20⌉₊ ≠ 0 := by
    intro h0; rw [Nat.ceil_eq_zero] at h0; have : (0 : ℝ) < S ^ 20 := by positivity
    linarith
  haveI : NeZero (b ^ 6 * ⌈S ^ 20⌉₊) := ⟨Nat.mul_ne_zero (pow_ne_zero 6 hBNeZero) hCeilSPowNeZero⟩
  haveI : NeZero (b ^ 6) := ⟨pow_ne_zero 6 hBNeZero⟩
  have hLogProductLeScaledL : Real.log ((b ^ 6 * ⌈S ^ 20⌉₊ : ℕ) : ℝ) ≤ 250 * xVal2 := log_pow_mul_ceil_pow_le hBNeZero hS1 hOneLeL hlb hLogLeS
  have hBLeSixthPow : (b : ℝ) ≤ (b : ℝ) ^ 6 := le_self_pow₀ hb1 (by norm_num)
  have hb2 : (b : ℝ) ^ 2 ≤ (b : ℝ) ^ 6 := pow_le_pow_right₀ hb1 (by norm_num)
  have hPb : ∀ P ∈ ω.S, 4 * (P : ℝ) * S ^ 20 ≤ b := fun P hP => by
    have h := hb P hP
    have hP0 : (0 : ℝ) ≤ P := Nat.cast_nonneg _
    have : S ^ 20 ≤ S ^ 21 := pow_le_pow_right₀ hS1 (by norm_num)
    nlinarith
  have hLMulScaledLLeS : xVal2 * (250 * xVal2) ≤ S := by nlinarith [pow_le_pow_left₀ (by linarith : (0:ℝ) ≤ 100) hL 2]
  have hProductCondition : w.SizeParams ω S 1 (fun _ : Unit => b ^ 6 * ⌈S ^ 20⌉₊) := fun _ => by
    refine ⟨?_, fun P hP => ?_⟩
    · calc (Fintype.card w.D : ℝ) * Real.log ((b ^ 6 * ⌈S ^ 20⌉₊ : ℕ) : ℝ) ≤ (Fintype.card w.D : ℝ) * (250 * xVal2) :=
            mul_le_mul_of_nonneg_left hLogProductLeScaledL hCardDNonneg
        _ ≤ xVal2 * (250 * xVal2) := mul_le_mul_of_nonneg_right hd (by linarith)
        _ ≤ S := hLMulScaledLLeS
    have hc : S ^ 20 ≤ (⌈S ^ 20⌉₊ : ℝ) := Nat.le_ceil _
    push_cast
    have h1 := hPb P hP
    have hP0 : (0 : ℝ) ≤ P := Nat.cast_nonneg _
    rw [pow_one]
    calc 4 * (P : ℝ) * S ^ 20 ≤ b := h1
      _ ≤ (b : ℝ) ^ 6 := hBLeSixthPow
      _ = (b : ℝ) ^ 6 * 1 := (mul_one _).symm
      _ ≤ (b : ℝ) ^ 6 * ⌈S ^ 20⌉₊ := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact (one_le_pow₀ hS1).trans hc
  have hT₁ : w.HasVanishingLift ω Y (S ^ c₁)⁻¹ :=
    Setup2.HasVanishingLift.mono (w := w) (inv_anti₀ (by positivity) (pow_le_pow_right₀ hS1 (by omega))) hT
  have hW₁ : ω.SupportedIn (l ^ c₁) (Real.exp (250 * xVal2)) := fun P hP => by
    refine ⟨(pow_le_pow_of_base_and_exponent_le hOneLeEll hla (by omega)).trans (hW P hP).1, (hW P hP).2.trans ?_⟩
    exact Real.exp_le_exp.2 (by linarith)
  have hsq : 100 * (250 * xVal2) ≤ √S := by
    have h4 : xVal2 ^ 4 ≤ xVal2 ^ c := hLPowLePowC 4 (by omega)
    have h3 : 25000 * xVal2 ≤ xVal2 ^ 4 := by nlinarith [pow_le_pow_left₀ (by linarith : (0:ℝ) ≤ 100) hL 3]
    linarith [hLc.trans hQuarterPowLeSqrt]
  obtain ⟨U, hMeasSet, hStepLe, hSetAux, hMuLeHi⟩ := hc₁ w ω β S G (250 * xVal2) l Y (b ^ 6 * ⌈S ^ 20⌉₊) hreg (by linarith) (by linarith)
    (by linarith) (by linarith) hW₁ hT₁ hsq ((pow_le_pow_right₀ hS1 (by omega)).trans hSPowLeL) hEllSqLeG hEllCubeLeG hEllFourthLeG
    ((pow_le_pow_of_base_and_exponent_le hOneLeEll hla (by omega)).trans hPowerUpper) hProductCondition hLogProductLeScaledL
  have hScaledLPowLe : (250 * xVal2) ^ c₁ ≤ xVal2 ^ (3 * c₁) := by
    rw [pow_mul]
    apply pow_le_pow_left₀ (by linarith)
    have hHundredSqLeLSq : (100 : ℝ) * 100 ≤ xVal2 * xVal2 := mul_le_mul hL hL (by norm_num) (by linarith)
    calc 250 * xVal2 ≤ (xVal2 * xVal2) * xVal2 := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
      _ = xVal2 ^ 3 := by ring
  have hMuBound := hMuLeHi.mono48 (mul_le_mul_of_nonneg_left hScaledLPowLe (by linarith)) le_rfl
  have hSixthPowCondition : w.SizeParams ω S 1 (fun _ : Unit => b ^ 6) := fun _ => by
    refine ⟨?_, fun P hP => ?_⟩
    · push_cast
      rw [Real.log_pow]
      push_cast
      have hCardMulLogLe : (Fintype.card w.D : ℝ) * (6 * Real.log b) ≤ (Fintype.card w.D : ℝ) * (250 * xVal2) :=
        mul_le_mul_of_nonneg_left (by linarith) hCardDNonneg
      have h7 : (Fintype.card w.D : ℝ) * (250 * xVal2) ≤ xVal2 * (250 * xVal2) := mul_le_mul_of_nonneg_right hd (by linarith)
      linarith
    · push_cast; rw [pow_one]; exact (hPb P hP).trans hBLeSixthPow
  have hPrimeProductLeBSixth : ∀ P ∈ ω.S, 100 * (P : ℝ) * S ^ 40 ≤ (b ^ 6 : ℕ) := fun P hP => by
    have h := hb P hP
    have hP1 : (1 : ℝ) ≤ P := by linarith [hTwiceEllLeP P hP]
    have hProductSqLeBSq : (8 * (P : ℝ) * S ^ 21) ^ 2 ≤ (b : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) h 2
    have hSPowMulSq : S ^ 40 * S ^ 2 = S ^ 42 := by ring
    have : 100 * (P : ℝ) * S ^ 40 ≤ (8 * (P : ℝ) * S ^ 21) ^ 2 := by
      have hHundredLeSSq : (100 : ℝ) ≤ S ^ 2 := (by norm_num : (100 : ℝ) ≤ 100 ^ 2).trans (pow_le_pow_left₀ (by norm_num) hHundredLeS 2)
      have hPrimeMulSPowNonneg : 0 ≤ (P : ℝ) * S ^ 40 := by positivity
      have hHundredLeScaledPSq : (100 : ℝ) ≤ 64 * (P : ℝ) * S ^ 2 := by
        have : S ^ 2 ≤ (P : ℝ) * S ^ 2 := le_mul_of_one_le_left (by positivity) hP1
        linarith
      have key : (8 * (P : ℝ) * S ^ 21) ^ 2 - 100 * (P : ℝ) * S ^ 40 =
          ((P : ℝ) * S ^ 40) * (64 * (P : ℝ) * S ^ 2 - 100) := by ring
      have : 0 ≤ ((P : ℝ) * S ^ 40) * (64 * (P : ℝ) * S ^ 2 - 100) := mul_nonneg hPrimeMulSPowNonneg (by linarith)
      linarith
    push_cast
    linarith
  have hHundredLLeSqrtS : 100 * xVal2 ≤ √S := by
    have h1 : 100 * xVal2 ≤ xVal2 ^ 2 := by rw [sq]; exact mul_le_mul_of_nonneg_right hL (by linarith)
    linarith [hLPowLePowC 2 (by omega), hLc, hQuarterPowLeSqrt]
  have hSecondEstimate := hc₂ w ω β S G xVal2 l η (b ^ 6) (b ^ 6 * ⌈S ^ 20⌉₊) U hreg hCLarge (by linarith) hLogLeS hLogPLeL
    ((hLPowLePowC c₂ (by omega)).trans (hLc.trans hq4)) hHundredLLeSqrtS
    hSPowSixtyLeEll hEllSqLeG hEllFourthLeG (hProductCondition ()).1 hEta hη hEtaAux (by linarith) hPrimeLowerBounds hSixthPowCondition hPrimeProductLeBSixth (by push_cast; ring) hMeasSet hStepLe hSetAux hMuBound
  have hScaledFamilyEq : (fun (_ : Nat.Primes) (_ : Unit) => singleLayerProfile fun μ => (asymmetricTent η (μ / l)).toNNReal) =
      (fun (_ : Nat.Primes) (_ : Unit) => singleLayerProfile fun μ => tentBumpNN η (μ / l)) := by
    funext P u
    congr 1
    funext μ
    simp only [tentBumpNN, tentBump, asymmetricTent]
    rw [max_comm]
  rw [hScaledFamilyEq] at hSecondEstimate
  have hAdjustedEstimate := hSecondEstimate.mono48 (div_eta_le_pow_add_three (le_trans zero_le_one hOneLeEll) hOneLeL hEta hEtaAux c₂)
    (const_div_le_pow_div (lt_of_lt_of_le one_pos hS1) hL hEta hEtaAux c₂)
  have hThirdEstimate := hc₃ w ω β S G xVal2 l b (tentBumpNN η) hreg hCLarge hL hLogLeS hLogPLeL (hLPowLePowC c₃ (by omega) |>.trans hLc) hSPowSixtyLeEll hEllSqLeG
    hEllSqLeP (measurable_tentBumpNN η) (tentBumpNN_le_one hEta) (fun x hx => tentBumpNN_le_self hEta hη x hx)
    (tentBumpNN_support_subset hEta hη (by linarith)) hb hlb hAdjustedEstimate q hq hbq hlq
  refine hThirdEstimate.mono48 ?_ ?_
  · exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (hLPowLePowC c₃ (by omega)) (le_trans zero_le_one hOneLeEll))
  · exact div_le_div_of_nonneg_right (hLPowLePowC c₃ (by omega)) hS0

end ZeroEstimates.Field.Quantitative2
