/- Reading edition
Derives explicit approximation bounds for iterated shaved tent profiles from a depth one
plateau hypothesis, using monotonicity of the bound predicate, power comparisons and
logarithmic size estimates.
-/

module
public import P.AuxiliaryBounds.I.IteratedShaveBumpExponent
public import P.AuxiliaryBounds.S.SmoothedBumpProfileTransfer
public import P.AuxiliaryBounds.F.FieldApproximationMonotonicity
public import P.AuxiliaryBounds.P.PrimeReductionAndWeightedBounds
public import P.AuxiliaryBounds.S.SingleLayerTentProfileTransferPart2
public import P.AuxiliaryBounds.T.TentBumpAndIteratedShaving

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace ZeroEstimates.Field.Quantitative2.ShavedTentBounds
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZeroEstimates.Field ZeroEstimates.Field.Quantitative2

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]


private theorem has_of_le_bounds {w : Setup2 L} {ω : PrimeWeights2} {S : ℝ} {n : ℕ} {σ : Type} [Fintype σ] [DecidableEq σ]
    {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0} {β : L ≃ₐ[ℚ] L} {q : σ → ℕ} [∀ α, NeZero (q α)] {B B' e e' : ℝ}
    (h : w.Has2 ω S n a β q B e) (hB : B ≤ B') (he : e ≤ e') : w.Has2 ω S n a β q B' e' :=
  fun X hX => (h X hX).mono hB he

private theorem pow_le_pow_of_le_of_le3 {x y : ℝ} {m n : ℕ} (hx : 1 ≤ x) (hxy : x ≤ y) (hmn : m ≤ n) :
    x ^ m ≤ y ^ n :=
  (pow_le_pow_left₀ (by linarith) hxy m).trans (pow_le_pow_right₀ (hx.trans hxy) hmn)

private theorem log_cast_pow_ceil_le {b : ℕ} {S xVal2 : ℝ} (hb : b ≠ 0) (hS : 1 ≤ S) (hL : 1 ≤ xVal2)
    (hlb : Real.log b ≤ 30 * xVal2) (hLogSLe5 : Real.log S ≤ xVal2) : Real.log ((b ^ 6 * ⌈S ^ 20⌉₊ : ℕ) : ℝ) ≤ 250 * xVal2 := by
  have hOneLeSPow : 1 ≤ S ^ 20 := one_le_pow₀ hS
  have hcpos : (0 : ℝ) < ⌈S ^ 20⌉₊ := by
    have : (0 : ℕ) < ⌈S ^ 20⌉₊ := Nat.ceil_pos.mpr (by linarith)
    exact_mod_cast this
  have hbCastNeZero : ((b : ℝ)) ≠ 0 := by exact_mod_cast hb
  have hceil : (⌈S ^ 20⌉₊ : ℝ) ≤ 2 * S ^ 20 := by
    have := Nat.ceil_lt_add_one (by linarith : (0 : ℝ) ≤ S ^ 20)
    linarith
  push_cast
  rw [Real.log_mul (pow_ne_zero 6 hbCastNeZero) hcpos.ne', Real.log_pow]
  have h2 : Real.log (⌈S ^ 20⌉₊ : ℝ) ≤ Real.log 2 + 20 * Real.log S := by
    calc Real.log (⌈S ^ 20⌉₊ : ℝ) ≤ Real.log (2 * S ^ 20) := Real.log_le_log hcpos hceil
      _ = Real.log 2 + 20 * Real.log S := by
        rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]; push_cast; ring
  have hScaleAux24 : Real.log 2 < 1 := by
    have := Real.log_two_lt_d9; linarith
  push_cast
  linarith

private theorem toNNReal_comp_eq_tentBump (η : ℝ) (l : ℝ) :
    (fun μ => (asymmetricTent η (μ / l)).toNNReal) = fun μ => tentBumpNN η (μ / l) := by
  funext μ
  simp only [tentBumpNN, tentBump, asymmetricTent]
  rw [max_comm]

theorem exists_exponent_integral_weight_bound (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (hP : DepthOnePlateauApproximation L) :
    ∃ c₁ : ℕ, ∀ c : ℕ, c₁ ≤ c → ∀ (w : Setup2 L) (ω : PrimeWeights2) (β : L ≃ₐ[ℚ] L) (S G xVal2 η l a : ℝ)
    (Y b q : ℕ) [NeZero b] [NeZero q],
    w.GrowthScale ω S G → w.supportedSet ≤ xVal2 → 100 ≤ xVal2 → Real.log S ≤ xVal2 → Real.log G ≤ xVal2 → xVal2 ^ c ≤ S ^ (1 / 4 : ℝ) →
    0 < η → η ≤ 1 / 5 → 1 / η ≤ xVal2 → S ^ c ≤ l → l ≤ a → a ^ c ≤ Y → a ^ 4 ≤ G →
    ω.SupportedIn (a ^ c) (Real.exp xVal2) → w.HasVanishingLift ω Y (S ^ c)⁻¹ →
    (∀ P ∈ ω.S, 8 * (P : ℝ) * S ^ 21 ≤ b) → Real.log b ≤ 30 * xVal2 →
    w.SizeParams ω S 1 (fun _ : Unit => q) → b ≤ q → Real.log q ≤ S ^ (1 / 4 : ℝ) →
    w.Has2 ω S 1 (fun (_ : Nat.Primes) (_ : Unit) => singleLayerProfile fun μ => iteratedShave xVal2 (tentBumpNN η) (μ / l)) β
      (fun _ => q) (l * (∫ x, (iteratedShave xVal2 (tentBumpNN η) x : ℝ)) * Real.log q + l * xVal2 ^ c₁) (xVal2 ^ c₁ / S) := by
  obtain ⟨cP, hPBound⟩ := hP
  obtain ⟨cardExponent, hCardEstimate⟩ := singleLayer_tent_transfer L (3 * cP)
  obtain ⟨auxiliaryOffset, hchain⟩ := exists_smoothed_bump_exponent L (cardExponent + 3)
  refine ⟨cP + cardExponent + auxiliaryOffset + 60, ?_⟩
  intro c hc w ω β S G xVal2 η l a Y b q _ _ hreg hcLarge hL hLogSLe5 hLPowLeG hLc hη hHalf hEtaAux hSl hla hPowerUpper haG hW hT hbData hlb hMemAll hbq hlq
  have hS : (100 : ℝ) ≤ S := hreg.1.1
  have hS1 : (1 : ℝ) ≤ S := by linarith
  have hOneLeL : (1 : ℝ) ≤ xVal2 := by linarith
  have hCPLeC : cP ≤ c := by omega
  have hCardExponentLeC : cardExponent ≤ c := by omega
  have hOffsetLeC : auxiliaryOffset ≤ c := by omega
  have hSixtyLeC : 60 ≤ c := by omega
  have hq4 : S ^ (1 / 4 : ℝ) ≤ S := by
    calc S ^ (1 / 4 : ℝ) ≤ S ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hS1 (by norm_num)
      _ = S := Real.rpow_one S
  have hL2 : xVal2 ^ 2 ≤ S ^ (1 / 4 : ℝ) := (pow_le_pow_right₀ hOneLeL (by omega : 2 ≤ c)).trans hLc
  have hLFourthLeSqrtS : xVal2 ^ 4 ≤ √S := by
    have h0 : 0 ≤ S ^ (1 / 4 : ℝ) := Real.rpow_nonneg (by linarith) _
    have h1 : (S ^ (1 / 4 : ℝ)) ^ 2 = √S := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
      norm_num
    calc xVal2 ^ 4 = (xVal2 ^ 2) ^ 2 := by ring
      _ ≤ (S ^ (1 / 4 : ℝ)) ^ 2 := pow_le_pow_left₀ (by positivity) hL2 2
      _ = √S := h1
  have hLSqLower : (10000 : ℝ) ≤ xVal2 ^ 2 := by
    calc (10000 : ℝ) = 100 * 100 := by norm_num
      _ ≤ xVal2 * xVal2 := mul_le_mul hL hL (by norm_num) (by linarith)
      _ = xVal2 ^ 2 := by ring
  have hScaledLLeCube2 : 10000 * xVal2 ≤ xVal2 ^ 3 := by
    have : xVal2 ^ 3 = xVal2 ^ 2 * xVal2 := by ring
    rw [this]
    exact mul_le_mul_of_nonneg_right hLSqLower (by linarith)
  have hMillionMulLLeFourth : 1000000 * xVal2 ≤ xVal2 ^ 4 := by
    calc 1000000 * xVal2 = (10000 * xVal2) * 100 := by ring
      _ ≤ xVal2 ^ 3 * xVal2 := mul_le_mul hScaledLLeCube2 hL (by norm_num) (by positivity)
      _ = xVal2 ^ 4 := by ring
  have hScaledLLeSqrtS : 100 * (250 * xVal2) ≤ √S := by linarith
  have hLFourthLeS : xVal2 ^ 4 ≤ S := by
    have h2 : √S ≤ S := by
      refine Real.sqrt_le_iff.mpr ⟨by linarith, ?_⟩
      have := mul_le_mul_of_nonneg_left hS1 (by linarith : (0 : ℝ) ≤ S)
      linarith
    exact hLFourthLeSqrtS.trans h2
  have hScaledLLeS : 250 * xVal2 ≤ S := by linarith
  have hCardDNonneg : (0 : ℝ) ≤ (Fintype.card w.D : ℝ) := by positivity
  have hd : (Fintype.card w.D : ℝ) ≤ xVal2 := w.card_index_le_scale.trans hcLarge
  have hLMulScaledLLeS : xVal2 * (250 * xVal2) ≤ S := by
    have e : xVal2 ^ 4 = xVal2 ^ 2 * xVal2 ^ 2 := by ring
    nlinarith [hLSqLower, hLFourthLeS]
  have hCardMulLeS : ∀ x : ℝ, x ≤ 250 * xVal2 → (Fintype.card w.D : ℝ) * x ≤ S := fun x hx =>
    (mul_le_mul_of_nonneg_left hx hCardDNonneg).trans ((mul_le_mul_of_nonneg_right hd (by linarith)).trans hLMulScaledLLeS)
  have hLPowCardLeS : xVal2 ^ cardExponent ≤ S := (pow_le_pow_right₀ hOneLeL hCardExponentLeC).trans (hLc.trans hq4)
  have hLPowOffsetLeQuarterPow : xVal2 ^ auxiliaryOffset ≤ S ^ (1 / 4 : ℝ) := (pow_le_pow_right₀ hOneLeL hOffsetLeC).trans hLc
  have hSc : S ≤ S ^ c := le_self_pow₀ hS1 (by omega)
  have hHundredLeEll : (100 : ℝ) ≤ l := by linarith
  have hOneLeEll : (1 : ℝ) ≤ l := by linarith
  have hScaleAux24 : (2 : ℝ) ≤ l := by linarith
  have hSPowSixtyLeEll : S ^ 60 ≤ l := (pow_le_pow_right₀ hS1 hSixtyLeC).trans hSl
  have hSPowCPLeEll : S ^ cP ≤ l := (pow_le_pow_right₀ hS1 hCPLeC).trans hSl
  have hLPowLeG : ∀ k, k ≤ 4 → l ^ k ≤ G := fun k hk => (pow_le_pow_of_le_of_le3 hOneLeEll hla hk).trans haG
  have hEllPowCPLeY : l ^ cP ≤ (Y : ℝ) := (pow_le_pow_of_le_of_le3 hOneLeEll hla hCPLeC).trans hPowerUpper
  have hPrimeBounds : ∀ P ∈ ω.S, l ^ 2 ≤ (P : ℝ) ∧ 2 * l ≤ (P : ℝ) ∧ l ^ cP ≤ (P : ℝ) ∧ Real.log P ≤ xVal2 ∧
      (P : ℝ) ≤ Real.exp xVal2 := by
    intro P hP
    obtain ⟨h1, h2⟩ := hW P hP
    have hEllSqLeP : l ^ 2 ≤ (P : ℝ) := (pow_le_pow_of_le_of_le3 hOneLeEll hla (by omega : 2 ≤ c)).trans h1
    have hPPos2 : (0 : ℝ) < (P : ℝ) := by exact_mod_cast P.prop.pos
    have hTwiceEllLeMulSelf : 2 * l ≤ l * l := mul_le_mul_of_nonneg_right hScaleAux24 (by linarith)
    refine ⟨hEllSqLeP, by linarith [hTwiceEllLeMulSelf, show l ^ 2 = l * l by ring], (pow_le_pow_of_le_of_le3 hOneLeEll hla hCPLeC).trans h1, ?_, h2⟩
    calc Real.log P ≤ Real.log (Real.exp xVal2) := Real.log_le_log hPPos2 h2
      _ = xVal2 := Real.log_exp xVal2
  have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne b)
  have hBLeSixthPow : (b : ℝ) ≤ (b : ℝ) ^ 6 := le_self_pow₀ hb1 (by norm_num)
  have hSPowLeNext : S ^ 20 ≤ S ^ 21 := pow_le_pow_right₀ hS1 (by norm_num)
  have hFourMulPSPowLeB : ∀ P ∈ ω.S, 4 * (P : ℝ) * S ^ 20 ≤ b := by
    intro P hP
    have hPPos2 : (0 : ℝ) ≤ (P : ℝ) := by positivity
    have := hbData P hP
    have : (P : ℝ) * S ^ 20 ≤ (P : ℝ) * S ^ 21 := mul_le_mul_of_nonneg_left hSPowLeNext hPPos2
    have : (0 : ℝ) ≤ (P : ℝ) * S ^ 21 := by positivity
    linarith
  have hceil : (1 : ℝ) ≤ (⌈S ^ 20⌉₊ : ℝ) := by
    have : (0 : ℕ) < ⌈S ^ 20⌉₊ := Nat.ceil_pos.mpr (by positivity)
    exact_mod_cast this
  have hq₁ : b ^ 6 * ⌈S ^ 20⌉₊ ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (NeZero.ne b)) (Nat.pos_iff_ne_zero.mp (Nat.ceil_pos.mpr (by positivity)))
  have : NeZero (b ^ 6 * ⌈S ^ 20⌉₊) := ⟨hq₁⟩
  have : NeZero (b ^ 6) := ⟨pow_ne_zero _ (NeZero.ne b)⟩
  have hLogModulusBound : Real.log ((b ^ 6 * ⌈S ^ 20⌉₊ : ℕ) : ℝ) ≤ 250 * xVal2 := log_cast_pow_ceil_le (NeZero.ne b) hS1 hOneLeL hlb hLogSLe5
  have hCardMulLogModulusLeS : (Fintype.card w.D : ℝ) * Real.log ((b ^ 6 * ⌈S ^ 20⌉₊ : ℕ) : ℝ) ≤ S := hCardMulLeS _ hLogModulusBound
  have hScaledSizeParams : w.SizeParams ω S 1 (fun _ : Unit => b ^ 6 * ⌈S ^ 20⌉₊) := by
    intro _
    refine ⟨hCardMulLogModulusLeS, fun P hP => ?_⟩
    push_cast
    have := hFourMulPSPowLeB P hP
    have hBSixLeScaled : (b : ℝ) ^ 6 ≤ (b : ℝ) ^ 6 * (⌈S ^ 20⌉₊ : ℝ) := le_mul_of_one_le_right (by positivity) hceil
    rw [pow_one]
    linarith
  have hBSixSizeParams : w.SizeParams ω S 1 (fun _ : Unit => b ^ 6) := by
    intro _
    refine ⟨?_, fun P hP => ?_⟩
    · push_cast
      rw [Real.log_pow]
      push_cast
      exact hCardMulLeS _ (by linarith)
    · push_cast
      rw [pow_one]
      linarith [hFourMulPSPowLeB P hP]
  have hScaledPSPowLeBSix : ∀ P ∈ ω.S, 100 * (P : ℝ) * S ^ 40 ≤ ((b ^ 6 : ℕ) : ℝ) := by
    intro P hP
    push_cast
    have hSevenLeP : (7 : ℝ) ≤ (P : ℝ) := by exact_mod_cast ω.primeGe P hP
    have h1 := hbData P hP
    have hSPowNonneg : (0 : ℝ) ≤ S ^ 21 := by positivity
    have h2 : 8 * S ^ 21 ≤ (b : ℝ) := by
      have := mul_le_mul_of_nonneg_right (by linarith : (1 : ℝ) ≤ (P : ℝ)) (by positivity : (0 : ℝ) ≤ 8 * S ^ 21)
      linarith
    have h3 : (8 * (P : ℝ) * S ^ 21) * (8 * S ^ 21) ≤ (b : ℝ) * b :=
      mul_le_mul h1 h2 (by positivity) (by positivity)
    have h4 : (b : ℝ) * b ≤ (b : ℝ) ^ 6 := by
      have : (b : ℝ) ^ 2 ≤ (b : ℝ) ^ 6 := pow_le_pow_right₀ hb1 (by norm_num)
      linarith
    have h5 : 100 * (P : ℝ) * S ^ 40 ≤ (8 * (P : ℝ) * S ^ 21) * (8 * S ^ 21) := by
      have e1 : (8 * (P : ℝ) * S ^ 21) * (8 * S ^ 21) = 64 * (P : ℝ) * S ^ 40 * S ^ 2 := by ring
      rw [e1]
      have hSSqLower : (10000 : ℝ) ≤ S ^ 2 := by
        calc (10000 : ℝ) = 100 * 100 := by norm_num
          _ ≤ S * S := mul_le_mul hS hS (by norm_num) (by linarith)
          _ = S ^ 2 := by ring
      have hPMulSPowNonneg : (0 : ℝ) ≤ (P : ℝ) * S ^ 40 := by positivity
      have := mul_le_mul_of_nonneg_left hSSqLower hPMulSPowNonneg
      linarith
    linarith
  have hW' : ω.SupportedIn (l ^ cP) (Real.exp (250 * xVal2)) := fun P hP =>
    ⟨(hPrimeBounds P hP).2.2.1, (hPrimeBounds P hP).2.2.2.2.trans (Real.exp_le_exp.mpr (by linarith))⟩
  have hT' : w.HasVanishingLift ω Y (S ^ cP)⁻¹ :=
    Setup2.HasVanishingLift.mono w (inv_anti₀ (by positivity) (pow_le_pow_right₀ hS1 hCPLeC)) hT
  obtain ⟨U, hMeasSet, hUStep, hUI, hUBound⟩ := hPBound w ω β S G (250 * xVal2) l Y (b ^ 6 * ⌈S ^ 20⌉₊) hreg (by linarith) (by linarith)
    (by linarith) (by linarith) hW' hT' hScaledLLeSqrtS hSPowCPLeEll
    (hLPowLeG 2 (by norm_num)) (hLPowLeG 3 (by norm_num)) (hLPowLeG 4 le_rfl) hEllPowCPLeY hScaledSizeParams hLogModulusBound
  have hLogPLeL : ∀ P ∈ ω.S, Real.log P ≤ xVal2 := fun P hP => (hPrimeBounds P hP).2.2.2.1
  have hScaledLLeLCube : 250 * xVal2 ≤ xVal2 ^ 3 := by linarith
  have hHasU : w.Has2 ω S 1 (fun (_ : Nat.Primes) (_ : Unit) => singleLayerProfile U) β (fun _ => b ^ 6 * ⌈S ^ 20⌉₊)
      (l * xVal2 ^ (3 * cP)) (200 / S) := by
    refine has_of_le_bounds hUBound ?_ le_rfl
    refine mul_le_mul_of_nonneg_left ?_ (by linarith)
    rw [pow_mul]
    exact pow_le_pow_left₀ (by linarith) hScaledLLeLCube cP
  have hPrimeLowerBounds : ∀ P ∈ ω.S, 7 ≤ (P : ℕ) ∧ 2 * l ≤ (P : ℝ) := fun P hP => ⟨ω.primeGe P hP, (hPrimeBounds P hP).2.1⟩
  have ht := hCardEstimate w ω β S G xVal2 l η (b ^ 6) (b ^ 6 * ⌈S ^ 20⌉₊) U hreg hcLarge (by linarith) hLogSLe5 hLogPLeL hLPowCardLeS
    (by linarith) hSPowSixtyLeEll (hLPowLeG 2 (by norm_num)) (hLPowLeG 4 le_rfl) hCardMulLogModulusLeS hη hHalf hEtaAux hScaleAux24 hPrimeLowerBounds hBSixSizeParams hScaledPSPowLeBSix rfl
    hMeasSet hUStep hUI hHasU
  rw [toNNReal_comp_eq_tentBump] at ht
  have hEtaPos : 0 < η := hη
  have ht' : w.Has2 ω S 1 (fun (_ : Nat.Primes) (_ : Unit) => singleLayerProfile fun μ => tentBumpNN η (μ / l)) β
      (fun _ => b ^ 6) (l * xVal2 ^ (cardExponent + 3)) (xVal2 ^ (cardExponent + 3) / S) := by
    refine has_of_le_bounds ht ?_ ?_
    · have hEllMulLPowNonneg : 0 ≤ l * xVal2 ^ cardExponent := by positivity
      calc l * xVal2 ^ cardExponent / η = (l * xVal2 ^ cardExponent) * (1 / η) := by ring
        _ ≤ (l * xVal2 ^ cardExponent) * xVal2 := mul_le_mul_of_nonneg_left      hEtaAux hEllMulLPowNonneg
        _ ≤ (l * xVal2 ^ cardExponent) * xVal2 ^ 3 := mul_le_mul_of_nonneg_left  (le_self_pow₀ hOneLeL (by norm_num)) hEllMulLPowNonneg
        _ = l * xVal2 ^ (cardExponent + 3) := by ring
    · have hS0 : 0 < S := by linarith
      have h1 : 900 * (1 / η) ≤ xVal2 ^ (cardExponent + 3) := by
        have h2 : xVal2 ^ 3 ≤ xVal2 ^ (cardExponent + 3) := pow_le_pow_right₀ hOneLeL (by omega)
        have h3 : 900 * (1 / η) ≤ 900 * xVal2 := by linarith
        linarith
      calc 900 / (η * S) = 900 * (1 / η) / S := by field_simp
        _ ≤ xVal2 ^ (cardExponent + 3) / S := div_le_div_of_nonneg_right h1 hS0.le
  have hc := hchain w ω β S G xVal2 l b (tentBumpNN η) hreg hcLarge hL hLogSLe5 hLogPLeL hLPowOffsetLeQuarterPow hSPowSixtyLeEll (hLPowLeG 2 (by norm_num))
    (fun P hP => (hPrimeBounds P hP).1) (measurable_tentBumpNN η) (tentBumpNN_le_one hη)
    (fun x hx => tentBumpNN_le_self hη hHalf x hx) (fun x hx => tentBumpNN_support_subset hη hHalf hScaleAux24 x hx) hbData hlb ht' q hMemAll
    hbq hlq
  refine has_of_le_bounds hc ?_ ?_
  · have : l * xVal2 ^ auxiliaryOffset ≤ l * xVal2 ^ (cP + cardExponent + auxiliaryOffset + 60) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hOneLeL (by omega)) (by linarith)
    linarith
  · exact div_le_div_of_nonneg_right (pow_le_pow_right₀ hOneLeL (by omega)) (by linarith)

end ZeroEstimates.Field.Quantitative2.ShavedTentBounds
