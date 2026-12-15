/- Reading edition
Earlier uniform version deriving approximation bounds for iterated shaved tent profiles
from a plateau hypothesis, using power comparisons, logarithmic size estimates and
monotonicity of the bound predicate.
-/

module
public import P.AuxiliaryBounds.I.IteratedShavingExponentBounds
public import P.AuxiliaryBounds.S.SingleLayerTentProfileTransferPart2
public import P.AuxiliaryBounds.T.TentBumpAndIteratedShaving

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroEstimates.ShavedTentBounds
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone

private theorem satisfiesStageHypotheses_mono {w : Setup2} {ω : PrimeWeights2} {S : ℝ} {n : ℕ} {σ : Type} [Fintype σ] [DecidableEq σ]
    {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0} {q : σ → ℕ} [∀ α, NeZero (q α)] {B B' e e' : ℝ}
    (h : w.Has2 ω S n a q B e) (hB : B ≤ B') (he : e ≤ e') : w.Has2 ω S n a q B' e' := by
  intro X hX
  obtain ⟨y, f, hy, hMapProperty, hfe, hf⟩ := h X hX
  exact ⟨y, f, ⟨hy.fin, hy.mean, hy.range, hy.ht.trans hB⟩, hMapProperty, hfe.trans he, hf⟩

private theorem pow_le_pow_of_le7 {x y : ℝ} {m n : ℕ} (hx : 1 ≤ x) (hxy : x ≤ y) (hmn : m ≤ n) :
    x ^ m ≤ y ^ n :=
  (pow_le_pow_left₀ (by linarith) hxy m).trans (pow_le_pow_right₀ (hx.trans hxy) hmn)

private theorem log_pow_mul_ceil_le {b : ℕ} {S L : ℝ} (hb : b ≠ 0) (hS : 1 ≤ S) (hL : 1 ≤ L)
    (hlb : Real.log b ≤ 30 * L) (hLogSLe7 : Real.log S ≤ L) : Real.log ((b ^ 6 * ⌈S ^ 20⌉₊ : ℕ) : ℝ) ≤ 250 * L := by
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

private theorem toNNReal_eq_profile (η : ℝ) (l : ℝ) :
    (fun μ => (asymmetricTent η (μ / l)).toNNReal) = fun μ => tentBumpNN η (μ / l) := by
  funext μ
  simp only [tentBumpNN, tentBump, asymmetricTent]
  rw [max_comm]

theorem exists_threshold_window_bound (hP : DepthOnePlateauApproximation) : ∃ c₁ : ℕ, ∀ c : ℕ, c₁ ≤ c → ∀ (w : Setup2) (ω : PrimeWeights2) (S G L η l a : ℝ)
    (Y b q : ℕ) [NeZero b] [NeZero q],
    GrowthScale ω S G → 100 ≤ L → Real.log S ≤ L → Real.log G ≤ L → L ^ c ≤ S ^ (1 / 4 : ℝ) →
    0 < η → η ≤ 1 / 5 → 1 / η ≤ L → S ^ c ≤ l → l ≤ a → a ^ c ≤ Y → a ^ 4 ≤ G →
    ω.SupportedIn (a ^ c) (Real.exp L) → ω.InDyadicRange Y (S ^ c)⁻¹ →
    (∀ P ∈ ω.S, 8 * (P : ℝ) * S ^ 21 ≤ b) → Real.log b ≤ 30 * L →
    SizeParams ω S 1 (fun _ : Unit => q) → b ≤ q → Real.log q ≤ S ^ (1 / 4 : ℝ) →
    w.Has2 ω S 1 (fun (_ : Nat.Primes) (_ : Unit) => singleLayerProfile fun μ => iteratedShave L (tentBumpNN η) (μ / l))
      (fun _ => q) (l * (∫ x, (iteratedShave L (tentBumpNN η) x : ℝ)) * Real.log q + l * L ^ c₁) (L ^ c₁ / S) := by
  obtain ⟨cP, hConstSpec⟩ := hP
  obtain ⟨cQ, hcQSpec⟩ := singleLayer_tent_transfer (3 * cP)
  obtain ⟨cA, hchain⟩ := exists_smoothed_bump_exponent (cQ + 3)
  refine ⟨cP + cQ + cA + 60, ?_⟩
  intro c hc w ω S G L η l a Y b q _ _ hreg hL hLogSLe7 hLPowLeG hLc hη hHalf hEtaL hSl hla hPowerUpper haG hW hT hbData hlb hMemAll hbq hlq
  have hS : (100 : ℝ) ≤ S := hreg.1
  have hS1 : (1 : ℝ) ≤ S := by linarith
  have hLBound : (1 : ℝ) ≤ L := by linarith
  have hCPLeC : cP ≤ c := by omega
  have hCardExponentLeC : cQ ≤ c := by omega
  have hOffsetLeC : cA ≤ c := by omega
  have hSixtyLeC : 60 ≤ c := by omega
  have hq4 : S ^ (1 / 4 : ℝ) ≤ S := by
    calc S ^ (1 / 4 : ℝ) ≤ S ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hS1 (by norm_num)
      _ = S := Real.rpow_one S
  have hL2 : L ^ 2 ≤ S ^ (1 / 4 : ℝ) := (pow_le_pow_right₀ hLBound (by omega : 2 ≤ c)).trans hLc
  have hLFourLeSqrt : L ^ 4 ≤ √S := by
    have h0 : 0 ≤ S ^ (1 / 4 : ℝ) := Real.rpow_nonneg (by linarith) _
    have h1 : (S ^ (1 / 4 : ℝ)) ^ 2 = √S := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
      norm_num
    calc L ^ 4 = (L ^ 2) ^ 2 := by ring
      _ ≤ (S ^ (1 / 4 : ℝ)) ^ 2 := pow_le_pow_left₀ (by positivity) hL2 2
      _ = √S := h1
  have hLSqLarge : (10000 : ℝ) ≤ L ^ 2 := by
    calc (10000 : ℝ) = 100 * 100 := by norm_num
      _ ≤ L * L := mul_le_mul hL hL (by norm_num) (by linarith)
      _ = L ^ 2 := by ring
  have hLCubeLarge : 10000 * L ≤ L ^ 3 := by
    have : L ^ 3 = L ^ 2 * L := by ring
    rw [this]
    exact mul_le_mul_of_nonneg_right hLSqLarge (by linarith)
  have hLFourLarge : 1000000 * L ≤ L ^ 4 := by
    calc 1000000 * L = (10000 * L) * 100 := by ring
      _ ≤ L ^ 3 * L := mul_le_mul hLCubeLarge hL (by norm_num) (by positivity)
      _ = L ^ 4 := by ring
  have hSqrtLarge : 100 * (250 * L) ≤ √S := by linarith
  have hLFourLeS : L ^ 4 ≤ S := by
    have h2 : √S ≤ S := by
      refine Real.sqrt_le_iff.mpr ⟨by linarith, ?_⟩
      have := mul_le_mul_of_nonneg_left hS1 (by linarith : (0 : ℝ) ≤ S)
      linarith
    exact hLFourLeSqrt.trans h2
  have hLinLeS : 250 * L ≤ S := by linarith
  have hLPowLeS : L ^ cQ ≤ S := (pow_le_pow_right₀ hLBound hCardExponentLeC).trans (hLc.trans hq4)
  have hLPowLeRoot : L ^ cA ≤ S ^ (1 / 4 : ℝ) := (pow_le_pow_right₀ hLBound hOffsetLeC).trans hLc
  have hSc : S ≤ S ^ c := le_self_pow₀ hS1 (by omega)
  have hHundredLeEll : (100 : ℝ) ≤ l := by linarith
  have hOneLeEll : (1 : ℝ) ≤ l := by linarith
  have hScaleAux24 : (2 : ℝ) ≤ l := by linarith
  have hSPowSixtyLeEll : S ^ 60 ≤ l := (pow_le_pow_right₀ hS1 hSixtyLeC).trans hSl
  have hSPowCPLeEll : S ^ cP ≤ l := (pow_le_pow_right₀ hS1 hCPLeC).trans hSl
  have hLPowLeG : ∀ k, k ≤ 4 → l ^ k ≤ G := fun k hk => (pow_le_pow_of_le7 hOneLeEll hla hk).trans haG
  have hEllPowCPLeY : l ^ cP ≤ (Y : ℝ) := (pow_le_pow_of_le7 hOneLeEll hla hCPLeC).trans hPowerUpper
  have hPrimeProps : ∀ P ∈ ω.S, l ^ 2 ≤ (P : ℝ) ∧ 2 * l ≤ (P : ℝ) ∧ l ^ cP ≤ (P : ℝ) ∧ Real.log P ≤ L ∧
      (P : ℝ) ≤ Real.exp L := by
    intro P hP
    obtain ⟨h1, h2⟩ := hW P hP
    have hEllSqLeP : l ^ 2 ≤ (P : ℝ) := (pow_le_pow_of_le7 hOneLeEll hla (by omega : 2 ≤ c)).trans h1
    have hPPos2 : (0 : ℝ) < (P : ℝ) := by exact_mod_cast P.prop.pos
    have hTwiceEllLeMulSelf : 2 * l ≤ l * l := mul_le_mul_of_nonneg_right hScaleAux24 (by linarith)
    refine ⟨hEllSqLeP, by linarith [hTwiceEllLeMulSelf, show l ^ 2 = l * l by ring], (pow_le_pow_of_le7 hOneLeEll hla hCPLeC).trans h1, ?_, h2⟩
    calc Real.log P ≤ Real.log (Real.exp L) := Real.log_le_log hPPos2 h2
      _ = L := Real.log_exp L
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
  have hLogLe : Real.log ((b ^ 6 * ⌈S ^ 20⌉₊ : ℕ) : ℝ) ≤ 250 * L := log_pow_mul_ceil_le (NeZero.ne b) hS1 hLBound hlb hLogSLe7
  have hBoxBound : SizeParams ω S 1 (fun _ : Unit => b ^ 6 * ⌈S ^ 20⌉₊) := by
    intro _
    refine ⟨hLogLe.trans hLinLeS, fun P hP => ?_⟩
    push_cast
    have := hFourMulPSPowLeB P hP
    have hBSixLeScaled : (b : ℝ) ^ 6 ≤ (b : ℝ) ^ 6 * (⌈S ^ 20⌉₊ : ℝ) := le_mul_of_one_le_right (by positivity) hceil
    rw [pow_one]
    linarith
  have hBoxBSix : SizeParams ω S 1 (fun _ : Unit => b ^ 6) := by
    intro _
    refine ⟨?_, fun P hP => ?_⟩
    · push_cast
      rw [Real.log_pow]
      push_cast
      linarith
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
  have hW' : ω.SupportedIn (l ^ cP) (Real.exp (250 * L)) := fun P hP =>
    ⟨(hPrimeProps P hP).2.2.1, (hPrimeProps P hP).2.2.2.2.trans (Real.exp_le_exp.mpr (by linarith))⟩
  have hT' : ω.InDyadicRange Y (S ^ cP)⁻¹ := by
    intro P hP
    obtain ⟨h1, h2⟩ := hT P hP
    refine ⟨h1, h2.trans ?_⟩
    have hinv : (S ^ c)⁻¹ ≤ (S ^ cP)⁻¹ :=
      inv_anti₀ (by positivity) (pow_le_pow_right₀ hS1 hCPLeC)
    have hY : (0 : ℝ) ≤ Y := by positivity
    exact mul_le_mul_of_nonneg_left (by linarith) hY
  obtain ⟨U, hU1, hU2, hUI, hU3⟩ := hConstSpec w ω S G (250 * L) l Y (b ^ 6 * ⌈S ^ 20⌉₊) hreg (by linarith)
    (by linarith) (by linarith) hW' hT' hSqrtLarge hSPowCPLeEll
    (hLPowLeG 2 (by norm_num)) (hLPowLeG 3 (by norm_num)) (hLPowLeG 4 le_rfl) hEllPowCPLeY hBoxBound hLogLe
  have hLogPLe : ∀ P ∈ ω.S, Real.log P ≤ L := fun P hP => (hPrimeProps P hP).2.2.2.1
  have hLinLeLCube : 250 * L ≤ L ^ 3 := by linarith
  have hHas : w.Has2 ω S 1 (fun (_ : Nat.Primes) (_ : Unit) => singleLayerProfile U) (fun _ => b ^ 6 * ⌈S ^ 20⌉₊)
      (l * L ^ (3 * cP)) (200 / S) := by
    refine satisfiesStageHypotheses_mono hU3 ?_ le_rfl
    refine mul_le_mul_of_nonneg_left ?_ (by linarith)
    rw [pow_mul]
    exact pow_le_pow_left₀ (by linarith) hLinLeLCube cP
  have hPrimeLowerBounds : ∀ P ∈ ω.S, 7 ≤ (P : ℕ) ∧ 2 * l ≤ (P : ℝ) := fun P hP => ⟨ω.primeGe P hP, (hPrimeProps P hP).2.1⟩
  have ht := hcQSpec w ω S G L l η (b ^ 6) (b ^ 6 * ⌈S ^ 20⌉₊) U hreg (by linarith) hLogSLe7 hLogPLe hLPowLeS
    (by linarith) hSPowSixtyLeEll (hLPowLeG 2 (by norm_num)) (hLPowLeG 4 le_rfl) (hLogLe.trans hLinLeS) hη hHalf hEtaL hScaleAux24 hPrimeLowerBounds hBoxBSix hScaledPSPowLeBSix rfl
    hU1 hU2 hUI hHas
  rw [toNNReal_eq_profile] at ht
  have hEtaPos : 0 < η := hη
  have ht' : w.Has2 ω S 1 (fun (_ : Nat.Primes) (_ : Unit) => singleLayerProfile fun μ => tentBumpNN η (μ / l))
      (fun _ => b ^ 6) (l * L ^ (cQ + 3)) (L ^ (cQ + 3) / S) := by
    refine satisfiesStageHypotheses_mono ht ?_ ?_
    · have hProdNonneg : 0 ≤ l * L ^ cQ := by positivity
      calc l * L ^ cQ / η = (l * L ^ cQ) * (1 / η) := by ring
        _ ≤ (l * L ^ cQ) * L := mul_le_mul_of_nonneg_left      hEtaL hProdNonneg
        _ ≤ (l * L ^ cQ) * L ^ 3 := mul_le_mul_of_nonneg_left  (le_self_pow₀ hLBound (by norm_num)) hProdNonneg
        _ = l * L ^ (cQ + 3) := by ring
    · have hS0 : 0 < S := by linarith
      have h1 : 900 * (1 / η) ≤ L ^ (cQ + 3) := by
        have h2 : L ^ 3 ≤ L ^ (cQ + 3) := pow_le_pow_right₀ hLBound (by omega)
        have h3 : 900 * (1 / η) ≤ 900 * L := by linarith
        linarith
      calc 900 / (η * S) = 900 * (1 / η) / S := by field_simp
        _ ≤ L ^ (cQ + 3) / S := div_le_div_of_nonneg_right h1 hS0.le
  have hc := hchain w ω S G L l b (tentBumpNN η) hreg hL hLogSLe7 hLogPLe hLPowLeRoot hSPowSixtyLeEll (hLPowLeG 2 (by norm_num))
    (fun P hP => (hPrimeProps P hP).1) (measurable_tentBumpNN η) (tentBumpNN_le_one hη)
    (fun x hx => tentBumpNN_le_self hη hHalf x hx) (fun x hx => tentBumpNN_support_subset hη hHalf hScaleAux24 x hx) hbData hlb ht' q hMemAll
    hbq hlq
  refine satisfiesStageHypotheses_mono hc ?_ ?_
  · have : l * L ^ cA ≤ l * L ^ (cP + cQ + cA + 60) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hLBound (by omega)) (by linarith)
    linarith
  · exact div_le_div_of_nonneg_right (pow_le_pow_right₀ hLBound (by omega)) (by linarith)
