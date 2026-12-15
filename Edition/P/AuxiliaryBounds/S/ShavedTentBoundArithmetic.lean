/- Reading edition
Supplies elementary power, logarithm, and division inequalities used to derive a uniform
shaved tent bound from an assumed approximation hypothesis over rational data.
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
namespace ZeroEstimates
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone

theorem Setup2.Has2.mono48 {w : Setup2} {ω : PrimeWeights2} {S : ℝ} {n : ℕ} {σ : Type} [Fintype σ] [DecidableEq σ]
    {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0} {q : σ → ℕ} [∀ α, NeZero (q α)] {B B' e e' : ℝ}
    (h : w.Has2 ω S n a q B e) (hB : B ≤ B') (he : e ≤ e') : w.Has2 ω S n a q B' e' := by
  intro X hX
  obtain ⟨y, f, hy, hMapProperty, hfe, hf⟩ := h X hX
  exact ⟨y, f, ⟨hy.fin, hy.mean, hy.range, hy.ht.trans hB⟩, hMapProperty, hfe.trans he, hf⟩

theorem pow_le_pow_of_base_and_exponent_le {x y : ℝ} {m n : ℕ} (hx : 1 ≤ x) (hxy : x ≤ y) (hmn : m ≤ n) : x ^ m ≤ y ^ n :=
  (pow_le_pow_left₀ (by linarith) hxy m).trans (pow_le_pow_right₀ (hx.trans hxy) hmn)

theorem rpow_quarter_pow_four {S : ℝ} (hS : 0 ≤ S) : (S ^ (1 / 4 : ℝ)) ^ 4 = S := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hS]
  norm_num

theorem pow_four_le_of_pow_le_rpow_quarter {L S : ℝ} {c : ℕ} (hc : 1 ≤ c) (hL : 100 ≤ L) (hS : 0 ≤ S)
    (h : L ^ c ≤ S ^ (1 / 4 : ℝ)) : L ^ 4 ≤ S := by
  have h1 : L ≤ L ^ c := le_self_pow₀ (by linarith) (by omega)
  have h2 : L ≤ S ^ (1 / 4 : ℝ) := h1.trans h
  have h3 := pow_le_pow_left₀ (by linarith) h2 4
  rwa [rpow_quarter_pow_four hS] at h3

theorem log_pow_mul_ceil_pow_le {b : ℕ} {S L : ℝ} (hb : b ≠ 0) (hS : 1 ≤ S) (hL : 1 ≤ L) (hlb : Real.log b ≤ 30 * L)
    (hLogSLe6 : Real.log S ≤ L) : Real.log ((b ^ 6 * ⌈S ^ 20⌉₊ : ℕ) : ℝ) ≤ 250 * L := by
  have hOneLeSPow : 1 ≤ S ^ 20 := one_le_pow₀ hS
  have hc0 : (⌈S ^ 20⌉₊ : ℝ) ≠ 0 := by
    have : (1 : ℝ) ≤ ⌈S ^ 20⌉₊ := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (by
      intro h0; rw [Nat.ceil_eq_zero] at h0; linarith)
    linarith
  have hNonneg6 : ((b : ℝ)) ≠ 0 := by exact_mod_cast hb
  have hceil : (⌈S ^ 20⌉₊ : ℝ) ≤ 2 * S ^ 20 := by
    have := Nat.ceil_lt_add_one (by linarith : (0 : ℝ) ≤ S ^ 20)
    linarith
  have hcpos : (0 : ℝ) < ⌈S ^ 20⌉₊ := lt_of_le_of_ne (Nat.cast_nonneg _) (Ne.symm hc0)
  push_cast
  rw [Real.log_mul (pow_ne_zero 6 hNonneg6) hc0, Real.log_pow]
  have h2 : Real.log (⌈S ^ 20⌉₊ : ℝ) ≤ Real.log 2 + 20 * Real.log S := by
    calc Real.log (⌈S ^ 20⌉₊ : ℝ) ≤ Real.log (2 * S ^ 20) := Real.log_le_log hcpos hceil
      _ = Real.log 2 + 20 * Real.log S := by
        rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]; push_cast; ring
  have hLogTwoLtOne : Real.log 2 < 1 := by
    have := Real.log_two_lt_d9; linarith
  have hCastSix : ((6 : ℕ) : ℝ) = 6 := by norm_num
  rw [hCastSix]
  linarith

theorem div_eta_le_pow_add_three {l L η : ℝ} (hl : 0 ≤ l) (hL : 1 ≤ L) (hη : 0 < η) (hInvEtaLe6 : 1 / η ≤ L) (c : ℕ) :
    l * L ^ c / η ≤ l * L ^ (c + 3) := by
  have h3 : L ≤ L ^ 3 := le_self_pow₀ hL (by norm_num)
  have h2 : 1 / η ≤ L ^ 3 := hInvEtaLe6.trans h3
  have hA : 0 ≤ l * L ^ c := mul_nonneg hl (by positivity)
  calc l * L ^ c / η = l * L ^ c * (1 / η) := by ring
    _ ≤ l * L ^ c * L ^ 3 := mul_le_mul_of_nonneg_left h2 hA
    _ = l * L ^ (c + 3) := by ring

theorem const_div_le_pow_div {S L η : ℝ} (hS : 0 < S) (hL : 100 ≤ L) (hη : 0 < η) (hInvEtaLe6 : 1 / η ≤ L) (c : ℕ) :
    900 / (η * S) ≤ L ^ (c + 3) / S := by
  have hOneLeL4 : 1 ≤ L := by linarith
  have hOneLeLEta : 1 ≤ L * η := by
    have := (div_le_iff₀ hη).1 hInvEtaLe6
    linarith
  have hLSqLower : (100 : ℝ) * 100 ≤ L * L := mul_le_mul hL hL (by norm_num) (by linarith)
  have hNineHundredLe : 900 ≤ L * L * (L * η) := by
    have : L * L * 1 ≤ L * L * (L * η) := mul_le_mul_of_nonneg_left hOneLeLEta (by positivity)
    linarith
  have hc : 1 ≤ L ^ c := one_le_pow₀ hOneLeL4
  have hNineHundredLePow : 900 ≤ L ^ (c + 3) * η := by
    have : L * L * (L * η) = L ^ 3 * η := by ring
    have h3 : L ^ 3 * η ≤ L ^ c * L ^ 3 * η := by
      have : 0 ≤ L ^ 3 * η := by positivity
      nlinarith
    rw [pow_add]
    linarith
  rw [div_le_div_iff₀ (by positivity) hS]
  have := mul_le_mul_of_nonneg_right hNineHundredLePow hS.le
  linarith

set_option maxHeartbeats 800000 in
theorem exists_shaved_tent_bound (hP : DepthOnePlateauApproximation) : ∃ c : ℕ, ∀ (w : Setup2) (ω : PrimeWeights2) (S G L η l a : ℝ) (Y b q : ℕ)
    [NeZero b] [NeZero q],
    GrowthScale ω S G → 100 ≤ L → Real.log S ≤ L → Real.log G ≤ L → L ^ c ≤ S ^ (1 / 4 : ℝ) →
    0 < η → η ≤ 1 / 5 → 1 / η ≤ L → S ^ c ≤ l → l ≤ a → a ^ c ≤ Y → a ^ 4 ≤ G →
    ω.SupportedIn (a ^ c) (Real.exp L) → ω.InDyadicRange Y (S ^ c)⁻¹ →
    (∀ P ∈ ω.S, 8 * (P : ℝ) * S ^ 21 ≤ b) → Real.log b ≤ 30 * L →
    SizeParams ω S 1 (fun _ : Unit => q) → b ≤ q → Real.log q ≤ S ^ (1 / 4 : ℝ) →
    w.Has2 ω S 1 (fun (_ : Nat.Primes) (_ : Unit) => singleLayerProfile fun μ => iteratedShave L (tentBumpNN η) (μ / l))
      (fun _ => q) (l * (∫ x, (iteratedShave L (tentBumpNN η) x : ℝ)) * Real.log q + l * L ^ c) (L ^ c / S) := by
  obtain ⟨c₁, hc₁⟩ := hP
  obtain ⟨c₂, hc₂⟩ := singleLayer_tent_transfer (3 * c₁)
  obtain ⟨c₃, hc₃⟩ := exists_smoothed_bump_exponent (c₂ + 3)
  refine ⟨c₁ + c₂ + c₃ + 60, ?_⟩
  intro w ω S G L η l a Y b q _ _ hreg hL hLogLeS hGProperty hLc hEta hη hInvEtaLe6 hSl hla hPowerUpper haG hW hT hb hlb hq hbq hlq
  set c := c₁ + c₂ + c₃ + 60 with hcEq
  have hHundredLeS : 100 ≤ S := hreg.1
  have hS1 : 1 ≤ S := by linarith
  have hS0 : 0 ≤ S := by linarith
  have hOneLeL4 : 1 ≤ L := by linarith
  have hSc : S ≤ S ^ c := le_self_pow₀ hS1 (by omega)
  have hHundredLeEll : 100 ≤ l := by linarith
  have hOneLeEll : 1 ≤ l := by linarith
  have hOneLeA : 1 ≤ a := hOneLeEll.trans hla
  have hLPowFourLeS : L ^ 4 ≤ S := pow_four_le_of_pow_le_rpow_quarter (by omega) hL hS0 hLc
  have hq4 : S ^ (1 / 4 : ℝ) ≤ S := by
    have := Real.rpow_le_rpow_of_exponent_le hS1 (show (1 / 4 : ℝ) ≤ 1 by norm_num)
    rwa [Real.rpow_one] at this
  have hQuarterPowLeSqrt : S ^ (1 / 4 : ℝ) ≤ √S := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le hS1 (by norm_num)
  have hPowMonoL : ∀ m : ℕ, m ≤ c → L ^ m ≤ L ^ c := fun m hm => pow_le_pow_right₀ hOneLeL4 hm
  have hLinLeS : 250 * L ≤ S := by nlinarith [pow_le_pow_left₀ (by linarith : (0:ℝ) ≤ 100) hL 3]
  have hPa : ∀ P ∈ ω.S, a ^ c ≤ (P : ℝ) := fun P hP => (hW P hP).1
  have hLogPrimeLe : ∀ P ∈ ω.S, Real.log P ≤ L := fun P hP => by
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
  have hSPowSixtyLeEll : S ^ 60 ≤ l := (pow_le_pow_right₀ hS1 (by omega)).trans hSl
  have hNonneg6 : b ≠ 0 := NeZero.ne b
  have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hNonneg6
  have hCeilSPowNeZero : ⌈S ^ 20⌉₊ ≠ 0 := by
    intro h0; rw [Nat.ceil_eq_zero] at h0; have : (0 : ℝ) < S ^ 20 := by positivity
    linarith
  haveI : NeZero (b ^ 6 * ⌈S ^ 20⌉₊) := ⟨Nat.mul_ne_zero (pow_ne_zero 6 hNonneg6) hCeilSPowNeZero⟩
  haveI : NeZero (b ^ 6) := ⟨pow_ne_zero 6 hNonneg6⟩
  have hLogProdLe : Real.log ((b ^ 6 * ⌈S ^ 20⌉₊ : ℕ) : ℝ) ≤ 250 * L := log_pow_mul_ceil_pow_le hNonneg6 hS1 hOneLeL4 hlb hLogLeS
  have hBLeSixthPow : (b : ℝ) ≤ (b : ℝ) ^ 6 := le_self_pow₀ hb1 (by norm_num)
  have hb2 : (b : ℝ) ^ 2 ≤ (b : ℝ) ^ 6 := pow_le_pow_right₀ hb1 (by norm_num)
  have hPb : ∀ P ∈ ω.S, 4 * (P : ℝ) * S ^ 20 ≤ b := fun P hP => by
    have h := hb P hP
    have hP0 : (0 : ℝ) ≤ P := Nat.cast_nonneg _
    have : S ^ 20 ≤ S ^ 21 := pow_le_pow_right₀ hS1 (by norm_num)
    nlinarith
  have hSizeParams : SizeParams ω S 1 (fun _ : Unit => b ^ 6 * ⌈S ^ 20⌉₊) := fun _ => by
    refine ⟨hLogProdLe.trans hLinLeS, fun P hP => ?_⟩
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
  have hT₁ : ω.InDyadicRange Y (S ^ c₁)⁻¹ := fun P hP => by
    refine ⟨(hT P hP).1, (hT P hP).2.trans ?_⟩
    have hY : (0 : ℝ) ≤ Y := Nat.cast_nonneg _
    have : (S ^ c)⁻¹ ≤ (S ^ c₁)⁻¹ := inv_anti₀ (by positivity) (pow_le_pow_right₀ hS1 (by omega))
    nlinarith
  have hW₁ : ω.SupportedIn (l ^ c₁) (Real.exp (250 * L)) := fun P hP => by
    refine ⟨(pow_le_pow_of_base_and_exponent_le hOneLeEll hla (by omega)).trans (hW P hP).1, (hW P hP).2.trans ?_⟩
    exact Real.exp_le_exp.2 (by linarith)
  have hsq : 100 * (250 * L) ≤ √S := by
    have h4 : L ^ 4 ≤ L ^ c := hPowMonoL 4 (by omega)
    have h3 : 25000 * L ≤ L ^ 4 := by nlinarith [pow_le_pow_left₀ (by linarith : (0:ℝ) ≤ 100) hL 3]
    linarith [hLc.trans hQuarterPowLeSqrt]
  obtain ⟨U, hMeasSet, hStepLe, hUProp, hMuLeHi⟩ := hc₁ w ω S G (250 * L) l Y (b ^ 6 * ⌈S ^ 20⌉₊) hreg (by linarith)
    (by linarith) (by linarith) hW₁ hT₁ hsq ((pow_le_pow_right₀ hS1 (by omega)).trans hSl) hEllSqLeG hEllCubeLeG hEllFourthLeG
    ((pow_le_pow_of_base_and_exponent_le hOneLeEll hla (by omega)).trans hPowerUpper) hSizeParams hLogProdLe
  have hScaledPowLe : (250 * L) ^ c₁ ≤ L ^ (3 * c₁) := by
    rw [pow_mul]
    apply pow_le_pow_left₀ (by linarith)
    have hLSqLower : (100 : ℝ) * 100 ≤ L * L := mul_le_mul hL hL (by norm_num) (by linarith)
    calc 250 * L ≤ (L * L) * L := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
      _ = L ^ 3 := by ring
  have hMuBound := hMuLeHi.mono48 (mul_le_mul_of_nonneg_left hScaledPowLe (by linarith)) le_rfl
  have hSizeParamsSmall : SizeParams ω S 1 (fun _ : Unit => b ^ 6) := fun _ => by
    refine ⟨?_, fun P hP => ?_⟩
    · push_cast
      rw [Real.log_pow]
      push_cast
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
  have hLinLeSqrtS : 100 * L ≤ √S := by
    have h1 : 100 * L ≤ L ^ 2 := by rw [sq]; exact mul_le_mul_of_nonneg_right hL (by linarith)
    linarith [hPowMonoL 2 (by omega), hLc, hQuarterPowLeSqrt]
  have hStepTwo := hc₂ w ω S G L l η (b ^ 6) (b ^ 6 * ⌈S ^ 20⌉₊) U hreg (by linarith) hLogLeS hLogPrimeLe
    ((hPowMonoL c₂ (by omega)).trans (hLc.trans hq4)) hLinLeSqrtS
    hSPowSixtyLeEll hEllSqLeG hEllFourthLeG (hLogProdLe.trans hLinLeS) hEta hη hInvEtaLe6 (by linarith) hPrimeLowerBounds hSizeParamsSmall hPrimeProductLeBSixth (by push_cast; ring) hMeasSet hStepLe hUProp hMuBound
  have hScaledFamilyEq : (fun (_ : Nat.Primes) (_ : Unit) => singleLayerProfile fun μ => (asymmetricTent η (μ / l)).toNNReal) =
      (fun (_ : Nat.Primes) (_ : Unit) => singleLayerProfile fun μ => tentBumpNN η (μ / l)) := by
    funext P u
    congr 1
    funext μ
    simp only [tentBumpNN, tentBump, asymmetricTent]
    rw [max_comm]
  rw [hScaledFamilyEq] at hStepTwo
  have hEtaBound := hStepTwo.mono48 (div_eta_le_pow_add_three (le_trans zero_le_one hOneLeEll) hOneLeL4 hEta hInvEtaLe6 c₂)
    (const_div_le_pow_div (lt_of_lt_of_le one_pos hS1) hL hEta hInvEtaLe6 c₂)
  have hStepThree := hc₃ w ω S G L l b (tentBumpNN η) hreg hL hLogLeS hLogPrimeLe (hPowMonoL c₃ (by omega) |>.trans hLc) hSPowSixtyLeEll hEllSqLeG
    hEllSqLeP (measurable_tentBumpNN η) (tentBumpNN_le_one hEta) (fun x hx => tentBumpNN_le_self hEta hη x hx)
    (tentBumpNN_support_subset hEta hη (by linarith)) hb hlb hEtaBound q hq hbq hlq
  refine hStepThree.mono48 ?_ ?_
  · exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (hPowMonoL c₃ (by omega)) (le_trans zero_le_one hOneLeEll))
  · exact div_le_div_of_nonneg_right (hPowMonoL c₃ (by omega)) hS0
