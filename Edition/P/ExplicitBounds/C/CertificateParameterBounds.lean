/- Reading edition
Derives explicit bounds on scaled weights, stage degrees and the overall degree budget
from a certificate hypothesis, comparing each against the size bound polynomial in k.
-/

import P.ExplicitBounds.W.WeightedWittHomogenizationData

open scoped NNReal BigOperators
noncomputable section
namespace ArithBounds.WeightedHomogenization
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial

variable {ι κ φ : Type} [Fintype φ] {n s k : ℕ}

private theorem ceil_scaled_le {x : ℝ} (hx : x ≤ (k : ℝ) ^ 2 / 4) :
    ⌈(scaleFactor2 n k : ℝ) * x⌉₊ ≤ (n + 1) * k ^ 4 := by
  refine Nat.ceil_le.2 ?_
  calc (scaleFactor2 n k : ℝ) * x ≤ 4 * ((n : ℝ) + 1) * k ^ 2 * ((k : ℝ) ^ 2 / 4) := by
        unfold scaleFactor2; push_cast; gcongr
    _ = ((n + 1) * k ^ 4 : ℕ) := by push_cast; ring

private theorem stageDegree_bounds (hk : 1 ≤ k) (hnk : n ≤ k) {γ : ℕ → ℝ} {i : ℕ} (hGammaNonneg4 : 0 ≤ γ i)
    (hγ : γ i ≤ (k : ℝ) ^ 2 / 4) :
    (roundedStageDegree n k γ i : ℝ) ≤ scaleFactor2 n k * γ i + (n + 1) * k ∧
      roundedStageDegree n k γ i ≤ 3 * k ^ 5 := by
  have hc := ceil_scaled_le (n := n) hγ
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  constructor
  · unfold roundedStageDegree
    push_cast
    linarith [Nat.ceil_lt_add_one (by positivity : 0 ≤ (scaleFactor2 n k : ℝ) * γ i)]
  · have h1 : (n + 1) * k ^ 4 ≤ 2 * k ^ 5 := by
      calc (n + 1) * k ^ 4 ≤ 2 * k * k ^ 4 := by gcongr; omega
        _ = 2 * k ^ 5 := by ring
    have h2 : n * k ≤ k ^ 5 := by
      calc n * k ≤ k ^ 2 := by rw [sq]; gcongr
        _ ≤ k ^ 5 := Nat.pow_le_pow_right hk (by norm_num)
    unfold roundedStageDegree
    omega

theorem parameters_of_certificate (hφ : Fintype.card φ ≤ k) (hn : 0 < n) (hnk : n ≤ k) {degreeBound7 : ℕ} {J : ℝ}
    {z : ι → ℤ} {ρ : κ → MvPolynomial ι ℤ}
    {u : ℕ → φ → MvPolynomial ι ℤ} {g : ℕ → φ → ℕ} {τ : ι → ℝ} {γ : ℕ → ℝ}
    (hIndexJ : 0 < J) (hC : ArithmeticCore.ConstantTuple2.arithmeticHypotheses s k degreeBound7 J z ρ u g τ γ) :
    (∀ l, 0 ≤ τ l ∧ (scaledWeight n k τ l : ℝ) ≤ scaleFactor2 n k * τ l + 1 ∧
      scaledWeight n k τ l ≤ (n + 1) * k ^ 2) ∧
    (∀ i < s, 0 ≤ γ i ∧ γ i ≤ (k : ℝ) ^ 2 / 4 ∧ (scaleFactor2 n k : ℝ) * γ i + n
      * k ≤ roundedStageDegree n k γ i ∧
      n * k + roundedStageDegree n k γ i ≤ extendedDegreeBound n k ∧
      baseExponent n k * roundedStageDegree n k γ i ≤ shiftedGamma k γ i) ∧
    4 * extendedDegreeBound n k + 2 * k ≤ sizeBound k := by
  have hk : 1 ≤ k := hn.trans_le hnk
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hr : (scaleFactor2 n k : ℝ) = 4 * ((n : ℝ) + 1) * k ^ 2 := by
    unfold scaleFactor2; push_cast; ring
  have hE : extendedDegreeBound n k = 12 * ((n + 1) * k ^ 5) := by unfold extendedDegreeBound scaleFactor2; ring
  have hKLePow : k ≤ k ^ 5 := by simpa using Nat.pow_le_pow_right hk (by norm_num : 1 ≤ 5)
  refine ⟨fun l => ?_, fun i hi => ?_, ?_⟩
  · obtain ⟨hC2, hτ⟩ := hC.1 l
    have hLogHeightNonneg3 : 0 ≤ ArithmeticCore.integerLogHeight (z l) := Real.log_nonneg (le_max_left _ _)
    have hTauNonneg : 0 ≤ τ l := by nlinarith
    refine ⟨hTauNonneg, (Nat.ceil_lt_add_one (by positivity)).le, Nat.ceil_le.2 ?_⟩
    calc (scaleFactor2 n k : ℝ) * τ l ≤ 4 * ((n : ℝ) + 1) * k ^ 2 * (1 / 4) := by
          rw [hr]; gcongr
      _ = ((n + 1) * k ^ 2 : ℕ) := by push_cast; ring
  · obtain ⟨hf, -, hGammaNonneg4, hγ⟩ := hC.2.2 i hi
    have hsum : ∑ f, (g i f : ℝ) * (ArithmeticCore.integerLogHeight (eval z (u i f)) / J) ≤ ∑ _f : φ, (k : ℝ) * (1 / 4) :=
        by
      refine Finset.sum_le_sum fun f _ => ?_
      obtain ⟨-, hg, -, hl⟩ := hf f
      have hLogHeightNonneg3 : 0 ≤ ArithmeticCore.integerLogHeight (eval z (u i f)) := Real.log_nonneg (le_max_left _ _)
      refine mul_le_mul (by exact_mod_cast hg) ?_ (by positivity) (by positivity)
      rw [div_le_iff₀ hIndexJ]
      linarith
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
    have hGammaLe : γ i ≤ (k : ℝ) ^ 2 / 4 := by
      have := mul_le_mul_of_nonneg_right (show (Fintype.card φ : ℝ) ≤ k by exact_mod_cast hφ)
        (by positivity : (0 : ℝ) ≤ k * (1 / 4))
      have : 0 ≤ 1 / (k : ℝ) := by positivity
      nlinarith
    obtain ⟨hD1, hDTwo⟩ := stageDegree_bounds hk hnk hGammaNonneg4 hGammaLe
    refine ⟨hGammaNonneg4, hGammaLe, ?_, ?_, ?_⟩
    · unfold roundedStageDegree
      push_cast
      linarith [Nat.le_ceil ((scaleFactor2 n k : ℝ) * γ i)]
    · have hc := ceil_scaled_le (n := n) hGammaLe
      have h4 : k ^ 4 ≤ k ^ 5 := Nat.pow_le_pow_right hk (by norm_num)
      have h1 : (n + 1) * k ^ 4 ≤ (n + 1) * k ^ 5 := by gcongr
      have h2 : n * k ≤ (n + 1) * k ^ 5 := by gcongr; omega
      rw [hE]
      unfold roundedStageDegree
      omega
    · have hCountLe : (roundedStageDegree n k γ i : ℝ) ≤ 3 * (k : ℝ) ^ 5 := by exact_mod_cast hDTwo
      have hA : 1 / (scaleFactor2 n k : ℝ) * roundedStageDegree n k γ i ≤ γ         i + 1 / (4 * k) := by
        rw [one_div_mul_eq_div, div_le_iff₀ (by rw [hr]; positivity)]
        calc (roundedStageDegree n k γ i : ℝ) ≤ scaleFactor2 n k * γ i + (n         + 1) * k := hD1
          _ = (γ i + 1 / (4 * k)) * scaleFactor2 n k := by rw [hr]; field_simp
      have hB : slackEpsilon k * roundedStageDegree n k γ i ≤ 1 / (4 * k) :=        by
        calc slackEpsilon k * roundedStageDegree n k γ i ≤ 1 / (40 * (k : ℝ)        ^ 6) * (3 * k ^ 5) := by
              unfold slackEpsilon; gcongr
          _ = 3 / 40 * (1 / k) := by field_simp
          _ ≤ 1 / (4 * k) := by
            rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
            nlinarith
      unfold baseExponent shiftedGamma
      rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right (by unfold fourK; positivity),
        add_mul]
      have : 1 / (2 * (k : ℝ)) = 1 / (4 * k) + 1 / (4 * k) := by ring
      linarith
  · rw [hE]
    unfold sizeBound
    have h1 : (n + 1) * k ^ 5 ≤ 2 * k ^ 6 := by
      calc (n + 1) * k ^ 5 ≤ 2 * k * k ^ 5 := by gcongr; omega
        _ = 2 * k ^ 6 := by ring
    have h2 : k ^ 6 ≤ k ^ 8 := Nat.pow_le_pow_right hk (by norm_num)
    have h3 : k ≤ k ^ 8 := by simpa using Nat.pow_le_pow_right hk (by norm_num : 1 ≤ 8)
    omega

end ArithBounds.WeightedHomogenization
