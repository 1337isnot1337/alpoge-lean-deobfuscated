import RationalAbc.Auxiliary.Divisibility
import RationalAbc.Membership.Weights
import RationalAbc.UniformTransfer.Descent

/-!
# Parameter bounds for the stage lift

Under the hypotheses of `parameters_of_certificate` (0 < J, 0 < n ≤ k,
|φ| ≤ k and the selection input), each τ_l lies in [0, 1/4]. Its rounded
weight is at most D τ_l + 1 and at most (n + 1) k², where
D = 4 (n + 1) k². For i < s, γ_i lies in [0, k²/4] and the stage degree
bound E_i satisfies

  D γ_i + n k ≤ E_i,  n k + E_i ≤ 3 D k³,

and E_i times the unit weight is at most the extended threshold. Finally
4 · 3 D k³ + 2k ≤ 1000 k⁸.
-/

open MvPolynomial
open RationalAbcReading.Auxiliary RationalAbcReading.Certificates
open RationalAbcReading.WeightedCount RationalAbcReading.WeightedCount.Support RationalAbcReading.WeightedPoint
open RationalAbcReading.Membership

noncomputable section

namespace RationalAbcReading.UniformTransfer

variable {ι κ φ : Type} [Fintype φ] {n s k : ℕ}

-- Project 11 · P.M35618 · lines 10–15
private theorem ceil_scaled_le {x : ℝ} (hx : x ≤ (k : ℝ) ^ 2 / 4) :
    ⌈(weightDenominator n k : ℝ) * x⌉₊ ≤ (n + 1) * k ^ 4 := by
  refine Nat.ceil_le.2 ?_
  calc (weightDenominator n k : ℝ) * x ≤ 4 * ((n : ℝ) + 1) * k ^ 2 * ((k : ℝ) ^ 2 / 4) := by
        unfold weightDenominator; push_cast; gcongr
    _ = ((n + 1) * k ^ 4 : ℕ) := by push_cast; ring

-- Project 11 · P.M35618 · lines 17–34
private theorem stageDegree_bounds (hk : 1 ≤ k) (hnk : n ≤ k) {γ : ℕ → ℝ} {i : ℕ} (hGammaNonneg : 0 ≤ γ i)
    (hγ : γ i ≤ (k : ℝ) ^ 2 / 4) :
    (stageDegreeBound n k γ i : ℝ) ≤ weightDenominator n k * γ i + (n + 1) * k ∧
      stageDegreeBound n k γ i ≤ 3 * k ^ 5 := by
  have hc := ceil_scaled_le (n := n) hγ
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  constructor
  · unfold stageDegreeBound
    push_cast
    linarith [Nat.ceil_lt_add_one (by positivity : 0 ≤ (weightDenominator n k : ℝ) * γ i)]
  · have h1 : (n + 1) * k ^ 4 ≤ 2 * k ^ 5 := by
      calc (n + 1) * k ^ 4 ≤ 2 * k * k ^ 4 := by gcongr; omega
        _ = 2 * k ^ 5 := by ring
    have h2 : n * k ≤ k ^ 5 := by
      calc n * k ≤ k ^ 2 := by rw [sq]; gcongr
        _ ≤ k ^ 5 := Nat.pow_le_pow_right hk (by norm_num)
    unfold stageDegreeBound
    omega

-- Project 11 · P.M35618 · lines 36–112
theorem parameters_of_certificate (hφ : Fintype.card φ ≤ k) (hn : 0 < n) (hnk : n ≤ k) {Q₀ : ℕ} {J : ℝ}
    {z : ι → ℤ} {ρ : κ → MvPolynomial ι ℤ}
    {u : ℕ → φ → MvPolynomial ι ℤ} {g : ℕ → φ → ℕ} {τ : ι → ℝ} {γ : ℕ → ℝ}
    (hIndexJ : 0 < J) (hC : SelectionInput s k Q₀ J z ρ u g τ γ) :
    (∀ l, 0 ≤ τ l ∧ (roundedWeight n k τ l : ℝ) ≤ weightDenominator n k * τ l + 1 ∧
      roundedWeight n k τ l ≤ (n + 1) * k ^ 2) ∧
    (∀ i < s, 0 ≤ γ i ∧ γ i ≤ (k : ℝ) ^ 2 / 4 ∧ (weightDenominator n k : ℝ) * γ i + n
      * k ≤ stageDegreeBound n k γ i ∧
      n * k + stageDegreeBound n k γ i ≤ extendedDegreeBound n k ∧
      unitWeight n k * stageDegreeBound n k γ i ≤ extendedThreshold k γ i) ∧
    4 * extendedDegreeBound n k + 2 * k ≤ extendedSize k := by
  have hk : 1 ≤ k := hn.trans_le hnk
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hr : (weightDenominator n k : ℝ) = 4 * ((n : ℝ) + 1) * k ^ 2 := by
    unfold weightDenominator; push_cast; ring
  have hE : extendedDegreeBound n k = 12 * ((n + 1) * k ^ 5) := by unfold extendedDegreeBound weightDenominator; ring
  have hKLePow : k ≤ k ^ 5 := by simpa using Nat.pow_le_pow_right hk (by norm_num : 1 ≤ 5)
  refine ⟨fun l => ?_, fun i hi => ?_, ?_⟩
  · obtain ⟨hInput, hτ⟩ := hC.1 l
    have hLogHeightNonneg : 0 ≤ integerLogHeight (z l) := Real.log_nonneg (le_max_left _ _)
    have hTauNonneg : 0 ≤ τ l := by nlinarith
    refine ⟨hTauNonneg, (Nat.ceil_lt_add_one (by positivity)).le, Nat.ceil_le.2 ?_⟩
    calc (weightDenominator n k : ℝ) * τ l ≤ 4 * ((n : ℝ) + 1) * k ^ 2 * (1 / 4) := by
          rw [hr]; gcongr
      _ = ((n + 1) * k ^ 2 : ℕ) := by push_cast; ring
  · obtain ⟨hf, -, hGammaNonneg, hγ⟩ := hC.2.2 i hi
    have hsum : ∑ f, (g i f : ℝ) * (integerLogHeight (eval z (u i f)) / J) ≤ ∑ _f : φ, (k : ℝ) * (1 / 4) :=
        by
      refine Finset.sum_le_sum fun f _ => ?_
      obtain ⟨-, hg, -, hl⟩ := hf f
      have hLogHeightNonneg : 0 ≤ integerLogHeight (eval z (u i f)) := Real.log_nonneg (le_max_left _ _)
      refine mul_le_mul (by exact_mod_cast hg) ?_ (by positivity) (by positivity)
      rw [div_le_iff₀ hIndexJ]
      linarith
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
    have hGammaLe : γ i ≤ (k : ℝ) ^ 2 / 4 := by
      have := mul_le_mul_of_nonneg_right (show (Fintype.card φ : ℝ) ≤ k by exact_mod_cast hφ)
        (by positivity : (0 : ℝ) ≤ k * (1 / 4))
      have : 0 ≤ 1 / (k : ℝ) := by positivity
      nlinarith
    obtain ⟨hDegree, hDTwo⟩ := stageDegree_bounds hk hnk hGammaNonneg hGammaLe
    refine ⟨hGammaNonneg, hGammaLe, ?_, ?_, ?_⟩
    · unfold stageDegreeBound
      push_cast
      linarith [Nat.le_ceil ((weightDenominator n k : ℝ) * γ i)]
    · have hc := ceil_scaled_le (n := n) hGammaLe
      have h4 : k ^ 4 ≤ k ^ 5 := Nat.pow_le_pow_right hk (by norm_num)
      have h1 : (n + 1) * k ^ 4 ≤ (n + 1) * k ^ 5 := by gcongr
      have h2 : n * k ≤ (n + 1) * k ^ 5 := by gcongr; omega
      rw [hE]
      unfold stageDegreeBound
      omega
    · have hCountLe : (stageDegreeBound n k γ i : ℝ) ≤ 3 * (k : ℝ) ^ 5 := by exact_mod_cast hDTwo
      have hA : 1 / (weightDenominator n k : ℝ) * stageDegreeBound n k γ i ≤ γ         i + 1 / (4 * k) := by
        rw [one_div_mul_eq_div, div_le_iff₀ (by rw [hr]; positivity)]
        calc (stageDegreeBound n k γ i : ℝ) ≤ weightDenominator n k * γ i + (n         + 1) * k := hDegree
          _ = (γ i + 1 / (4 * k)) * weightDenominator n k := by rw [hr]; field_simp
      have hB : weightSlack k * stageDegreeBound n k γ i ≤ 1 / (4 * k) :=        by
        calc weightSlack k * stageDegreeBound n k γ i ≤ 1 / (40 * (k : ℝ)        ^ 6) * (3 * k ^ 5) := by
              unfold weightSlack; gcongr
          _ = 3 / 40 * (1 / k) := by field_simp
          _ ≤ 1 / (4 * k) := by
            rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
            nlinarith
      unfold unitWeight extendedThreshold
      rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right (by unfold heightScale; positivity),
        add_mul]
      have : 1 / (2 * (k : ℝ)) = 1 / (4 * k) + 1 / (4 * k) := by ring
      linarith
  · rw [hE]
    unfold extendedSize
    have h1 : (n + 1) * k ^ 5 ≤ 2 * k ^ 6 := by
      calc (n + 1) * k ^ 5 ≤ 2 * k * k ^ 5 := by gcongr; omega
        _ = 2 * k ^ 6 := by ring
    have h2 : k ^ 6 ≤ k ^ 8 := Nat.pow_le_pow_right hk (by norm_num)
    have h3 : k ≤ k ^ 8 := by simpa using Nat.pow_le_pow_right hk (by norm_num : 1 ≤ 8)
    omega

end RationalAbcReading.UniformTransfer
