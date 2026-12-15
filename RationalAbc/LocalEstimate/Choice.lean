import RationalAbc.LocalEstimate.Height
import RationalAbc.LocalEstimate.Scale

/-!
# One choice of local parameters for all later scales

Project 11, P.M77216. The height bound is used twice. First choose
A = n a and ε = 1 / (2 b E), with 1 / F ≤ ε / A ≤ 1. These parameters
depend on the slot depths, n, c and E alone. Only then introduce the
scale σ and the prime p. The lower bound on σ gives all the conditions
for the box estimates, and σ³ ≤ p keeps the truncated box within range.
-/

open RationalAbcReading.WeightedCount.Support

noncomputable section

namespace RationalAbcReading.LocalEstimate

-- Project 11 · P.M41727 · lines 147–151
structure LocalParameters where
  A : ℝ
  ε : ℝ
  A_pos : 0 < A
  ε_pos : 0 < ε

namespace LocalParameters

variable (s : LocalParameters)

-- Project 11 · P.M41727 · lines 155–156
def N : ℝ := s.ε / s.A
theorem N_pos : 0 < s.N := div_pos s.ε_pos s.A_pos

end LocalParameters

-- Project 11 · P.M77216 · lines 86–158, 170–173, 176–179 · adapted
-- Isolate the numerical part of the construction in P.M67108, lines 54–61.
-- Keep the choice of s outside the quantifiers for k, σ and p. No primality
-- assumption is needed until the later cell construction.
theorem choose_local_parameters {ι : Type} [Fintype ι] (dep : ι → ℕ) (n c E : ℕ)
    (hne : Nonempty ι) (hdep : ∀ l, 0 < dep l ∧ dep l ≤ n)
    (hc : Fintype.card ι ≤ c) (hE : 4 ≤ E) :
    let F : ℝ := auxiliaryHeight c n E
    let a : ℝ := logRadius (c * n)
    let b := Fintype.card (WittCoordIdx dep)
    ∃ s : LocalParameters, s.A ≤ F ∧ s.ε ≤ 1 ∧ s.N ≤ 1 ∧ 1 ≤ F * s.N ∧
      2 ≤ F * massLowerBound dep n a (1 / E) ∧
      ∀ (k : ℕ) (σ : ℝ), 0 < k → ((k + 1) * auxiliaryHeight c n E ^ 2 : ℕ) ≤ σ →
        ScaleConditions b n a (1 / E) σ ∧ 5 ≤ σ ∧
        let P := boxParameters b n a (1 / E) σ
        P.A = s.A * σ ∧ P.N = s.N * σ ∧ P.Δ = s.ε * P.N ∧
        0 ≤ P.R + P.Δ ∧ ∀ p : ℕ, σ ^ 3 ≤ p → p ≠ 2 ∧ b * (P.R + P.Δ + 2) < p := by
  dsimp only
  obtain ⟨haLower, hTail, hMass, hScale⟩ := explicit_height_bounds ι dep n c E (logRadius (c * n))
    (Fintype.card (WittCoordIdx dep)) (auxiliaryHeight c n E) hne hdep hc hE rfl rfl rfl
  set b : ℝ := (Fintype.card (WittCoordIdx dep) : ℝ) with hb
  set a : ℝ := (logRadius (c * n) : ℝ) with ha
  set F : ℝ := (auxiliaryHeight c n E : ℝ) with hF
  have hcoords : Nonempty (WittCoordIdx dep) := ⟨⟨(hne.some, 0), (hdep hne.some).1⟩⟩
  have hb1 : 1 ≤ Fintype.card (WittCoordIdx dep) := Fintype.card_pos_iff.2 hcoords
  have hbOne : (1 : ℝ) ≤ b := by rw [hb]; exact_mod_cast hb1
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (hdep hne.some).1.trans_le (hdep hne.some).2
  have hEreal : (4 : ℝ) ≤ E := by exact_mod_cast hE
  set e : ℝ := 1 / (E : ℝ) with he
  have he0 : 0 < e := by positivity
  have heUpper : e ≤ 1 / 4 := by rw [he]; exact one_div_le_one_div_of_le (by norm_num) hEreal
  have hna : 0 < (n : ℝ) * a := by positivity
  let s : LocalParameters := ⟨n * a, e / (2 * b), hna, by positivity⟩
  have hbCube : b ≤ b ^ 3 := le_self_pow₀ hbOne (by norm_num)
  have hnaLower : 3 ≤ (n : ℝ) * a := by nlinarith only [hn1, haLower]
  have hEsq : (E : ℝ) ≤ (E : ℝ) ^ 2 := le_self_pow₀ (by linarith) (by norm_num)
  -- First extract a bound linear in the number of coordinates.
  have hbF : 5 * b ≤ F := by
    have hE16 : (16 : ℝ) ≤ (E : ℝ) ^ 2 := by nlinarith only [hEreal]
    have h1 := mul_le_mul hnaLower hE16 (by norm_num) hna.le
    have hx := mul_le_mul hbCube h1 (by norm_num) (by positivity)
    linarith only [hx, hScale, hbOne]
  have hFone : 1 ≤ F := by linarith
  -- This is the denominator estimate needed for 1 ≤ F * s.N.
  have hFraction : 2 * b * (n * a) ≤ F * e := by
    rw [he, mul_one_div, le_div_iff₀ (by positivity)]
    have hDenom :=
      mul_le_mul_of_nonneg_left (mul_le_mul hbCube hEsq (by positivity) (by positivity)) hna.le
    have h0 : 0 ≤ (n : ℝ) * a * (b * E) := by positivity
    linarith only [hDenom, h0, hScale]
  refine ⟨s, ?_, ?_, ?_, ?_, hMass, ?_⟩
  · change (n : ℝ) * a ≤ F
    linarith only [hFraction, mul_nonneg hna.le (by linarith : 0 ≤ 2 * b - 1),
      mul_nonneg (by linarith : (0 : ℝ) ≤ F) (by linarith : 0 ≤ 1 - e)]
  · change e / (2 * b) ≤ 1
    rw [div_le_one (by positivity)]
    linarith
  · change e / (2 * b) / (n * a) ≤ 1
    rw [div_le_one hna, div_le_iff₀ (by positivity)]
    linarith only [mul_le_mul hnaLower hbOne zero_le_one hna.le, heUpper]
  · change 1 ≤ F * (e / (2 * b) / (n * a))
    rw [← mul_div_assoc, ← mul_div_assoc, div_div, le_div_iff₀ (by positivity)]
    linarith
  -- The same s works for every admissible k and σ.
  intro k σ hk hσ
  have hσ' : ((k : ℝ) + 1) * F ^ 2 ≤ σ := by rw [hF]; exact_mod_cast hσ
  have hkOne : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hkF : (k : ℝ) * F * F ≤ σ := by linarith only [hσ', sq_nonneg F]
  have hFle : F ≤ k * F * F := by
    have := mul_le_mul hkOne (le_mul_of_one_le_left (by linarith) hFone : F ≤ F * F) (by linarith)
      (by linarith)
    linarith only [this]
  have hσFive : 5 ≤ σ := by linarith only [hFle, hkF, hbF, hbOne]
  have hLarge : 320 * b ^ 3 * n * a / e ^ 2 ≤ σ := by
    have heSq : e ^ 2 = 1 / (E : ℝ) ^ 2 := by rw [he, div_pow, one_pow]
    rw [heSq, div_div_eq_mul_div, div_one]
    linarith only [hScale, hFle, hkF]
  have sizes : ScaleConditions (Fintype.card (WittCoordIdx dep)) n a e σ :=
    ⟨hb1, (hdep hne.some).1.trans_le (hdep hne.some).2, ⟨he0, heUpper⟩, ⟨haLower, hTail⟩, hLarge⟩
  set P := boxParameters (Fintype.card (WittCoordIdx dep)) n a e σ with hP
  obtain ⟨h80, -, -, -, -, -, -, hTrunc⟩ := scale_inequalities _ n a e σ P sizes rfl
  have hSum : 0 ≤ P.R + P.Δ := by
    have hR : P.R = σ ^ 2 := rfl
    rw [hR]
    linarith only [sq_nonneg σ, h80, hbOne]
  refine ⟨sizes, hσFive, rfl, rfl, rfl, hSum, ?_⟩
  intro p hp
  have hpLower : (125 : ℝ) ≤ p := by
    have h5 := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 5) hσFive 3
    norm_num at h5
    linarith only [h5, hp]
  have hp2 : p ≠ 2 := by
    rintro rfl
    norm_num at hpLower
  exact ⟨hp2, hTrunc.trans_le hp⟩

end RationalAbcReading.LocalEstimate
