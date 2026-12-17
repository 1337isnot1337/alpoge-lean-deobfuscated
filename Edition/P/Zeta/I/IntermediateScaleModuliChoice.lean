/- Reading edition
Proves `exists_intermediate_scale_moduli`. For each `c₀`, it chooses `c` with
`c₀ ≤ c` such that, under `ParameterSet` and `ScaleConditions2` hypotheses and stated
separation bounds between `q₂`, `q₁`, and `q'`, there are natural numbers `modulusOf`,
`q₁'`, and `R'` satisfying the stated positivity, spacing, and upper-bound
inequalities. In particular, `q₂` times `sc.T ^ 10` is at most `modulusOf`, and
`modulusOf` times `sc.T ^ 4` is at most `q'`. Note `modulusOf` is only a name for the
intermediate natural number, and `R'` is only a natural number satisfying the
displayed bounds. The plain names `hCeilGe2`, `hCeilLe4`, and `hTPowLe2` contain
numerals that do not state their bounds. The imported `threshold_le_half` supplies a
power bound with no half in it.
-/

module
public import P.Zeta.H.HarmonicBalanceParameterBundle

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.SieveParams.WideScaleTransfer

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate ZetaTheory.ProjectiveLineShells ZetaTheory.SieveParams

theorem exists_intermediate_scale_moduli (c₀ : ℕ) : ∃ c : ℕ, c₀ ≤ c ∧ ∀ {w : ZeroEstimates.Setup2} {sc : InfiniteDepthScaling} {h η β : ℝ} {r : ℕ} {Φ : Type}
    [Fintype Φ] [DecidableEq Φ] {k₀ : ℤ} {Θ z lo U radius3 US zc δ δ₁ o e Λ : ℝ} {q₁ q₂ q' : ℕ},
    ParameterSet h η β r k₀ → ScaleConditions2 c Θ w sc h η β r Φ k₀ z lo U radius3 US zc δ δ₁ o e Λ → 0 < q₂ →
    4 ^ segmentDegree β r * sc.T ^ c * q₂ ≤ q₁ → (q₂ : ℝ) * sc.T ^ 20 ≤ q' →
    ∃ modulusOf q₁' R' : ℕ, 0 < modulusOf ∧ 0 < q₁' ∧ (q₂ : ℝ) * sc.T ^ 10 ≤ modulusOf ∧ (modulusOf : ℝ) * sc.T ^ 4 ≤ q' ∧
      4 ^ segmentDegree β r * (segmentDegree β r + 1) * sc.T ^ 10 * modulusOf ≤ q₁' ∧ (q₁' : ℝ) * sc.T ^ c₀ ≤ q₁ ∧ (q₂ : ℝ) ≤ q₁' ∧
      scaledHeight2 h * shiftedLevelCount β r * sc.G ^ 2 + 2 ≤ R' ∧ (R' : ℝ) ≤ sc.G ^ 4 := by
  refine ⟨c₀ + 22, by omega, ?_⟩
  intro w sc h η β r Φ _ _ k₀ Θ z lo U radius3 US zc δ δ₁ o e Λ q₁ q₂ q' hN hR hq₂ hq₁ hq'
  have hT : (10 : ℝ) ^ 5000 ≤ sc.T := hR.env.prime_power_scale_of_bounds.1
  have hEightLeTenPow : (8 : ℝ) ≤ 10 ^ 5000 :=
    calc (8 : ℝ) ≤ 10 ^ 1 := by norm_num
      _ ≤ 10 ^ 5000 := pow_le_pow_right₀ (by norm_num) (by norm_num)
  have hEightLeT : (8 : ℝ) ≤ sc.T := hEightLeTenPow.trans hT
  clear hEightLeTenPow hT
  have hOneLeT : (1 : ℝ) ≤ sc.T := by linarith
  have hβ := hN.betaPos
  have hrN : (r : ℝ) ≤ segmentDegree β r := by
    have h1 : (r : ℝ) ≤ 60 * r / β := by
      rw [le_div_iff₀ hβ]
      have := hN.beta_le_one_twentieth
      have : (0 : ℝ) ≤ r := by positivity
      nlinarith
    exact h1.trans (Nat.le_ceil _)
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hN.one_le_r
  have hN1 : (1 : ℝ) ≤ segmentDegree β r := hr1.trans hrN
  have hOneLeTheta : 1 ≤ Θ := hN1.trans hR.hSizeLeTheta
  have hSegmentDegreeLeT : (segmentDegree β r : ℝ) ≤ sc.T :=
    hR.hSizeLeTheta.trans ((le_self_pow₀ hOneLeTheta (by omega)).trans hR.env.powerBound2)
  have hOneLeQTwo : (1 : ℝ) ≤ q₂ := by exact_mod_cast hq₂
  have hOneLeTPowTen : (1 : ℝ) ≤ sc.T ^ 10 := one_le_pow₀ hOneLeT
  have hA1 : (1 : ℝ) ≤ (q₂ : ℝ) * sc.T ^ 10 := one_le_mul_of_one_le_of_one_le hOneLeQTwo hOneLeTPowTen
  have hCeilGe2 : (q₂ : ℝ) * sc.T ^ 10 ≤ (⌈(q₂ : ℝ) * sc.T ^ 10⌉₊ : ℕ) := Nat.le_ceil _
  have hCeilLe4 : ((⌈(q₂ : ℝ) * sc.T ^ 10⌉₊ : ℕ) : ℝ) ≤ 2 * ((q₂ : ℝ) * sc.T ^ 10) := by
    have := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ (q₂ : ℝ) * sc.T ^ 10 by positivity)
    linarith
  have hOneLeFourPow : (1 : ℝ) ≤ (4 : ℝ) ^ segmentDegree β r := one_le_pow₀ (by norm_num)
  have hB1 : (1 : ℝ) ≤ (4 : ℝ) ^ segmentDegree β r * ((segmentDegree β r : ℝ) + 1) * sc.T ^ 10 := by
    have : (1 : ℝ) ≤ (segmentDegree β r : ℝ) + 1 := by linarith
    have := one_le_mul_of_one_le_of_one_le hOneLeFourPow this
    exact one_le_mul_of_one_le_of_one_le this hOneLeTPowTen
  have hCeilQTwoTPowLe : ((⌈(q₂ : ℝ) * sc.T ^ 10⌉₊ : ℕ) : ℝ) ≤
      (4 : ℝ) ^ segmentDegree β r * ((segmentDegree β r : ℝ) + 1) * sc.T ^ 10 * (⌈(q₂ : ℝ) * sc.T ^ 10⌉₊ : ℕ) := by
    have : (0 : ℝ) ≤ ((⌈(q₂ : ℝ) * sc.T ^ 10⌉₊ : ℕ) : ℝ) := by positivity
    nlinarith
  have hX1 : (1 : ℝ) ≤
      (4 : ℝ) ^ segmentDegree β r * ((segmentDegree β r : ℝ) + 1) * sc.T ^ 10 * (⌈(q₂ : ℝ) * sc.T ^ 10⌉₊ : ℕ) := by
    linarith
  have hρ : ((shiftedLevelCount β r : ℕ) : ℝ) ≤ 3 * sc.T := by
    simp only [shiftedLevelCount]; push_cast; linarith
  have hTPowLe2 : sc.T ^ (c₀ + 22) ≤ h := hR.env.threshold_le_half
  have hOneLeH : (1 : ℝ) ≤ h := (one_le_pow₀ hOneLeT).trans hTPowLe2
  have hOneLeHT : (1 : ℝ) ≤ h * sc.T := one_le_mul_of_one_le_of_one_le hOneLeH hOneLeT
  have hG : h * sc.T ≤ sc.G :=
    (le_self_pow₀ hOneLeHT (by omega)).trans hR.env.scaleCondition
  have hEightLeG : (8 : ℝ) ≤ sc.G := by nlinarith
  refine ⟨⌈(q₂ : ℝ) * sc.T ^ 10⌉₊,
    ⌈(4 : ℝ) ^ segmentDegree β r * ((segmentDegree β r : ℝ) + 1) * sc.T ^ 10 * (⌈(q₂ : ℝ) * sc.T ^ 10⌉₊ : ℕ)⌉₊,
    ⌈scaledHeight2 h * (shiftedLevelCount β r : ℝ) * sc.G ^ 2 + 2⌉₊, ?_, ?_, hCeilGe2, ?_, ?_, ?_, ?_, Nat.le_ceil _, ?_⟩
  · exact Nat.ceil_pos.mpr (by positivity)
  · exact Nat.ceil_pos.mpr (by linarith)
  · have hTwoLeTPowSix : (2 : ℝ) ≤ sc.T ^ 6 := by
      have : sc.T ≤ sc.T ^ 6 := le_self_pow₀ hOneLeT (by norm_num)
      linarith
    have hTwoTPowLeTPow : (2 : ℝ) * sc.T ^ 14 ≤ sc.T ^ 20 := by
      calc (2 : ℝ) * sc.T ^ 14 ≤ sc.T ^ 6 * sc.T ^ 14 := by gcongr
        _ = sc.T ^ 20 := by ring
    calc ((⌈(q₂ : ℝ) * sc.T ^ 10⌉₊ : ℕ) : ℝ) * sc.T ^ 4 ≤ 2 * ((q₂ : ℝ) * sc.T ^ 10) * sc.T ^ 4 := by
          gcongr
      _ = (q₂ : ℝ) * (2 * sc.T ^ 14) := by ring
      _ ≤ (q₂ : ℝ) * sc.T ^ 20 := by gcongr
      _ ≤ q' := hq'
  · exact_mod_cast Nat.le_ceil _
  · have hc := Nat.ceil_lt_add_one (show (0 : ℝ) ≤
      (4 : ℝ) ^ segmentDegree β r * ((segmentDegree β r : ℝ) + 1) * sc.T ^ 10 * (⌈(q₂ : ℝ) * sc.T ^ 10⌉₊ : ℕ) by positivity)
    have h2 : (4 : ℝ) * ((segmentDegree β r : ℝ) + 1) ≤ sc.T ^ 2 := by nlinarith
    have hPc : (0 : ℝ) ≤ sc.T ^ c₀ := by positivity
    calc ((⌈(4 : ℝ) ^ segmentDegree β r * ((segmentDegree β r : ℝ) + 1) * sc.T ^ 10 *
            (⌈(q₂ : ℝ) * sc.T ^ 10⌉₊ : ℕ)⌉₊ : ℕ) : ℝ) * sc.T ^ c₀
        ≤ (2 * ((4 : ℝ) ^ segmentDegree β r * ((segmentDegree β r : ℝ) + 1) * sc.T ^ 10 *
            (⌈(q₂ : ℝ) * sc.T ^ 10⌉₊ : ℕ))) * sc.T ^ c₀ := by gcongr; linarith
      _ ≤ (2 * ((4 : ℝ) ^ segmentDegree β r * ((segmentDegree β r : ℝ) + 1) * sc.T ^ 10 *
            (2 * ((q₂ : ℝ) * sc.T ^ 10)))) * sc.T ^ c₀ := by gcongr
      _ = (4 : ℝ) ^ segmentDegree β r * (4 * ((segmentDegree β r : ℝ) + 1)) * sc.T ^ (20 + c₀) * q₂ := by ring
      _ ≤ (4 : ℝ) ^ segmentDegree β r * sc.T ^ 2 * sc.T ^ (20 + c₀) * q₂ := by gcongr
      _ = (4 : ℝ) ^ segmentDegree β r * sc.T ^ (c₀ + 22) * q₂ := by ring
      _ ≤ q₁ := hq₁
  · have : (q₂ : ℝ) ≤ (q₂ : ℝ) * sc.T ^ 10 := le_mul_of_one_le_right (by positivity) hOneLeTPowTen
    have := Nat.le_ceil ((4 : ℝ) ^ segmentDegree β r * ((segmentDegree β r : ℝ) + 1) * sc.T ^ 10 *
      (⌈(q₂ : ℝ) * sc.T ^ 10⌉₊ : ℕ))
    linarith
  · have hc := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ scaledHeight2 h * (shiftedLevelCount β r : ℝ) * sc.G ^ 2 + 2 by
      unfold scaledHeight2; positivity)
    have hProductLeFiveG : scaledHeight2 h * (shiftedLevelCount β r : ℝ) ≤ 5 * sc.G := by
      unfold scaledHeight2
      have h0 : (0 : ℝ) ≤ h := by linarith
      calc 7 / 5 * h * (shiftedLevelCount β r : ℝ) ≤ 7 / 5 * h * (3 * sc.T) := by gcongr
        _ = 21 / 5 * (h * sc.T) := by ring
        _ ≤ 5 * sc.G := by nlinarith
    have hGSqNonneg : (0 : ℝ) ≤ sc.G ^ 2 := by positivity
    have h3 : scaledHeight2 h * (shiftedLevelCount β r : ℝ) * sc.G ^ 2 ≤ 5 * sc.G ^ 3 := by
      calc scaledHeight2 h * (shiftedLevelCount β r : ℝ) * sc.G ^ 2 ≤ 5 * sc.G * sc.G ^ 2 := by gcongr
        _ = 5 * sc.G ^ 3 := by ring
    have hOneLeGCube : (1 : ℝ) ≤ sc.G ^ 3 := one_le_pow₀ (by linarith)
    have h4 : 8 * sc.G ^ 3 ≤ sc.G ^ 4 := by
      calc 8 * sc.G ^ 3 ≤ sc.G * sc.G ^ 3 := by gcongr
        _ = sc.G ^ 4 := by ring
    linarith

end ZetaTheory.SieveParams.WideScaleTransfer
