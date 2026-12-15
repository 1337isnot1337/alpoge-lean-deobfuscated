/- Reading edition
States and proves that, under the harmonic balance hypotheses, there exist intermediate
moduli with controlled logarithms supporting approximating cell families for every profile
index.
-/

module
public import P.Zeta.H.HarmonicBalanceParameterBundle
public import P.Zeta.W.WeightProfileSupportBounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.SieveParams.ShearedNodeEstimates.NestedShiftDistance

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate ZetaTheory.ProjectiveLineShells ZetaTheory.SieveParams

def intermediateModuliStatement : Prop :=
  ∃ c : ℕ, ∀ {w : ZeroEstimates.Setup2} {sc : InfiniteDepthScaling} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ] [DecidableEq Φ] {k₀ : ℤ}
    {Θ z lo U radius3 US zc : ℝ} {modulus7 Q q₁ : ℕ} [NeZero modulus7] [NeZero Q] [NeZero q₁],
    ParameterSet h η β r k₀ → ScaleConditions2 c Θ w sc h η β r Φ k₀ z lo U radius3 US zc 0 0 0 0 0 →
    4 ^ segmentDegree β r * (segmentDegree β r + 1) * sc.T ^ 10 * Q ≤ modulus7 → radius3 ≤ Real.log modulus7 →
    Real.log modulus7 + Real.log h + 40 * Real.log sc.T ≤ US → Real.log q₁ ≤ z →
    ∃ Q₂ ceilY Q₃ : ℕ, ∃ _ : NeZero Q₂, ∃ _ : NeZero ceilY, ∃ _ : NeZero Q₃,
      h * sc.T ^ 2 * Q ≤ Q₂ ∧ 4 ^ segmentDegree β r * (segmentDegree β r + 1) * sc.T ^ 10 * Q₂ ≤ ceilY ∧ (q₁ : ℝ) * sc.T ^ 10 ≤ ceilY ∧
      (ceilY : ℝ) * sc.T ^ 10 ≤ Q₃ ∧ radius3 ≤ Real.log ceilY ∧ Real.log ceilY + 10 * Real.log sc.T ≤ US ∧
      Real.log Q₃ ≤ US ∧ Nonempty (∀ x : GridParameters Φ β r, w.VanishingWeights sc ceilY ((averagedExcessFamily (β := β) h η k₀ x).toBoundedStep h η)) ∧
      Nonempty (∀ x : GridParameters Φ β r, w.VanishingWeights sc Q₃ ((averagedExcessFamily (β := β) h η k₀ x).toBoundedStep h η))

theorem exists_intermediate_moduli2 : intermediateModuliStatement := by
  refine ⟨2000, ?_⟩
  intro w sc h η β r Φ _ _ k₀ Θ z lo U radius3 US zc modulus7 Q q₁ _ _ _ hN hR hScaleAux hl₁ hl₂ hFinalBound
  have hT : (10 : ℝ) ^ 5000 ≤ sc.T := hR.env.prime_power_scale_of_bounds.1
  have hOneLeT : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hT
  have hTPos : (0 : ℝ) < sc.T := lt_of_lt_of_le zero_lt_one hOneLeT
  have hLogTNonneg : 0 ≤ Real.log sc.T := Real.log_nonneg hOneLeT
  have hLogTwoLeLogT : Real.log 2 ≤ Real.log sc.T :=
    Real.log_le_log (by norm_num)
      (le_trans (le_trans (by norm_num : (2 : ℝ) ≤ 10 ^ 1) (pow_le_pow_right₀ (by norm_num) (by norm_num))) hT)
  clear hT
  have hLogTwoNonneg : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hTSqLeH : sc.T ^ 2 ≤ h := le_trans (pow_le_pow_right₀ hOneLeT (by norm_num : 2 ≤ 2000)) hR.env.threshold_le_half
  have hOneLeTSq : (1 : ℝ) ≤ sc.T ^ 2 := one_le_pow₀ hOneLeT
  have hOneLeH : 1 ≤ h := le_trans hOneLeTSq hTSqLeH
  have hHPos : 0 < h := lt_of_lt_of_le zero_lt_one hOneLeH
  have hLogHNonneg : 0 ≤ Real.log h := Real.log_nonneg hOneLeH
  have hOneLeTPowTen : (1 : ℝ) ≤ sc.T ^ 10 := one_le_pow₀ hOneLeT
  set f : ℝ := 4 ^ segmentDegree β r * ((segmentDegree β r : ℝ) + 1) * sc.T ^ 10 with hF4
  have hf1 : 1 ≤ f :=
    one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (by linarith [(Nat.cast_nonneg (segmentDegree β r) : (0 : ℝ) ≤ _)]))
      hOneLeTPowTen
  have hOneLeQ : (1 : ℝ) ≤ Q := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne Q)
  have hOneLeModulus2 : (1 : ℝ) ≤ modulus7 := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne modulus7)
  have hOneLeQOne : (1 : ℝ) ≤ q₁ := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne q₁)
  have hLogQOneAddLogTBound : Real.log q₁ + 10 * Real.log sc.T ≤ US - 30 * Real.log sc.T := by
    have h1 := hR.hULower8
    have h2 := hR.hUAddLogLeUS
    have h3 : 0 ≤ sc.T ^ (1 / 2000 : ℝ) := by positivity
    linarith
  set x₂ : ℝ := h * sc.T ^ 2 * Q with hx₂
  have hOneLeXTwo : 1 ≤ x₂ := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hOneLeH hOneLeTSq) hOneLeQ
  set Q₂ : ℕ := ⌈x₂⌉₊ with hQTwoDef2
  have hXTwoLeQTwo : x₂ ≤ Q₂ := Nat.le_ceil _
  have hQTwoLeTwice : (Q₂ : ℝ) ≤ 2 * x₂ := (Nat.ceil_lt_add_one (by linarith)).le.trans (by linarith)
  have hQTwoNe : NeZero Q₂ := ⟨(Nat.ceil_pos.2 (by linarith)).ne'⟩
  have hQTwoNonneg : (0 : ℝ) ≤ Q₂ := Nat.cast_nonneg _
  set y : ℝ := max (max (f * Q₂) (q₁ * sc.T ^ 10)) modulus7 with hy
  have hy1 : 1 ≤ y := le_trans hOneLeModulus2 (le_max_right _ _)
  have hy0 : 0 < y := lt_of_lt_of_le zero_lt_one hy1
  set ceilY : ℕ := ⌈y⌉₊ with hCeilYDef
  have hYLeCeil : y ≤ ceilY := Nat.le_ceil _
  have hCeilYLeTwice : (ceilY : ℝ) ≤ 2 * y := (Nat.ceil_lt_add_one (by linarith)).le.trans (by linarith)
  have hCeilYNe : NeZero ceilY := ⟨(Nat.ceil_pos.2 (by linarith)).ne'⟩
  have hCeilYPos : (0 : ℝ) < ceilY := lt_of_lt_of_le hy0 hYLeCeil
  set x₃ : ℝ := (ceilY : ℝ) * sc.T ^ 10 with hx₃
  have hOneLeXThree : 1 ≤ x₃ := one_le_mul_of_one_le_of_one_le (by linarith) hOneLeTPowTen
  set Q₃ : ℕ := ⌈x₃⌉₊ with hQThreeDef
  have hXThreeLeQThree : x₃ ≤ Q₃ := Nat.le_ceil _
  have hQThreeLeTwice : (Q₃ : ℝ) ≤ 2 * x₃ := (Nat.ceil_lt_add_one (by linarith)).le.trans (by linarith)
  have hQThreeNe : NeZero Q₃ := ⟨(Nat.ceil_pos.2 (by linarith)).ne'⟩
  set B : ℝ := US - 30 * Real.log sc.T + Real.log 2 with hB
  have hYLeExpB : y ≤ Real.exp B := by
    refine max_le (max_le ?_ ?_) ?_
    · rw [← Real.log_le_iff_le_exp (by positivity)]
      have e1 : f * Q₂ ≤ 2 * h * sc.T ^ 2 * modulus7 := by
        calc f * Q₂ ≤ f * (2 * x₂) := mul_le_mul_of_nonneg_left hQTwoLeTwice (by linarith)
          _ = 2 * h * sc.T ^ 2 * (f * Q) := by rw [hx₂]; ring
          _ ≤ 2 * h * sc.T ^ 2 * modulus7 := mul_le_mul_of_nonneg_left hScaleAux (by positivity)
      have e2 : Real.log (2 * h * sc.T ^ 2 * modulus7) = Real.log 2 + Real.log h + 2 * Real.log sc.T + Real.log modulus7 := by
        rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
          Real.log_mul (by positivity) (by positivity), Real.log_pow]
        push_cast; ring
      have hLogMonotoneBound := Real.log_le_log (by positivity) e1
      linarith
    · rw [← Real.log_le_iff_le_exp (by positivity), Real.log_mul (by positivity) (by positivity), Real.log_pow]
      push_cast
      linarith
    · rw [← Real.log_le_iff_le_exp (by positivity)]
      linarith
  have hLogYLeB : Real.log y ≤ B := (Real.log_le_iff_le_exp hy0).2 hYLeExpB
  have hLogCeilYBound2 : Real.log ceilY ≤ Real.log 2 + B := by
    have := Real.log_le_log hCeilYPos hCeilYLeTwice
    rw [Real.log_mul (by norm_num) (by positivity)] at this
    linarith
  have hLogQThreeBound : Real.log Q₃ ≤ Real.log 2 + Real.log ceilY + 10 * Real.log sc.T := by
    have := Real.log_le_log (by positivity) hQThreeLeTwice
    rw [Real.log_mul (by norm_num) (by positivity), hx₃, Real.log_mul (by positivity) (by positivity),
      Real.log_pow] at this
    push_cast at this
    linarith
  have hModulusLeCeilY : (modulus7 : ℝ) ≤ ceilY := le_trans (le_max_right _ _) hYLeCeil
  have hRadiusLeLogCeilY : radius3 ≤ Real.log ceilY := hl₁.trans (Real.log_le_log (by positivity) hModulusLeCeilY)
  have hLogCeilYMargin : Real.log ceilY + 10 * Real.log sc.T ≤ US := by linarith
  have hLogQThreeLeUS : Real.log Q₃ ≤ US := by linarith
  have hCeilYLeQThree : (ceilY : ℝ) ≤ Q₃ := le_trans (le_mul_of_one_le_right (by positivity) hOneLeTPowTen) hXThreeLeQThree
  have hRadiusLeLogQThree : radius3 ≤ Real.log Q₃ := hRadiusLeLogCeilY.trans (Real.log_le_log hCeilYPos hCeilYLeQThree)
  have hCeilYVanishingWeights : ∀ x : GridParameters Φ β r, Nonempty (w.VanishingWeights sc ceilY ((averagedExcessFamily (β := β) h η k₀ x).toBoundedStep h η)) := fun x =>
    (hR.exists_good_modulus _ (withinBounds_averagedWeight hN _ (Nat.lt_succ_iff.mp x.2.isLt))).1 ceilY hRadiusLeLogCeilY (by linarith)
  have hQThreeVanishingWeights : ∀ x : GridParameters Φ β r, Nonempty (w.VanishingWeights sc Q₃ ((averagedExcessFamily (β := β) h η k₀ x).toBoundedStep h η)) := fun x =>
    (hR.exists_good_modulus _ (withinBounds_averagedWeight hN _ (Nat.lt_succ_iff.mp x.2.isLt))).1 Q₃ hRadiusLeLogQThree hLogQThreeLeUS
  refine ⟨Q₂, ceilY, Q₃, hQTwoNe, hCeilYNe, hQThreeNe, hXTwoLeQTwo, le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hYLeCeil,
    le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hYLeCeil, hXThreeLeQThree, hRadiusLeLogCeilY, hLogCeilYMargin, hLogQThreeLeUS,
    ⟨fun x => (hCeilYVanishingWeights x).some⟩, ⟨fun x => (hQThreeVanishingWeights x).some⟩⟩

end ZetaTheory.SieveParams.ShearedNodeEstimates.NestedShiftDistance
