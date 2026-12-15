/- Reading edition
Builds a parity equivalence splitting indices below 2ⁿ⁺¹ into two copies below 2ⁿ, relates
iterated dyadic splits of profiles, and proves a transfer theorem with error 2^h0(δ+4o1).
-/

module

public import P.Zeta.H.HalvingSplitTransfer
public import P.Zeta.D.DyadicLayerWeightAndEnergyBounds
public import P.Zeta.S.SharedIntervalParameterMonotonicity
public import P.Zeta.S.ShiftedWeightStageConstruction

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.SieveParams.IntegralDifferentialLift

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate ZetaTheory.WeightedStepFiberCompatibility

private theorem half_lt_pow {n a : ℕ} (h : a < 2 ^ (n + 1)) : a / 2 < 2 ^ n := by
  rw [pow_succ] at h
  generalize 2 ^ n = N at h ⊢
  omega

private theorem two_mul_add_lt_pow_succ {n a b : ℕ} (h : a < 2 ^ n) (hb : b ≤ 1) : 2 * a + b < 2 ^ (n + 1) := by
  rw [pow_succ]
  generalize 2 ^ n = N at h ⊢
  omega

private theorem fin_half_lt_pow {n : ℕ} (l : Fin (2 ^ (n + 1))) : l.val / 2 < 2 ^ n := half_lt_pow l.isLt

private theorem double_fin_val_lt_two_pow_succ {n : ℕ} (i : Fin (2 ^ n)) : 2 * i.val < 2 ^ (n + 1) := two_mul_add_lt_pow_succ (b := 0) i.isLt (by norm_num)

private theorem two_mul_add_one_lt_pow_succ {n : ℕ} (i : Fin (2 ^ n)) : 2 * i.val + 1 < 2 ^ (n + 1) := two_mul_add_lt_pow_succ i.isLt le_rfl

private def parityFinEquiv (σ : Type) (n : ℕ) : σ × Fin (2 ^ (n + 1)) ≃ (σ × Fin (2 ^ n)) ⊕ (σ × Fin (2 ^ n)) where
  toFun x := if x.2.val % 2 = 0 then Sum.inl (x.1, ⟨x.2.val / 2, fin_half_lt_pow x.2⟩)
    else Sum.inr (x.1, ⟨x.2.val / 2, fin_half_lt_pow x.2⟩)
  invFun := Sum.elim (fun y => (y.1, ⟨2 * y.2.val, double_fin_val_lt_two_pow_succ y.2⟩))
    (fun y => (y.1, ⟨2 * y.2.val + 1, two_mul_add_one_lt_pow_succ y.2⟩))
  left_inv := by
    rintro ⟨a, l⟩
    by_cases hl : l.val % 2 = 0
    · simp only [hl, ite_true, Sum.elim_inl]
      exact Prod.ext rfl (Fin.ext (by simp only; omega))
    · simp only [hl, ite_false, Sum.elim_inr]
      exact Prod.ext rfl (Fin.ext (by simp only; omega))
  right_inv := by
    rintro (⟨a, i⟩ | ⟨a, i⟩)
    · have h1 : (2 * i.val) % 2 = 0 := by omega
      simp only [Sum.elim_inl, h1, ite_true]
      exact congrArg Sum.inl (Prod.ext rfl (Fin.ext (by simp only; omega)))
    · have h1 : ¬ (2 * i.val + 1) % 2 = 0 := by omega
      simp only [Sum.elim_inr, h1, ite_false]
      exact congrArg Sum.inr (Prod.ext rfl (Fin.ext (by simp only; omega)))

private def finPowZeroEquiv (σ : Type) : σ × Fin (2 ^ 0) ≃ σ where
  toFun := Prod.fst
  invFun x := (x, ⟨0, by norm_num⟩)
  left_inv := by
    rintro ⟨a, l⟩
    exact Prod.ext rfl (Fin.ext (by have := l.isLt; simp only [pow_zero] at this ⊢; omega))
  right_inv := fun _ => rfl

private theorem two_mul_min_half (a b : ℝ≥0) : 2 * min (min 1 (a - b)) (1 / 2) = min 1 (2 * a - 2 * b) := by
  rw [← NNReal.coe_inj]
  simp only [NNReal.coe_mul, NNReal.coe_min, NNReal.coe_sub_def, NNReal.coe_one, NNReal.coe_ofNat,
    NNReal.coe_div]
  simp only [min_def, max_def]
  split_ifs <;> linarith

private theorem two_mul_min_sub_half (a b : ℝ≥0) : 2 * (min 1 (a - b) - 1 / 2) = min 1 (2 * a - (2 * b + 1)) := by
  rw [← NNReal.coe_inj]
  simp only [NNReal.coe_mul, NNReal.coe_min, NNReal.coe_sub_def, NNReal.coe_one, NNReal.coe_ofNat,
    NNReal.coe_div, NNReal.coe_add]
  simp only [min_def, max_def]
  split_ifs <;> linarith

private theorem dyadicSplit_eq_succ {σ : Type} (P : σ → WeightSystem) (n : ℕ) :
    (fun a => splitHalfWeights (dyadicLayers n P) (parityFinEquiv σ n a)) = dyadicLayers (n + 1) P := by
  funext x j k
  obtain ⟨x, l⟩ := x
  have hp : (2 : ℝ≥0) ^ (n + 1) * P x j k = 2 * ((2 : ℝ≥0) ^ n * P x j k) := by ring
  by_cases hl : l.val % 2 = 0
  · have e1 : l.val = 2 * (l.val / 2) := by omega
    have hScaleAux24 : ((l.val : ℕ) : ℝ≥0) = 2 * ((l.val / 2 : ℕ) : ℝ≥0) := by
      calc ((l.val : ℕ) : ℝ≥0) = ((2 * (l.val / 2) : ℕ) : ℝ≥0) := congrArg _ e1
        _ = 2 * ((l.val / 2 : ℕ) : ℝ≥0) := by push_cast; ring
    simp only [parityFinEquiv, Equiv.coe_fn_mk, hl, ite_true, splitHalfWeights, Sum.elim_inl, scaleWeights2, cappedWeights, dyadicLayers]
    rw [hp, hScaleAux24]
    exact two_mul_min_half _ _
  · have e1 : l.val = 2 * (l.val / 2) + 1 := by omega
    have hScaleAux24 : ((l.val : ℕ) : ℝ≥0) = 2 * ((l.val / 2 : ℕ) : ℝ≥0) + 1 := by
      calc ((l.val : ℕ) : ℝ≥0) = ((2 * (l.val / 2) + 1 : ℕ) : ℝ≥0) := congrArg _ e1
        _ = 2 * ((l.val / 2 : ℕ) : ℝ≥0) + 1 := by push_cast; ring
    simp only [parityFinEquiv, Equiv.coe_fn_mk, hl, ite_false, splitHalfWeights, Sum.elim_inr, scaleWeights2, excessWeights, dyadicLayers]
    rw [hp, hScaleAux24]
    exact two_mul_min_sub_half _ _

private theorem dyadicSplit_zero {σ : Type} {P : σ → WeightSystem} {m : ℕ} {k₀ k₁ : ℤ} (hP : ∀ α, (P α).withinBounds m k₀ k₁) :
    dyadicLayers 0 P = fun a => P (finPowZeroEquiv σ a) := by
  funext x j k
  obtain ⟨x, l⟩ := x
  have hl : (l : ℕ) = 0 := by have := l.isLt; simp only [pow_zero] at this; omega
  simp only [dyadicLayers, pow_zero, one_mul, hl, Nat.cast_zero, tsub_zero, finPowZeroEquiv, Equiv.coe_fn_mk]
  exact min_eq_right ((hP x).2.1 j k)

private theorem two_pow_mul_le_of_exponent_le {X B : ℝ} {n h₀ : ℕ} (hn : n ≤ h₀) (hB : 0 ≤ B) (h : 2 ^ h₀ * X ≤ B) :
    2 ^ n * X ≤ B := by
  rcases le_total 0 X with hX | hX
  · exact le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hn) hX) h
  · exact le_trans (mul_nonpos_of_nonneg_of_nonpos (by positivity) hX) hB

theorem dyadic_split_transfer : ∃ c : ℕ, ∀ {w : ZeroEstimates.Setup2} {sc : InfiniteDepthScaling} {h η : ℝ} {m : ℕ} {k₀ k₁ : ℤ} {lo U zc z : ℝ}
    {σ : Type} [Fintype σ] [DecidableEq σ] {P : σ → WeightSystem} {D R o ε S S₁ deltaR : ℝ} (e j h₀ : ℕ),
    PrimePowerApproximation.isAdmissible2 sc → sc.e ≤ (sc.T ^ c)⁻¹ → HasUniformWeightApproximations w sc h η m k₀ k₁ lo (U + 30 * Real.log sc.T) zc →
    (∀ α, (P α).withinBounds m k₀ k₁) → zc ≤ Real.log ((2 ^ (e - 2 * j * h₀) : ℕ) : ℝ) → e * Real.log 2 ≤ z → 1 ≤ z →
    2 ^ (h₀ + 1) * (Fintype.card σ : ℝ) * z ≤ sc.T ^ (1 / 1000 : ℝ) → TransferCertificate.ApproxRegime S S₁ deltaR →
    2 ^ (h₀ + 1) * (Fintype.card σ : ℝ) * z ≤ S₁ →
    2 ^ h₀ * (10 ^ 5 * (Real.sqrt (2 ^ h₀ * Fintype.card σ * z) * Real.log S₁ + 1)) ≤ S₁ →
    10 ^ 12 * (S₁ ^ 6 * Real.log S) ≤ S → 2 ^ h₀ * R ≤ S₁ / 16 →
    2 ^ h₀ * (D + 50 * S₁ ^ 6 * Real.log S) ≤ S / 10 ^ 11 →
    e * Real.log 2 + (30 * h₀ + 60) * Real.log sc.T ≤ U →
    lo + (c + 30) * Real.log sc.T ≤ U - 30 * h₀ * Real.log sc.T → zc ≤ lo → 1 ≤ Fintype.card σ → U + 30 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ) →
    2 ^ h₀ * (R + 5000 * Real.sqrt (2 ^ h₀ * Fintype.card σ * z) * Real.log S₁ + deltaR) ≤ S₁ / 8 → sc.T ^ 10 ≤ (2 : ℝ) ^ j → (2 : ℝ) ^ j ≤ 2 * sc.T ^ 10 →
    2 * j * h₀ ≤ e →
    ∀ s : HasLocalProductExpansion w sc h η P (fun _ => 2 ^ e) D R o ε,
      ∃ s' : HasLocalProductExpansion w sc h η (dyadicLayers h₀ P) (fun _ => 2 ^ (e - 2 * j * h₀)) (2 ^ h₀ * (D + 50 * S₁ ^ 6 * Real.log S))
          (2 ^ h₀ * (R + 5000 * Real.sqrt (2 ^ h₀ * Fintype.card σ * z) * Real.log S₁ + deltaR))
          (2 ^ h₀ * (o + 70 * deltaR)) (2 ^ h₀ * (ε + 4 * o₁ sc)),
        ∀ δ : ℝ, PrimePowerApproximation.UniformStackApproximation sc (boundedStepFamily h η P) s.y lo U δ →
          PrimePowerApproximation.UniformStackApproximation sc (boundedStepFamily h η (dyadicLayers h₀ P)) s'.y lo (U - 30 * h₀ * Real.log sc.T) (2 ^ h₀ * (δ + 4 * o₁ sc)) := by
  obtain ⟨c, hc⟩ := halving_split_transfer
  refine ⟨c, ?_⟩
  intro w sc h η m k₀ k₁ lo U zc z σ hSigmaOneApply hSigmaSpec P D R o ε S S₁ deltaR e j h₀ hT hce hSup hWithin hScaleSpec hModelSpec hHeightBound hHeightAux hRadius
    hS1 hsq hS hSAux8 hD hUnitNondegenerate hlo hUBound11 hCardPos6 hUT hGoodScale hj1 hj2 hTwoPowJLeW s
  have hOneLeT : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hT.1
  have hTNonneg : (0 : ℝ) ≤ sc.T := by linarith
  have hLogTNonneg : 0 ≤ Real.log sc.T := Real.log_nonneg hOneLeT
  have hSOneLower : (10 : ℝ) ^ 9 ≤ S₁ := hRadius.hBase3
  have hOneLeSOne : (1 : ℝ) ≤ S₁ := le_trans (by norm_num) hSOneLower
  have hSOnePos : (0 : ℝ) < S₁ := by linarith
  have hL : 0 ≤ Real.log S₁ := Real.log_nonneg hOneLeSOne
  have hSLower : (100 : ℝ) ≤ S := hRadius.hHundredLe7
  have hSPos : (0 : ℝ) < S := by linarith
  have hLogSNonneg : 0 ≤ Real.log S := Real.log_nonneg (by linarith)
  have hδr : 0 ≤ deltaR := le_trans (by positivity) hRadius.lo_le2
  have ho₁ : 0 ≤ o₁ sc := by
    unfold o₁ PrimePowerApproximation.lowDigitSum
    exact Real.rpow_nonneg hTNonneg _
  have hK : 0 ≤ 50 * S₁ ^ 6 * Real.log S := by positivity
  have hzNonneg : (0 : ℝ) ≤ z := by linarith
  have hcz : (0 : ℝ) ≤ (Fintype.card σ : ℝ) * z := mul_nonneg (Nat.cast_nonneg _) hzNonneg
  have hA : ∀ n n' : ℕ, n ≤ n' → 5000 * Real.sqrt (2 ^ n * Fintype.card σ * z) * Real.log S₁ ≤
      5000 * Real.sqrt (2 ^ n' * Fintype.card σ * z) * Real.log S₁ := by
    intro n n' hnn
    have h1 : (2 : ℝ) ^ n * Fintype.card σ * z ≤ 2 ^ n' * Fintype.card σ * z := by
      rw [mul_assoc, mul_assoc]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hnn) hcz
    have h2 := Real.sqrt_le_sqrt h1
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 (by norm_num)) hL
  have hErrNonneg : ∀ n : ℕ, 0 ≤ 5000 * Real.sqrt (2 ^ n * Fintype.card σ * z) * Real.log S₁ := fun n => by
    positivity
  have key : ∀ n : ℕ, n ≤ h₀ → ∀ k : ℕ, k = e - 2 * j * n →
      ∃ s' : HasLocalProductExpansion w sc h η (dyadicLayers n P) (fun _ => 2 ^ k)
          (2 ^ n * D + (2 ^ n - 1) * (50 * S₁ ^ 6 * Real.log S))
          (2 ^ n * R + (2 ^ n - 1) * (5000 * Real.sqrt (2 ^ n * Fintype.card σ * z) * Real.log S₁ + deltaR))
          (2 ^ n * o + (2 ^ n - 1) * (70 * deltaR)) (2 ^ n * ε + (2 ^ n - 1) * (4 * o₁ sc)),
        ∀ δ : ℝ, PrimePowerApproximation.UniformStackApproximation sc (boundedStepFamily h η P) s.y lo U δ →
          PrimePowerApproximation.UniformStackApproximation sc (boundedStepFamily h η (dyadicLayers n P)) s'.y lo (U - 30 * n * Real.log sc.T)
            (2 ^ n * δ + (2 ^ n - 1) * (4 * o₁ sc)) := by
    intro n
    induction n with
    | zero =>
      intro _ k hk
      obtain rfl : k = e := by simpa using hk
      rw [dyadicSplit_zero hWithin]
      obtain ⟨s₁, hs₁⟩ := ZetaTheory.SieveParams.towerOutputBound.reindex_expansion_with_dominance (finPowZeroEquiv σ) s
      obtain ⟨s₂, hs₂⟩ := HasLocalProductExpansion.mono (D' := 2 ^ 0 * D + (2 ^ 0 - 1) * (50 * S₁ ^ 6 * Real.log S))
        (R' := 2 ^ 0 * R + (2 ^ 0 - 1) * (5000 * Real.sqrt (2 ^ 0 * Fintype.card σ * z) * Real.log S₁ + deltaR))
        (o' := 2 ^ 0 * o + (2 ^ 0 - 1) * (70 * deltaR)) (ε' := 2 ^ 0 * ε + (2 ^ 0 - 1) * (4 * o₁ sc))
        (by simp) (by simp) (by simp) (by simp) s₁
      refine ⟨s₂, fun δ hδ => ?_⟩
      rw [hs₂]
      exact dominance_mono_upper_error (by simp) (by simp) (hs₁ lo U δ hδ)
    | succ n ih =>
      intro hn k hk
      have hn' : n ≤ h₀ := Nat.le_of_succ_le hn
      obtain ⟨hSfSpec, hsn⟩ := ih hn' (e - 2 * j * n) rfl
      obtain rfl : k = e - 2 * j * n - 2 * j := by rw [hk, Nat.sub_sub, mul_add, mul_one]
      have hmul : 2 * j * n + 2 * j ≤ e := by
        have := (Nat.mul_le_mul_left (2 * j) hn).trans hTwoPowJLeW
        rwa [mul_add, mul_one] at this
      have hpn : (2 : ℝ) ^ n ≤ 2 ^ h₀ := pow_le_pow_right₀ (by norm_num) hn'
      have hOneLeTwoPow : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
      have hOneLeTwoPowHeight : (1 : ℝ) ≤ 2 ^ h₀ := one_le_pow₀ (by norm_num)
      have hSuccLeHeight : ((n + 1 : ℕ) : ℝ) ≤ h₀ := by exact_mod_cast hn
      have hcard : ((Fintype.card (σ × Fin (2 ^ n)) : ℕ) : ℝ) = 2 ^ n * Fintype.card σ := by
        rw [Fintype.card_prod, Fintype.card_fin]; push_cast; ring
      have hLogTermNonneg : 0 ≤ 30 * (n : ℝ) * Real.log sc.T := by positivity
      have hShiftedParams : HasUniformWeightApproximations w sc h η m k₀ k₁ lo (U - 30 * n * Real.log sc.T + 30 * Real.log sc.T) zc :=
        HasUniformWeightApproximations.mono (by linarith) hSup
      have hZcLeLogPow : zc ≤ Real.log ((2 ^ (e - 2 * j * n - 2 * j) : ℕ) : ℝ) := by
        refine hScaleSpec.trans (Real.log_le_log (by positivity) ?_)
        have hle : e - 2 * j * h₀ ≤ e - 2 * j * n - 2 * j := by
          rw [Nat.sub_sub]
          exact Nat.sub_le_sub_left (by have := Nat.mul_le_mul_left (2 * j) hn; rwa [mul_add, mul_one] at this) e
        exact_mod_cast Nat.pow_le_pow_right (by norm_num) hle
      have hExponentLogLeZ : ((e - 2 * j * n : ℕ) : ℝ) * Real.log 2 ≤ z :=
        le_trans (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le e _)
          (Real.log_nonneg (by norm_num))) hModelSpec
      have hTwoPowMulLe : (2 : ℝ) ^ n * ((Fintype.card σ : ℝ) * z) ≤ 2 ^ h₀ * ((Fintype.card σ : ℝ) * z) :=
        mul_le_mul_of_nonneg_right hpn hcz
      have hCardZBound : 2 * ((Fintype.card (σ × Fin (2 ^ n)) : ℕ) : ℝ) * z ≤ sc.T ^ (1 / 1000 : ℝ) := by
        rw [hcard]
        rw [pow_succ] at hHeightAux
        linarith
      have hCardZLe : 2 * ((Fintype.card (σ × Fin (2 ^ n)) : ℕ) : ℝ) * z ≤ S₁ := by
        rw [hcard]
        rw [pow_succ] at hS1
        linarith
      have hSqrtLogLe : 10 ^ 5 * Real.sqrt (((Fintype.card (σ × Fin (2 ^ n)) : ℕ) : ℝ) * z) * Real.log S₁ ≤ S₁ := by
        rw [hcard]
        have h1 := hA n h₀ hn'
        have h2 : 0 ≤ 10 ^ 5 * (Real.sqrt (2 ^ h₀ * Fintype.card σ * z) * Real.log S₁ + 1) := by positivity
        have h3 := mul_le_mul_of_nonneg_right hOneLeTwoPowHeight h2
        linarith
      have hAccumLe : 2 ^ n * R + (2 ^ n - 1) * (5000 * Real.sqrt (2 ^ n * Fintype.card σ * z) * Real.log S₁ + deltaR)
          ≤ S₁ / 8 := by
        have h1 := hA n h₀ hn'
        have h2 := hErrNonneg n
        have h3 : 2 ^ n * (R + 5000 * Real.sqrt (2 ^ h₀ * Fintype.card σ * z) * Real.log S₁ + deltaR) ≤ S₁ / 8 :=
          two_pow_mul_le_of_exponent_le hn' (by positivity) hGoodScale
        have h4 : (2 ^ n - 1) * (5000 * Real.sqrt (2 ^ n * Fintype.card σ * z) * Real.log S₁ + deltaR) ≤
            2 ^ n * (5000 * Real.sqrt (2 ^ h₀ * Fintype.card σ * z) * Real.log S₁ + deltaR) := by
          have := mul_le_mul_of_nonneg_left (add_le_add_right h1 deltaR) (by positivity : (0 : ℝ) ≤ 2 ^ n)
          linarith
        linarith
      have hDAccumLe : 2 ^ n * D + (2 ^ n - 1) * (50 * S₁ ^ 6 * Real.log S) ≤ S / 10 ^ 11 := by
        have h3 : 2 ^ n * (D + 50 * S₁ ^ 6 * Real.log S) ≤ S / 10 ^ 11 := two_pow_mul_le_of_exponent_le hn' (by positivity) hD
        linarith
      have hLogSumLe : ((e - 2 * j * n : ℕ) : ℝ) * Real.log 2 + 60 * Real.log sc.T ≤
          U - 30 * n * Real.log sc.T := by
        have h1 : ((e - 2 * j * n : ℕ) : ℝ) ≤ e := by exact_mod_cast Nat.sub_le e _
        have h2 := mul_le_mul_of_nonneg_right h1 (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2))
        have h3 : (n : ℝ) ≤ h₀ := by exact_mod_cast hn'
        have h4 := mul_le_mul_of_nonneg_right h3 hLogTNonneg
        linarith
      have hLoLeU : lo + (c + 30) * Real.log sc.T ≤ U - 30 * n * Real.log sc.T - 30 * Real.log sc.T := by
        have h4 := mul_le_mul_of_nonneg_right hSuccLeHeight hLogTNonneg
        push_cast at h4
        linarith
      have hShiftedULe : U - 30 * n * Real.log sc.T + 30 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ) := by linarith
      have hTwoJLe2 : 2 * j ≤ e - 2 * j * n := Nat.le_sub_of_add_le (by rw [add_comm]; exact hmul)
      have hCardPos : 1 ≤ Fintype.card (σ × Fin (2 ^ n)) := by
        rw [Fintype.card_prod, Fintype.card_fin]; exact Nat.mul_pos hCardPos6 (Nat.two_pow_pos _)
      obtain ⟨s₁, -, hs₁⟩ := hc (U := U - 30 * n * Real.log sc.T) (e - 2 * j * n) j hT hce hShiftedParams
        (dyadicLayers_withinBounds n hWithin) hZcLeLogPow hExponentLogLeZ hHeightBound hCardZBound hRadius hCardZLe hSqrtLogLe hS hAccumLe hDAccumLe hLogSumLe hLoLeU hUBound11 hCardPos hShiftedULe hj1 hj2 hTwoJLe2 hSfSpec
      obtain ⟨s₂, hs₂⟩ := ZetaTheory.SieveParams.towerOutputBound.reindex_expansion_with_dominance (parityFinEquiv σ n) s₁
      rw [← dyadicSplit_eq_succ P n]
      have hTwiceAccumLe : 2 * (2 ^ n * R + (2 ^ n - 1) * (5000 * Real.sqrt (2 ^ n * Fintype.card σ * z) * Real.log S₁ + deltaR))
          + 5000 * Real.sqrt (((Fintype.card (σ × Fin (2 ^ n)) : ℕ) : ℝ) * z) * Real.log S₁ + deltaR ≤
          2 ^ (n + 1) * R + (2 ^ (n + 1) - 1) *
            (5000 * Real.sqrt (2 ^ (n + 1) * Fintype.card σ * z) * Real.log S₁ + deltaR) := by
        rw [hcard]
        have h1 := hA n (n + 1) (Nat.le_succ n)
        have h2 : (0 : ℝ) ≤ 2 ^ (n + 1) - 1 := by rw [pow_succ]; linarith
        have h3 := mul_le_mul_of_nonneg_left (add_le_add_right h1 deltaR) h2
        rw [pow_succ] at h3 ⊢
        linarith
      obtain ⟨s₃, hs₃⟩ := HasLocalProductExpansion.mono (D' := 2 ^ (n + 1) * D + (2 ^ (n + 1) - 1) * (50 * S₁ ^ 6 * Real.log S))
        (o' := 2 ^ (n + 1) * o + (2 ^ (n + 1) - 1) * (70 * deltaR))
        (ε' := 2 ^ (n + 1) * ε + (2 ^ (n + 1) - 1) * (4 * o₁ sc))
        (le_of_eq (by rw [pow_succ]; ring)) hTwiceAccumLe (le_of_eq (by rw [pow_succ]; ring))
        (le_of_eq (by rw [pow_succ]; ring)) s₂
      refine ⟨s₃, fun δ hδ => ?_⟩
      rw [hs₃]
      exact dominance_mono_upper_error (le_of_eq (by push_cast; ring)) (le_of_eq (by rw [pow_succ]; ring))
        (hs₂ lo _ _ (hs₁ _ (hsn δ hδ)))
  obtain ⟨sf, hSfKey⟩ := key h₀ le_rfl (e - 2 * j * h₀) rfl
  have hOneLeTwoPowHeight : (1 : ℝ) ≤ 2 ^ h₀ := one_le_pow₀ (by norm_num)
  obtain ⟨sg, hsg⟩ := HasLocalProductExpansion.mono
    (D' := 2 ^ h₀ * (D + 50 * S₁ ^ 6 * Real.log S))
    (R' := 2 ^ h₀ * (R + 5000 * Real.sqrt (2 ^ h₀ * Fintype.card σ * z) * Real.log S₁ + deltaR))
    (o' := 2 ^ h₀ * (o + 70 * deltaR)) (ε' := 2 ^ h₀ * (ε + 4 * o₁ sc))
    (by linarith) (by linarith [hErrNonneg h₀]) (by linarith) (by linarith) sf
  refine ⟨sg, fun δ hδ => ?_⟩
  rw [hsg]
  exact dominance_mono_upper_error le_rfl (by linarith) (hSfKey δ hδ)

end ZetaTheory.SieveParams.IntegralDifferentialLift
