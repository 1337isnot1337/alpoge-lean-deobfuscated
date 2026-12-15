/- Reading edition
Shows that any two supply families attached to the same iterated tiered profile are
controlled approximations of each other with error 2/T.
-/

module

public import P.Zeta.T.TieredProfileProperties
public import P.Zeta.A.ApproximantSupply
public import P.Zeta.R.RegularFamilyUniqueness

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.BlockIndex3.Supply.SupplyStepAssembly

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.ProjectiveLineShells ZetaTheory.Filter

theorem supply_controlled_of_same_profile {w : ZeroEstimates.Setup2} {sc : InfiniteDepthScaling} {g : ExtendedGridPoint} {i₀ kl logTwoSteps m Q : ℕ} [NeZero Q] (hT : PrimePowerApproximation.isAdmissible2 sc)
    (hBalance6 : sc.T ^ (1 / 2000 : ℝ) + 21 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ)) (hmn : m ≤ sc.n)
    (hK : i₀ + logTwoSteps ≤ g.K) (hQCondition2 : IsGoodModulus w sc g i₀ kl logTwoSteps m Q) (hQ : Real.log Q ≤ sc.T ^ (1 / 2000 : ℝ)) (d row : ℕ)
    {a a' : ℕ → ℝ → ℝ≥0} (ha : a = iteratedTierProfile g i₀ kl logTwoSteps m d row) (haEq2 : a' = a) (z : CellStableFamily w sc Q a)
    (z' : CellStableFamily w sc Q a') : TransferCertificate.ControlledApprox z.toStructuralData z'.toStructuralData (2 / sc.T) := by
  subst haEq2
  subst ha
  have hTwoLeT : (2 : ℝ) ≤ sc.T :=
    le_trans (le_trans (by norm_num) (le_self_pow₀ (by norm_num : (1 : ℝ) ≤ 10) (by norm_num : (5000 : ℕ) ≠ 0)))
      hT.1
  have hTPos : 0 < sc.T := by linarith
  have hLogTwoPos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set s : ℝ := sc.T ^ (1 / 2000 : ℝ) with hsEq
  have hs0 : 0 ≤ s := Real.rpow_nonneg hTPos.le _
  obtain ⟨A, hA⟩ : ∃ A : ℕ, A = ⌈s / Real.log 2⌉₊ := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : ℕ, B = ⌈sc.T⌉₊ := ⟨_, rfl⟩
  have hSLeALogTwo : s ≤ (A : ℝ) * Real.log 2 := by
    have h := Nat.le_ceil (s / Real.log 2)
    rw [← hA] at h
    exact (div_le_iff₀ hLogTwoPos).1 h
  have hALogTwoLe : (A : ℝ) * Real.log 2 ≤ s + Real.log 2 := by
    have h := Nat.ceil_lt_add_one (div_nonneg hs0 hLogTwoPos.le)
    rw [← hA] at h
    have h2 := mul_le_mul_of_nonneg_right h.le hLogTwoPos.le
    rwa [add_mul, div_mul_cancel₀ _ hLogTwoPos.ne', one_mul] at h2
  have hTLeB : sc.T ≤ (B : ℝ) := hB ▸ Nat.le_ceil _
  have hBLeTwoT : (B : ℝ) ≤ 2 * sc.T := by
    have h := Nat.ceil_lt_add_one hTPos.le
    rw [← hB] at h
    linarith
  have hB0 : (0 : ℝ) < B := by linarith
  have hLogBNonneg : 0 ≤ Real.log B := Real.log_nonneg (by linarith)
  have hLogBUpper : Real.log B ≤ Real.log 2 + Real.log sc.T := by
    rw [← Real.log_mul (by norm_num) hTPos.ne']
    exact Real.log_le_log hB0 hBLeTwoT
  have hLogTwoLeLogT : Real.log 2 ≤ Real.log sc.T := Real.log_le_log (by norm_num) hTwoLeT
  obtain ⟨powProd, hPowProdEq⟩ : ∃ powProd : ℕ, powProd = 2 ^ A * B ^ 10 := ⟨_, rfl⟩
  have hBPos : 0 < B := by exact_mod_cast hB0
  have hValPos : 0 < powProd := by rw [hPowProdEq]; positivity
  haveI : NeZero powProd := ⟨hValPos.ne'⟩
  have hQCastEq : (powProd : ℝ) = 2 ^ A * (B : ℝ) ^ 10 := by rw [hPowProdEq]; push_cast; ring
  have hLogEq : Real.log powProd = A * Real.log 2 + 10 * Real.log B := by
    rw [hQCastEq, Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    push_cast
    ring
  have hlo : s ≤ Real.log powProd := by rw [hLogEq]; linarith
  have hhi : Real.log powProd ≤ sc.T ^ (1 / 1000 : ℝ) := by rw [hLogEq]; linarith
  have hQTPowLe : (Q : ℝ) * sc.T ^ 10 ≤ powProd := by
    have hQPos : (0 : ℝ) < Q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne Q)
    have h1 : (Q : ℝ) ≤ 2 ^ A := by
      calc (Q : ℝ) = Real.exp (Real.log Q) := (Real.exp_log hQPos).symm
        _ ≤ Real.exp (A * Real.log 2) := Real.exp_le_exp.2 (hQ.trans hSLeALogTwo)
        _ = 2 ^ A := by rw [← Real.log_pow, Real.exp_log (by positivity)]
    have h2 : sc.T ^ 10 ≤ (B : ℝ) ^ 10 := pow_le_pow_left₀ hTPos.le hTLeB 10
    rw [hQCastEq]
    exact mul_le_mul h1 h2 (by positivity) (by positivity)
  obtain ⟨hst, hRowSpec, hle⟩ :=
    iteratedTier_admissible (g := g) (i₀ := i₀) (kl := kl) (logTwoSteps := logTwoSteps) (m := m) hK (n := m) le_rfl d row
  have hZeroOrOne : ∀ j μ, rowWindow g i₀ kl logTwoSteps m row j μ = 0 ∨ rowWindow g i₀ kl logTwoSteps m row j μ = 1 :=
    (rowWindow_admissible (g := g) (i₀ := i₀) (kl := kl) (logTwoSteps := logTwoSteps) hK (n := m) (k := m) (row := row) le_rfl).2.2
  have hLeOne : ∀ j μ, iteratedTierProfile g i₀ kl logTwoSteps m d row j μ ≤ 1 := fun j μ =>
    (hle j μ).trans (by rcases hZeroOrOne j μ with h | h <;> simp [h])
  have hsupp : ∀ j μ, iteratedTierProfile g i₀ kl logTwoSteps m d row j μ ≠ 0 →
      ∃ i ∈ Finset.Ico (i₀ - kl) (i₀ + logTwoSteps), μ ∈ g.schemeTensor i := by
    intro j μ h0
    have hs : rowWindow g i₀ kl logTwoSteps m row j μ ≠ 0 := fun h =>
      h0 (le_antisymm ((hle j μ).trans h.le) (by positivity))
    simp only [rowWindow] at hs
    obtain ⟨i, hi, hTermNeZero⟩ := Finset.exists_ne_zero_of_sum_ne_zero hs
    refine ⟨i, hi, ?_⟩
    by_contra hμ
    split_ifs at hTermNeZero with hc
    · exact hTermNeZero (Set.indicator_apply_eq_zero.2 fun h => absurd h hμ)
    · exact hTermNeZero rfl
  obtain ⟨J⟩ := (hQCondition2 _ hst hRowSpec hLeOne hsupp).1 powProd hlo hhi
  exact ZetaTheory.PrimePowerApproximation.regular_families_close hQTPowLe hhi J z z'

end ZetaTheory.BlockIndex3.Supply.SupplyStepAssembly
