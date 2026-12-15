/- Reading edition
Represents bounded grid step functions supported in [0,l) by finitely many jumps and
evaluates their exponentially weighted integrals when the jumps sum to zero.
-/

module

public import P.Zeta.C.ChebotarevStylePrimeSums
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

@[expose] public section

noncomputable section

open scoped BigOperators

namespace ZetaTheory.PrimeShiftBilinear.StepJumps

theorem exists_jump_sum_of_grid_step {η' l : ℝ} {n J : ℕ} (hη : 0 < η') (hl : 0 ≤ l) {f : ℝ → ℝ} (hFNonneg4 : ∀ u, 0 ≤ f u)
    (hFUpper : ∀ u, f u ≤ n) (hSizeS2 : ∀ u, u < 0 ∨ l ≤ u → f u = 0) (hst : IsStepConstant η' f)
    (hIndexJ : jumpCount η' f (-1) (⌈l / η'⌉ + 1) ≤ J) :
    ∃ (K : Finset ℝ) (Δ : ℝ → ℝ), K.card ≤ J ∧ (∀ t ∈ K, 0 ≤ t ∧ t ≤ l ∧ |Δ t| ≤ n) ∧
      ∀ x, f x = ∑ t ∈ K, if t ≤ x then Δ t else 0 := by
  classical
  obtain ⟨nSteps, hnStepsEq⟩ : ∃ nSteps : ℕ, nSteps = ⌈l / η'⌉₊ := ⟨_, rfl⟩
  obtain ⟨I, hI⟩ : ∃ I : Finset ℕ, I = (Finset.range (nSteps + 1)).filter
      (fun i : ℕ => f ((i : ℝ) * η') ≠ f ((i : ℝ) * η' - η')) := ⟨_, rfl⟩
  have hmem : ∀ i, i ∈ I ↔ i < nSteps + 1 ∧ f ((i : ℝ) * η') ≠ f ((i : ℝ) * η' - η') := by
    intro i
    rw [hI, Finset.mem_filter, Finset.mem_range]
  have hEtaNeZero : η' ≠ 0 := hη.ne'
  have hneg : f (-η') = 0 := hSizeS2 _ (Or.inl (neg_neg_of_pos hη))
  have hle : ∀ i ∈ I, (i : ℝ) * η' ≤ l := by
    intro i hi
    have hNonzero := ((hmem i).mp hi).2
    by_contra hlt
    push_neg at hlt
    have h1 : f ((i : ℝ) * η') = 0 := hSizeS2 _ (Or.inr hlt.le)
    by_cases h2 : l ≤ (i : ℝ) * η' - η'
    · exact hNonzero (by rw [h1, hSizeS2 _ (Or.inr h2)])
    · push_neg at h2
      have hfl : ⌊l / η'⌋ = (i : ℤ) - 1 := by
        rw [Int.floor_eq_iff]
        push_cast
        constructor
        · rw [le_div_iff₀ hη]
          linarith
        · rw [div_lt_iff₀ hη]
          linarith
      have h3 := hst l
      rw [hfl, hSizeS2 l (Or.inr le_rfl)] at h3
      push_cast at h3
      apply hNonzero
      rw [h1, show (i : ℝ) * η' - η' = η' * ((i : ℝ) - 1) by ring, ← h3]
  refine ⟨I.image fun i : ℕ => (i : ℝ) * η', fun t => f t - f (t - η'), ?_, ?_, ?_⟩
  ·
    refine Finset.card_image_le.trans (le_trans ?_ hIndexJ)
    unfold jumpCount
    refine Finset.card_le_card_of_injOn (fun i : ℕ => (i : ℤ) - 1) ?_ ?_
    · intro i hi
      have hi' : i ∈ I := Finset.mem_coe.mp hi
      have hiLe := hle i hi'
      have hNonzero := ((hmem i).mp hi').2
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_Ico]
      beta_reduce
      have h1 : (i : ℝ) ≤ l / η' := by
        rw [le_div_iff₀ hη]
        exact hiLe
      have h2 : ((i : ℤ) : ℝ) ≤ (⌈l / η'⌉ : ℝ) := by
        push_cast
        exact h1.trans (Int.le_ceil _)
      have h3 : (i : ℤ) ≤ ⌈l / η'⌉ := by exact_mod_cast h2
      refine ⟨⟨by omega, by omega⟩, ?_⟩
      push_cast
      intro heq
      apply hNonzero
      rw [show ((i : ℝ) - 1) * η' = (i : ℝ) * η' - η' by ring,
        show ((i : ℝ) - 1 + 1) * η' = (i : ℝ) * η' by ring] at heq
      exact heq.symm
    · intro i _ j _ h
      simp only at h
      omega
  ·
    intro t ht
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ht
    refine ⟨mul_nonneg (Nat.cast_nonneg i) hη.le, hle i hi, ?_⟩
    show |f ((i : ℝ) * η') - f ((i : ℝ) * η' - η')| ≤ n
    have := hFNonneg4 ((i : ℝ) * η')
    have := hFUpper ((i : ℝ) * η')
    have := hFNonneg4 ((i : ℝ) * η' - η')
    have := hFUpper ((i : ℝ) * η' - η')
    rw [abs_le]
    constructor <;> linarith
  ·
    intro x
    have hSumOverIEq : ∑ i ∈ I, (if (i : ℝ) * η' ≤ x then f ((i : ℝ) * η') - f ((i : ℝ) * η' - η') else 0) =
        ∑ i ∈ Finset.range (nSteps + 1),
          (if (i : ℝ) * η' ≤ x then f ((i : ℝ) * η') - f ((i : ℝ) * η' - η') else 0) := by
      rw [hI]
      refine Finset.sum_filter_of_ne fun i _ h => ?_
      intro heq
      apply h
      rw [heq, sub_self, ite_self]
    have hfEqSum : f x = ∑ i ∈ Finset.range (nSteps + 1),
        (if (i : ℝ) * η' ≤ x then f ((i : ℝ) * η') - f ((i : ℝ) * η' - η') else 0) := by
      by_cases hx : x < 0
      · rw [hSizeS2 x (Or.inl hx)]
        symm
        refine Finset.sum_eq_zero fun i _ => ?_
        rw [if_neg (not_le.mpr (hx.trans_le (mul_nonneg (Nat.cast_nonneg i) hη.le)))]
      · push_neg at hx
        have hxDivEtaNonneg : 0 ≤ x / η' := div_nonneg hx hη.le
        obtain ⟨m, hm⟩ : ∃ m : ℕ, m = ⌊x / η'⌋₊ := ⟨_, rfl⟩
        obtain ⟨k, hk⟩ : ∃ k : ℕ, k = min nSteps m := ⟨_, rfl⟩
        have hiff : ∀ i : ℕ, (i : ℝ) * η' ≤ x ↔ i ≤ m := by
          intro i
          rw [hm, Nat.le_floor_iff hxDivEtaNonneg, le_div_iff₀ hη]
        have hFilterRangeEq : (Finset.range (nSteps + 1)).filter (fun i : ℕ => (i : ℝ) * η' ≤ x) =
            Finset.range (k + 1) := by
          ext i
          rw [Finset.mem_filter, Finset.mem_range, Finset.mem_range, hiff]
          omega
        rw [← Finset.sum_filter, hFilterRangeEq]
        have hD : ∀ i : ℕ, f ((i : ℝ) * η') - f ((i : ℝ) * η' - η') =
            f (((i + 1 : ℕ) : ℝ) * η' - η') - f ((i : ℝ) * η' - η') := by
          intro i
          rw [show ((i + 1 : ℕ) : ℝ) * η' - η' = (i : ℝ) * η' by push_cast; ring]
        rw [Finset.sum_congr rfl fun i _ => hD i,
          Finset.sum_range_sub (fun i : ℕ => f ((i : ℝ) * η' - η')) (k + 1)]
        rw [show ((k + 1 : ℕ) : ℝ) * η' - η' = (k : ℝ) * η' by push_cast; ring,
          show ((0 : ℕ) : ℝ) * η' - η' = -η' by push_cast; ring, hneg, sub_zero]
        by_cases hmN : m ≤ nSteps
        · have hkEqM : k = m := by omega
          rw [hkEqM, hst x, ← Int.natCast_floor_eq_floor hxDivEtaNonneg, ← hm]
          push_cast
          rw [mul_comm]
        · have hkEqNSteps : k = nSteps := by omega
          have hlLeStepsEta : l ≤ (nSteps : ℝ) * η' := by
            rw [← div_le_iff₀ hη, hnStepsEq]
            exact Nat.le_ceil _
          have hm1 : (m : ℝ) * η' ≤         x := (hiff m).mpr le_rfl
          have hStepsSuccEtaLe : ((nSteps + 1 : ℕ) : ℝ) * η' ≤ (m : ℝ) * η' :=
            mul_le_mul_of_nonneg_right      (by exact_mod_cast (by omega : nSteps + 1 ≤ m)) hη.le
          push_cast at hStepsSuccEtaLe
          rw [hkEqNSteps, hSizeS2 x (Or.inr (by linarith)), hSizeS2 _ (Or.inr hlLeStepsEta)]
    rw [Finset.sum_image fun i _ j _ h => by exact_mod_cast mul_right_cancel₀ hEtaNeZero h]
    exact hfEqSum.trans hSumOverIEq.symm

theorem intervalIntegrable_jump_mul_exp_neg (t D a b : ℝ) :
    IntervalIntegrable (fun x => (if t ≤ x then D else 0) * Real.exp (-x)) MeasureTheory.volume a b := by
  have hIndicatorExpEq : (fun x : ℝ => (if t ≤ x then D else 0) * Real.exp (-x)) =
      Set.indicator (Set.Ici t) (fun x => D * Real.exp (-x)) := by
    funext x
    by_cases h : t ≤ x <;> simp [Set.indicator_apply, h]
  rw [hIndicatorExpEq, intervalIntegrable_iff]
  have hc : Continuous fun x : ℝ => D * Real.exp (-x) := by fun_prop
  exact (intervalIntegrable_iff.mp (hc.intervalIntegrable a b)).indicator measurableSet_Ici

theorem integral_jump_mul_exp_neg {l t D : ℝ} (hTNonneg5 : 0 ≤ t) (hTLeL2 : t ≤ l) :
    ∫ x in (0 : ℝ)..l, (if t ≤ x then D else 0) * Real.exp (-x) =
      D * (Real.exp (-t) - Real.exp (-l)) := by
  rw [← intervalIntegral.integral_add_adjacent_intervals (intervalIntegrable_jump_mul_exp_neg t D 0 t)
    (intervalIntegrable_jump_mul_exp_neg t D t l)]
  have h1 : ∫ x in (0 : ℝ)..t, (if t ≤ x then D else 0) * Real.exp (-x) = 0 := by
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hTNonneg5 (f := fun _ => (0 : ℝ))
      continuousOn_const (fun x hx => by
        have hxt : ¬ t ≤ x := not_le.mpr hx.2
        simpa [hxt] using hasDerivAt_const x (0 : ℝ)) (intervalIntegrable_jump_mul_exp_neg t D 0 t)
    simpa using h
  have hd : ∀ x, HasDerivAt (fun x => -D * Real.exp (-x)) (D * Real.exp (-x)) x := by
    intro x
    exact (((Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_neg x)).const_mul (-D)).congr_deriv
      (by ring)
  have h2 : ∫ x in t..l, (if t ≤ x then D else 0) * Real.exp (-x) =
      D * (Real.exp (-t) - Real.exp (-l)) := by
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hTLeL2
      (f := fun x => -D * Real.exp (-x)) (by fun_prop) (fun x hx => by
        have hxt : t ≤ x := hx.1.le
        simpa [hxt] using hd x) (intervalIntegrable_jump_mul_exp_neg t D t l)
    rw [h]
    ring
  rw [h1, h2, zero_add]

theorem integral_jump_sum_mul_exp_neg {l : ℝ} (hl : 0 ≤ l) {K : Finset ℝ} {Δ : ℝ → ℝ} (hK : ∀ t ∈ K, 0 ≤ t ∧ t ≤ l)
    (h0 : ∑ t ∈ K, Δ t = 0) :
    ∫ x in (0 : ℝ)..l, (∑ t ∈ K, if t ≤ x then Δ t else 0) * Real.exp (-x) =
      ∑ t ∈ K, Δ t * Real.exp (-t) := by
  simp_rw [Finset.sum_mul]
  rw [intervalIntegral.integral_finsetSum fun t _ => intervalIntegrable_jump_mul_exp_neg t (Δ t) 0 l,
    Finset.sum_congr rfl fun t ht => integral_jump_mul_exp_neg (hK t ht).1 (hK t ht).2]
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, h0, zero_mul, sub_zero]

end ZetaTheory.PrimeShiftBilinear.StepJumps
