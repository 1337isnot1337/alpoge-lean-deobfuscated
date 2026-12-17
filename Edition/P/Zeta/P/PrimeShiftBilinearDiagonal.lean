/- Reading edition
Proves `primeShiftBilinear_diag_eq_corr`: `primeCorrelation sh K₀ Z U F F = primeShiftCorrelation
sh K₀ l F`. No bilinear form or diagonal appears in the statement. The hypotheses are `0 < η'`, `0
≤ l`, `l ≤ U`, and `Real.exp l ≤ Z`. The function `F` satisfies `0 ≤ F τ u`, `F τ u ≤ n`, `F τ u =
0` when `u < 0` or `l ≤ u`, and `IsStepConstant η' (F τ)` for each `τ`. The proof uses only `0 ≤
l`, `l ≤ U`, `Real.exp l ≤ Z`, and the vanishing hypothesis. Warning: `hlLtLog` states `l <
Real.log p` in one place and `0 < Real.log p` in two others.
-/

module

public import P.Zeta.C.ComplementProfileBlocks

@[expose] public section

noncomputable section

open scoped BigOperators

namespace ZetaTheory.PrimeShiftBilinear

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]

theorem primeShiftBilinear_diag_eq_corr (sh : G → ℕ → ℝ) (K₀ : ℕ) {η' l U Z : ℝ} {n : ℕ} (hη : 0 < η') (hl : 0 ≤ l)
    (hlLeU : l ≤ U) (hDataZ : Real.exp l ≤ Z) (F : G → ℝ → ℝ) (hF0 : ∀ τ u, 0 ≤ F τ u) (hFn : ∀ τ u, F τ u ≤ n)
    (hFs : ∀ τ u, u < 0 ∨ l ≤ u → F τ u = 0) (hRegular8 : ∀ τ, IsStepConstant η' (F τ)) :
    primeCorrelation sh K₀ Z U F F = primeShiftCorrelation sh K₀ l F := by
  classical
  have hint : ∀ (s : ℝ) (τ σ : G),
      ∫ u in (0 : ℝ)..U, F τ (u - s) * F σ u * Real.exp (-u) =
        ∫ u in (0 : ℝ)..l, F τ (u - s) * F σ u * Real.exp (-u) := by
    intro s τ σ
    rw [intervalIntegral.integral_of_le (hl.trans hlLeU), intervalIntegral.integral_of_le hl]
    refine MeasureTheory.setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioc
      (Set.Ioc_subset_Ioc_right hlLeU) ?_
    intro x hx
    have hLLtX : l < x := by
      by_contra h
      exact hx.2 ⟨hx.1.1, not_lt.mp h⟩
    rw [hFs σ x (Or.inr hLLtX.le)]
    ring
  have hIntegralZeroOfLeShift : ∀ (s : ℝ) (τ σ : G), l ≤ s →
      ∫ u in (0 : ℝ)..l, F τ (u - s) * F σ u * Real.exp (-u) = 0 := by
    intro s τ σ hs
    have hz : ∀ u : ℝ, F τ (u - s) * F σ u * Real.exp (-u) = 0 := by
      intro u
      rcases lt_or_ge u l with h | h
      · rw [hFs τ (u - s) (Or.inl (by linarith))]
        ring
      · rw [hFs σ u (Or.inr h)]
        ring
    simp [hz]
  obtain ⟨T, hT⟩ : ∃ T : ℕ → ℕ → ℝ, ∀ p j : ℕ, T p j = Real.log p * ∑ c : G, sh c p * ∑ τ : G,
      ∫ u in (0 : ℝ)..l, F τ (u - j * Real.log p) * F (c ^ j * τ) u * Real.exp (-u) :=
    ⟨_, fun _ _ => rfl⟩
  have hTZeroOfLeMulLog : ∀ p j : ℕ, l ≤ j * Real.log p → T p j = 0 := by
    intro p j h
    have hz : ∀ c τ : G, ∫ u in (0 : ℝ)..l,
        F τ (u - j * Real.log p) * F (c ^ j * τ) u * Real.exp (-u) = 0 :=
      fun c τ => hIntegralZeroOfLeShift _ _ _ h
    rw [hT]
    simp [hz]
  have hL : primeCorrelation sh K₀ Z U F F = ∑ p ∈ Finset.Iic ⌊Z⌋₊ with p.Prime ∧ K₀ < p,
      ∑ j ∈ Finset.Icc 1 ⌊Z⌋₊ with ((p : ℝ) ^ j ≤ Z), T p j := by
    unfold primeCorrelation
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hT]
    simp only [hint]
  have hR : primeShiftCorrelation sh K₀ l F = ∑ p ∈ Finset.Iic ⌊Real.exp l⌋₊ with p.Prime ∧ K₀ < p,
      ∑ j ∈ Finset.Icc 1 ⌊l / Real.log p⌋₊, T p j := by
    unfold primeShiftCorrelation
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hT]
  rw [hL, hR]
  have hPrimeLogPos : ∀ p : ℕ, p.Prime → 0 < Real.log p := fun p hp =>
    Real.log_pos (by exact_mod_cast hp.one_lt)
  have hExpPrimesSubset : (Finset.Iic ⌊Real.exp l⌋₊).filter (fun p => p.Prime ∧ K₀ < p) ⊆
      (Finset.Iic ⌊Z⌋₊).filter (fun p => p.Prime ∧ K₀ < p) := by
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_Iic] at hp ⊢
    exact ⟨hp.1.trans (Nat.floor_mono hDataZ), hp.2⟩
  have hSumZeroOutsidePrimeRange : ∀ p ∈ (Finset.Iic ⌊Z⌋₊).filter (fun p => p.Prime ∧ K₀ < p),
      p ∉ (Finset.Iic ⌊Real.exp l⌋₊).filter (fun p => p.Prime ∧ K₀ < p) →
      ∑ j ∈ Finset.Icc 1 ⌊l / Real.log p⌋₊, T p j = 0 := by
    intro p hp hp'
    simp only [Finset.mem_filter, Finset.mem_Iic] at hp hp'
    have hlt : ⌊Real.exp l⌋₊ < p := by
      by_contra h
      exact hp' ⟨not_lt.mp h, hp.2⟩
    have hExpLLtP : Real.exp l < p := (Nat.floor_lt (Real.exp_pos l).le).mp hlt
    have hlLtLog : l < Real.log p := (Real.lt_log_iff_exp_lt (by linarith [Real.exp_pos l])).mpr hExpLLtP
    refine Finset.sum_eq_zero fun j hj => hTZeroOfLeMulLog p j ?_
    have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast (Finset.mem_Icc.mp hj).1
    nlinarith [hPrimeLogPos p hp.2.1]
  have hExponentRangeSubset : ∀ p ∈ (Finset.Iic ⌊Z⌋₊).filter (fun p => p.Prime ∧ K₀ < p),
      Finset.Icc 1 ⌊l / Real.log p⌋₊ ⊆ (Finset.Icc 1 ⌊Z⌋₊).filter (fun j => (p : ℝ) ^ j ≤ Z) := by
    intro p hp j hj
    simp only [Finset.mem_filter, Finset.mem_Iic] at hp
    have hpr := hp.2.1
    have hlLtLog := hPrimeLogPos p hpr
    rw [Finset.mem_Icc] at hj
    have hjl : (j : ℝ) ≤ l / Real.log p :=
      (Nat.cast_le.mpr hj.2).trans (Nat.floor_le (div_nonneg hl hlLtLog.le))
    have hJMulLogPLeL : (j : ℝ) * Real.log p ≤ l := (le_div_iff₀ hlLtLog).mp hjl
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hpr.pos
    have hPPowEqExp : (p : ℝ) ^ j = Real.exp (j * Real.log p) := by
      rw [← Real.log_pow, Real.exp_log (pow_pos hp0 j)]
    have hPPowLeZ : (p : ℝ) ^ j ≤ Z := by
      rw [hPPowEqExp]
      exact (Real.exp_le_exp.mpr hJMulLogPLeL).trans hDataZ
    have hJLePPow : j ≤ p ^ j := (Nat.lt_pow_self hpr.one_lt).le
    have hJLeZ : (j : ℝ) ≤ Z := by
      have : (j : ℝ) ≤ (p : ℝ) ^ j := by exact_mod_cast hJLePPow
      linarith
    simp only [Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨hj.1, Nat.le_floor hJLeZ⟩, hPPowLeZ⟩
  have hTermZeroOutsideExponentRange : ∀ p ∈ (Finset.Iic ⌊Z⌋₊).filter (fun p => p.Prime ∧ K₀ < p),
      ∀ j ∈ (Finset.Icc 1 ⌊Z⌋₊).filter (fun j => (p : ℝ) ^ j ≤ Z),
      j ∉ Finset.Icc 1 ⌊l / Real.log p⌋₊ → T p j = 0 := by
    intro p hp j hj hj'
    simp only [Finset.mem_filter, Finset.mem_Iic] at hp
    have hlLtLog := hPrimeLogPos p hp.2.1
    simp only [Finset.mem_filter, Finset.mem_Icc] at hj hj'
    have hlt : ⌊l / Real.log p⌋₊ < j := by
      by_contra h
      exact hj' ⟨hj.1.1, not_lt.mp h⟩
    have h1 : l / Real.log p < j := (Nat.floor_lt (div_nonneg hl hlLtLog.le)).mp hlt
    exact hTZeroOfLeMulLog p j ((div_lt_iff₀ hlLtLog).mp h1).le
  calc _ = ∑ p ∈ (Finset.Iic ⌊Z⌋₊).filter (fun p => p.Prime ∧ K₀ < p),
        ∑ j ∈ Finset.Icc 1 ⌊l / Real.log p⌋₊, T p j :=
        Finset.sum_congr rfl fun p hp => (Finset.sum_subset (hExponentRangeSubset p hp) (hTermZeroOutsideExponentRange p hp)).symm
    _ = _ := (Finset.sum_subset hExpPrimesSubset hSumZeroOutsidePrimeRange).symm

end ZetaTheory.PrimeShiftBilinear
