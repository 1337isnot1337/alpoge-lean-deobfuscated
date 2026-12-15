/- Reading edition
Packages the numerical constraints on cut parameters and shows that suitable constants
exist so that every sufficiently large x satisfies them with the dyadic depth parameter.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import P.Zeta.C.CutParameterPowerBounds
public import P.Zeta.L.LogarithmicBudgetBounds

@[expose] public section

noncomputable section

namespace ZetaTheory.GridApproximation.ParameterSelection

structure GridParameterBounds (A a aQ c₀ : ℝ) (c cutBoxAtSix repeatCount : ℕ) (B C heightBound13 : ℝ) (d D g : ℕ) (x : ℝ) : Prop where
  two : 2 ≤ x
  hundred_le_S : 100 ≤ x ^ c₀
  card : ∀ n K : ℕ, 1 ≤ n → (n : ℝ) ≤ x ^ (0.9 : ℝ) → 1 ≤ K → (K : ℝ) ≤ x ^ aQ →
    ((K * (50 * n + 1) * 2 ^ g * d : ℕ) : ℝ) * 2 ^ (g + 1) ≤ x ^ c₀
  baseBound8 : (2 : ℝ) ^ g ≤ (x ^ c₀) ^ ((1 : ℝ) / 4)
  eta_le : x ^ (-(2 * A + 8)) ≤ 1 / (2 : ℝ) ^ g
  eta_upper : x ^ (-(2 * A + 8)) ≤ 1 / 50
  scale_lower : x ^ aQ ≤ (x ^ c₀) ^ 7
  sqrt_upper : Real.sqrt (x ^ aQ) ≤ x ^ (100 * c₀)
  eventually_sizeParams_of_large_radius : (D : ℝ) * x ^ 3 ≤ x ^ c₀
  regularity_bound : Real.log x ≤ x ^ c₀
  hCLeX3 : C ≤ x
  rpow_bound : 50 * x ^ (0.9 : ℝ) + 1 ≤ x
  schemeTensor : x ^ a + 1 ≤ x ^ c
  hCubeLePow : x ^ 3 ≤ x ^ c
  mod : ∀ n : ℕ, 1 ≤ n → (n : ℝ) ≤ x ^ (0.9 : ℝ) → ∀ lq : ℝ, lq ≤ 2 * x ^ 2 →
    lq + (2 * (g : ℝ) * Real.log (⌈(x ^ c₀) ^ 20⌉₊ : ℝ) +
        2 * Real.log (⌈max heightBound13 4 ^ (50 * n) * (x ^ c₀) ^ 30⌉₊ : ℝ)) ≤ x ^ 3 ∧
      2 * (g : ℝ) * Real.log (⌈(x ^ c₀) ^ 20⌉₊ : ℝ) +
          2 * Real.log (⌈max heightBound13 4 ^ (50 * n) * (x ^ c₀) ^ 30⌉₊ : ℝ) ≤
        (100 * Real.log (max heightBound13 4) + 1) * n + Real.log x ^ 3
  hundred_le_lam : ∀ logSize2 : ℝ, logSize2 ≤ B * Real.log x → ∀ k : ℕ, (k : ℝ) ≤ x + 1 →
    k * logSize2 + 80 * c₀ * Real.log x ≤ x ^ 2
  log_height_bound : ∀ logHeight4 : ℝ, logHeight4 ≤ B * Real.log x → 2 * logHeight4 + 100 * c₀ * Real.log x ≤ x ^ c₀
  spanningFamily : ∀ logSize2 logHeight4 logSecond : ℝ, logSize2 ≤ B * Real.log x → logHeight4 ≤ B * Real.log x → logSecond ≤ B * Real.log x →
    ∀ k : ℕ, (k : ℝ) ≤ x + 1 → k * logSize2 + repeatCount * (logHeight4 + (cutBoxAtSix + 1) * logSecond) ≤ x ^ 2

theorem exists_eventually_grid_parameter_bounds (A a aQ baseBound3 C heightBound13 : ℝ) (d D : ℕ) (hA : 0 ≤ A) (hHeightNonneg17 : 0 ≤ heightBound13) :
    ∃ c₀ : ℝ, baseBound3 ≤ c₀ ∧ 0 < c₀ ∧ ∀ cutBoxAtSix repeatCount : ℕ, ∃ c : ℕ, cutBoxAtSix ≤ c ∧ (cutBoxAtSix + 1) * repeatCount ≤ c ∧
      20 * (cutBoxAtSix + 2) ≤ c ∧ 50 * c₀ ≤ c ∧ 1000 * (⌈100 * c₀⌉₊ + 2) ≤ c ∧
      ∀ B : ℝ, ∃ x₁ : ℝ, ∀ x : ℝ, x₁ ≤ x →
        GridParameterBounds A a aQ c₀ c cutBoxAtSix repeatCount B C heightBound13 d D (⌈(2 * A + 7) * Real.logb 2 x⌉₊ + 10) x := by
  open Filter Real ZetaTheory.GridApproximation.ParameterSelection.EventualAsymptotics ZetaTheory.GridApproximation.ParameterSelection.CutParameterBounds2
    ZetaTheory.GridApproximation.ParameterSelection.LogBudgetBounds in
  obtain ⟨c₀, hc₀⟩ : ∃ c₀ : ℝ, c₀ = max baseBound3 0 + 8 * A + 40 + |aQ| := ⟨_, rfl⟩
  have hm := le_max_right baseBound3 0
  have hm' := le_max_left baseBound3 0
  have hAbsAQNonneg := abs_nonneg aQ
  have haQLeAbs := le_abs_self aQ
  have hEightAPlusLeC0 : 8 * A + 40 ≤ c₀ := by linarith
  have hAbsAQPlusLeC0 : |aQ| + 40 ≤ c₀ := by linarith
  have hc0 : 0 < c₀ := by linarith
  refine ⟨c₀, by linarith, hc0, fun cutBoxAtSix repeatCount => ?_⟩
  obtain ⟨c, hc⟩ : ∃ c : ℕ, c = cutBoxAtSix + (cutBoxAtSix + 1) * repeatCount + 20 * (cutBoxAtSix + 2) + ⌈50 * c₀⌉₊ +
      1000 * (⌈100 * c₀⌉₊ + 2) + ⌈|a|⌉₊ + 3 := ⟨_, rfl⟩
  have hFiftyC0LeC : 50 * c₀ ≤ (c : ℝ) := by
    have h1 := Nat.le_ceil (50 * c₀)
    have h2 : ((⌈50 * c₀⌉₊ : ℕ) : ℝ) ≤ (c : ℝ) := by exact_mod_cast (by omega : ⌈50 * c₀⌉₊ ≤ c)
    linarith
  have hAbsAPlusLeC : |a| + 3 ≤ (c : ℝ) := by
    have h1 := Nat.le_ceil |a|
    have h2 : ((⌈|a|⌉₊ + 3 : ℕ) : ℝ) ≤ (c : ℝ) := by exact_mod_cast (by omega : ⌈|a|⌉₊ + 3 ≤ c)
    push_cast at h2
    linarith
  refine ⟨c, by omega, by omega, by omega, hFiftyC0LeC, by omega, fun B => ?_⟩
  have hEventually : ∀ᶠ x : ℝ in atTop,
      GridParameterBounds A a aQ c₀ c cutBoxAtSix repeatCount B C heightBound13 d D (⌈(2 * A + 7) * Real.logb 2 x⌉₊ + 10) x := by
    filter_upwards [eventually_ge_atTop (2 ^ 11 : ℝ), eventually_ge_atTop C,
      eventually_ge_atTop (100 * Real.log (max heightBound13 4) + 4),
      eventually_le_rpow 100 c₀ hc0, eventually_le_rpow (D : ℝ) (c₀ - 3) (by linarith),
      eventually_le_rpow (2 ^ 23 * 51 * d : ℝ) (c₀ - (aQ + 0.9 + (2 * A + 7) + (2 * A + 7)))
        (by norm_num; linarith),
      eventually_le_rpow 51 0.1 (by norm_num),
      eventually_mul_log_le_rpow2 1 c₀ hc0,
      eventually_mul_log_le_rpow2 (2 * |B| + 100 * c₀) c₀ hc0,
      eventually_mul_log_le_rpow2 (4 * |B|) 1 one_pos,
      eventually_mul_log_le_rpow2 (160 * c₀) 1 one_pos,
      eventually_mul_log_le_rpow2 (2 * ((repeatCount : ℝ) * ((cutBoxAtSix : ℝ) + 2)) * |B|) 1 one_pos,
      eventually_quadratic_log_le_cube (40 * ((2 * A + 7) / Real.log 2) * c₀)
        (2 * ((2 * A + 7) / Real.log 2) * Real.log 2 + 500 * c₀) (24 * Real.log 2),
      eventually_mul_log_pow_le 1 3] with x hx hxC hXLower3 hDimBound6 hD hcard hPowNonneg hLogBound41 hLogLePow3 hXLarge4 hSquareAux2 hIndexJ hQuadraticForm hLogCubeLe2
    have hx1 : (1 : ℝ) ≤ x := le_trans (by norm_num) hx
    have hx2 : (2 : ℝ) ≤ x := le_trans (by norm_num) hx
    rw [rpow_one] at hXLarge4 hSquareAux2 hIndexJ
    exact {
      two := hx2
      hundred_le_S := hDimBound6
      card := fun n K hn1 hn _ hK => dyadic_card_mul_le_rpow A aQ c₀ x d n K hA hx1 hn1 hn hK hcard
      baseBound8 := two_pow_depth_le_fourth_root A c₀ x hA hEightAPlusLeC0 hx
      eta_le := neg_rpow_le_inv_two_pow_depth A x hA hx
      eta_upper := neg_rpow_le_one_fiftieth A x hA hx
      scale_lower := rpow_le_pow_seven aQ c₀ x hAbsAQPlusLeC0 hx1
      sqrt_upper := sqrt_rpow_le aQ c₀ x hAbsAQPlusLeC0 hx1
      eventually_sizeParams_of_large_radius := mul_cube_le_rpow c₀ x D hx1 hD
      regularity_bound := by linarith
      hCLeX3 := hxC
      rpow_bound := fifty_rpow_add_one_le x hx1 hPowNonneg
      schemeTensor := rpow_add_one_le_pow a x c hx2 hAbsAPlusLeC
      hCubeLePow := pow_le_pow_right₀ hx1 (by omega)
      mod := fun n hn1 hn lq hlq => log_budget_bounds A c₀ heightBound13 x lq n hA hc0.le hx1 hn1 hn hlq hQuadraticForm hLogCubeLe2 hXLower3
      hundred_le_lam := fun logSize2 hLogSizeLe k hk => mul_add_log_le_sq B c₀ x logSize2 k hx2 hLogSizeLe hk hXLarge4 hSquareAux2
      log_height_bound := fun logHeight4 hlh => two_log_height_le_rpow B c₀ x logHeight4 hx1 hlh hLogLePow3
      spanningFamily := fun logSize2 logHeight4 logSecond hLogSizeLe hlh hCond k hk =>
        linear_log_combo_le_sq B x logSize2 logHeight4 logSecond cutBoxAtSix repeatCount k hx2 hLogSizeLe hlh hCond hk hXLarge4 hIndexJ }
  obtain ⟨x₁, hx₁⟩ := Filter.eventually_atTop.mp hEventually
  exact ⟨x₁, hx₁⟩

end ZetaTheory.GridApproximation.ParameterSelection
