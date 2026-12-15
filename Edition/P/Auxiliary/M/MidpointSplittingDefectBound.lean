/- Reading edition
Bounds the negated adjusted defect of a grid-bounded filtration by norm and logarithmic
terms via an optimized scale inequality, then concludes the bound holds eventually for
large constants.
-/

module
public import P.Auxiliary.A.AdjustedDegreeDefectEstimates
import P.Auxiliary.T.TwistedEnergyUnderRenamingAction

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
open MetricCone CompleteCATZeroSpace
namespace MidpointSplitting

variable {A : ArithmeticModel} (d : DegreeTheory A) (ν : A.LocalPointData) {B : ℕ} (c : Nat.Primes →
    Fin B) {a : ℝ} {y : A.M.F}

end MidpointSplitting

namespace DegreeTheory
variable {A : ArithmeticModel} (d : DegreeTheory A)

section Helpers
variable (ν : A.LocalPointData) {B : ℕ} (c : Nat.Primes → Fin B) {a : ℝ} {y : A.M.F}

private theorem scale_balance_inequality {B β a ϱ ε t Λ : ℝ} (hβ : 1 ≤ β) (hB : β ^ 4 = B ^ 3) (ha : 0 < a)
    (hGammaLe10 : 0 < ϱ) (hε : 0 ≤ ε) (hΛ : Λ = 2 * β * a / ϱ) (ht : t ^ 2 ≤ B * (2 * a / Λ + 8 * √(ε /
             Λ)) ^ 2) :
    Λ / 2 * ϱ ^ 2 + ε + B * a * t ≤ 3 * β * a * ϱ + 9 * β ^ 2 * ε := by
  have hBetaPos : 0 < β := by linarith
  have hLamPos2 : 0 < Λ := by
    rw [hΛ]
    positivity
  set s := √(ε / Λ)
  have s0 : 0 ≤ s := Real.sqrt_nonneg _
  have s2 : s ^ 2 = ε * ϱ / (2 * β * a) := by
    rw [Real.sq_sqrt (by positivity), hΛ]
    field_simp
  have e1 : Λ / 2 * ϱ ^ 2 = β * a * ϱ := by
    rw [hΛ]
    field_simp
  have e2 : 2 * a / Λ = ϱ / β := by
    rw [hΛ]
    field_simp
  rw [e2] at ht
  have hBtLe : B * t ≤ β ^ 2 * (ϱ / β + 8 * s) := by
    refine (abs_le_of_sq_le_sq' ?_ (by positivity)).2
    calc (B * t) ^ 2 = B ^ 2 * t ^ 2 := by ring
      _ ≤ B ^ 2 * (B * (ϱ / β + 8 * s) ^ 2) := by gcongr
      _ = (β ^ 2 * (ϱ / β + 8 * s)) ^ 2 := by
        rw [mul_pow, ← pow_mul, hB]
        ring
  have am : 8 * β ^ 2 * a * s ≤ β * a * ϱ + 8 * β ^ 2 * ε := by
    refine (abs_le_of_sq_le_sq' ?_ (by positivity)).2
    have e : (8 * β ^ 2 * a * s) ^ 2 = 32 * (β * a * ϱ) * (β ^ 2 * ε) := by
      rw [mul_pow, s2]
      field_simp
      ring
    rw [e]
    nlinarith [sq_nonneg (β * a * ϱ - 8 * (β ^ 2 * ε))]
  have hBetaExpand : a * (β ^ 2 * (ϱ / β + 8 * s)) = β * a * ϱ + 8 * β ^ 2 * a * s := by field_simp
  have := mul_le_mul_of_nonneg_left hBtLe ha.le
  have := le_mul_of_one_le_left hε (one_le_pow₀ (n := 2) hβ)
  linarith

private theorem gridBounded_refine_inv_nat {R : ℝ} {N : ℕ} (hN : 0 < N) (hy : GridBounded y 1 R) : GridBounded y (1 / N) R := by
  refine ⟨fun b => ?_, hy.2⟩
  have hPos13 : (0 : ℝ) < N := Nat.cast_pos.2 hN
  rw [show b / (1 / (N : ℝ)) = b * N by field_simp]
  have h1 : b ≤ 1 / (N : ℝ) * (⌈b * N⌉ : ℝ) := by
    rw [one_div_mul_eq_div, le_div_iff₀ hPos13]
    exact Int.le_ceil _
  have h2 : 1 / (N : ℝ) * (⌈b * N⌉ : ℝ) ≤ (⌈b⌉ : ℝ) := by
    rw [one_div_mul_eq_div, div_le_iff₀ hPos13]
    have : ⌈b * N⌉ ≤ ⌈b⌉ * (N : ℤ) :=
      Int.ceil_le.2 (by push_cast; exact mul_le_mul_of_nonneg_right (Int.le_ceil b) hPos13.le)
    exact_mod_cast this
  have hb : y.step b = y.step ⌈b⌉ := by simpa using hy.1 b
  exact le_antisymm (hb.le.trans (y.anti h2)) (y.anti h1)

private theorem neg_adjusted_le [NeZero B] {I : Fin B →
    Finset CoordSlot} (hI : Pairwise fun i j => Disjoint (I i) (I j))
    (fixed : ∀ ℓ ∈ ν.supp, ∀ h ∈ diagonal_equalizer_stable (agreeOn (I (c ℓ))), h • ν.n ℓ = ν.n ℓ) (hs : ∀ i,
        MidpointSplitting.size ν c i ≤ a)
    {C₀ β : ℝ} (hC₀ : d.BoxDefectLowerBound C₀) (C0 : 0 ≤ C₀) (hβ : 1 ≤ β) (hB : β ^ 4 = B ^ 3) (hBLe4 : β ≤
        B) (ha : 1 < a)
    {R : ℕ} (hR : (1 : ℝ) ≤ R) (compatibility_of_successive_data : A.isFiniteBasic y) (hy : GridBounded y 1 R) :
    -d.adjustedD ν y ≤ 3 * β * a * norm2 y.center2 + (18 * C₀ + 33) * β ^ 2 * R * Real.log (2 + R * B * a) := by
  have hBOne : (1 : ℝ) ≤ B := Nat.one_le_cast.2 (Nat.pos_of_ne_zero (NeZero.ne B))
  set L := Real.log (2 + R * B * a)
  set n := norm2 y.center2
  have n0 : 0 ≤ n := normOf_nonneg _
  have x1 : 1 ≤ (R : ℝ) * B * a := by nlinarith [one_le_mul_of_one_le_of_one_le hR hBOne]
  have hL : 1 / 2 ≤ L := by
    have := Real.log_le_log two_pos (show (2 : ℝ) ≤ 2 + R * B * a by linarith)
    linarith [Real.log_two_gt_d9]
  set N := ⌈2 * (B : ℝ) * a ^ 2⌉₊
  have N2 : 2 * (B : ℝ) * a ^ 2 ≤ N := Nat.le_ceil _
  have hNUpper : (N : ℝ) ≤ 3 * B * a ^ 2 := by
    have := Nat.ceil_lt_add_one (show 0 ≤ 2 * (B : ℝ) * a ^ 2 by positivity)
    nlinarith
  have hPos13 : (0 : ℝ) < N := by nlinarith
  have hN : 0 < N := Nat.cast_pos.1 hPos13
  have hLogTwoRNLe : Real.log (2 * R * N) ≤ 4 * L := by
    have key : 2 * R * N ≤ (2 + R * B * a) ^ 4 := by
      calc 2 * R * N ≤ 2 * R * (3 * B * a ^ 2) := by gcongr
        _ ≤ 6 * (R * B * a) ^ 2 := by nlinarith [one_le_mul_of_one_le_of_one_le hR hBOne]
        _ ≤ (2 + R * B * a) ^ 4 := by nlinarith [sq_nonneg (R * B * a), sq_nonneg (R * B * a - 2)]
    calc _ ≤ Real.log ((2 + R * B * a) ^ 4) := Real.log_le_log (by positivity) key
      _ = 4 * L := by
        rw [Real.log_pow]
        norm_num
        rfl
  set ϱ := n + 1 / a with hGammaLe10
  have hARhoEq : a * ϱ = a * n + 1 := by
    rw [hGammaLe10]
    field_simp
  have hRhoPos : 0 < ϱ := by positivity
  set Λ := 2 * β * a / ϱ with hΛ
  have hLamPos2 : 0 < Λ := by positivity
  have hLambdaLeN : Λ ≤ N := by
    have : Λ ≤ 2 * β * a * a := by
      have : 1 ≤ a * ϱ := by
        rw [hARhoEq]
        nlinarith
      rw [hΛ, div_le_iff₀ hRhoPos]
      nlinarith [mul_le_mul_of_nonneg_left this (by positivity : (0 : ℝ) ≤ 2 * β * a)]
    nlinarith [mul_le_mul_of_nonneg_right hBLe4 (sq_nonneg a)]
  set ε := (2 * C₀ + 3) * R * L
  have hLPos : 0 < L := by linarith
  have ε0 : 0 < ε := by positivity
  have e : ((R * N : ℕ) : ℝ) * (1 / N) = R := by
    push_cast
    field_simp
  obtain ⟨t, ht, hD⟩ := MidpointSplitting.finite_bddAbove (r := R *
      N) d ν c hI fixed hs hC₀ (by positivity : (0 : ℝ) < 1 / N)
    hLamPos2 ε0 (by rw [e, div_le_iff₀ hPos13]; nlinarith)
    (by
      rw [e, show 2 * (R : ℝ) / (1 / N) = 2 * R * N by field_simp]
      have := mul_le_mul_of_nonneg_left hLogTwoRNLe (mul_nonneg C0 (by linarith : (0 : ℝ) ≤ R))
      have : Λ * (1 / N) ≤ 1 := by
        rw [mul_one_div, div_le_one hPos13]
        exact hLambdaLeN
      nlinarith)
    (by rw [e]; exact ⟨compatibility_of_successive_data, gridBounded_refine_inv_nat hN hy⟩)
  have hc := scale_balance_inequality hβ hB (by linarith) hRhoPos ε0.le hΛ ht
  have : Λ / 2 * n ^ 2 ≤ Λ / 2 * ϱ ^ 2 := by
    gcongr
    have := one_div_pos.2 (by linarith : 0 < a)
    linarith
  have : β * (a * ϱ) = β * a * n + β := by
    rw [hARhoEq]
    ring
  have hOneLeTwoRL : 1 ≤ 2 * R * L := by
    have := mul_le_mul hR hL (by norm_num) (by linarith)
    linarith
  have : β ≤ β ^ 2 * (2 * R * L) :=
    (le_self_pow₀ hβ two_ne_zero).trans (le_mul_of_one_le_right (sq_nonneg β) hOneLeTwoRL)
  linarith

private theorem bound {I : Fin B → Finset CoordSlot} (hI : Pairwise fun i j => Disjoint (I i) (I j))
    (fixed : ∀ ℓ ∈ ν.supp, ∀ h ∈ diagonal_equalizer_stable (agreeOn (I (c ℓ))), h • ν.n ℓ = ν.n ℓ) (hs : ∀ i,
        MidpointSplitting.size ν c i ≤ a)
    {C₀ C : ℝ} (hC₀ : d.BoxDefectLowerBound C₀) (C0 : 0 ≤ C₀) (hC : 18 * C₀ + 33 ≤ C) {R : ℕ} (compatibility_of_successive_data : A.isFiniteBasic y)
    (hy : GridBounded y 1 R) : -d.adjustedD ν y ≤
      5 * (B : ℝ) ^ (3 / 4 : ℝ) * a * norm2 y.center2 + C * (B : ℝ) ^ (3 / 2 : ℝ) * R * Real.log (2 + R *
          B * a) := by
  have hBPos : 0 < B := Nat.pos_of_ne_zero fun h => by
    subst h
    exact (c ⟨2, Nat.prime_two⟩).elim0
  have : NeZero B := ⟨hBPos.ne'⟩
  have hBOne : (1 : ℝ) ≤ B := Nat.one_le_cast.2 hBPos
  have a0 : 0 ≤ a := (MidpointSplitting.size_nonneg ν c ⟨0, hBPos⟩).trans (hs _)
  have e2 : (B : ℝ) ^ (3 / 2 : ℝ) = ((B : ℝ) ^ (3 / 4 : ℝ)) ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
    norm_num
  have hBThreeQuartersPowFour : ((B : ℝ) ^ (3 / 4 : ℝ)) ^ 4 = (B : ℝ) ^ 3 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
    norm_num
  have hOneLeBThreeQuarters : 1 ≤ (B : ℝ) ^ (3 / 4 : ℝ) := Real.one_le_rpow hBOne (by norm_num)
  have hBLe4 : (B : ℝ) ^ (3 / 4 : ℝ) ≤ B := Real.rpow_le_self_of_one_le hBOne (by norm_num)
  have hBLeThreeQuartersSq : (B : ℝ) ≤ ((B : ℝ) ^ (3 / 4 : ℝ)) ^ 2 := by
    rw [← e2]
    exact Real.self_le_rpow_of_one_le hBOne (by norm_num)
  rw [e2]
  generalize (B : ℝ) ^ (3 / 4 : ℝ) = β at hBThreeQuartersPowFour hOneLeBThreeQuarters hBLe4 hBLeThreeQuartersSq ⊢
  have n0 : 0 ≤ norm2 y.center2 := normOf_nonneg _
  have L : 1 / 2 ≤ Real.log (2 + R * B * a) := by
    have : 0 ≤ (R : ℝ) * B * a := by positivity
    linarith [Real.log_le_log two_pos (show (2 : ℝ) ≤ 2 + R * B * a by linarith),
        Real.log_two_gt_d9]
  have hRNonneg : (0 : ℝ) ≤ R := R.cast_nonneg
  have P0 : 0 ≤ β ^ 2 * R * Real.log (2 + R * B * a) := by positivity
  by_cases small : a ≤ 1 ∨ R = 0
  ·
    have hp := MidpointSplitting.neg_height_restrict_le d ν c hs .univ compatibility_of_successive_data
    rw [MidpointSplitting.restrict_univ2] at hp
    have nR : norm2 y.center2 ≤ R := MidpointSplitting.norm_truncation_le2 (MidpointSplitting.mass_eq_one A) R.cast_nonneg hy
    have hScaledNormLeR : a * norm2 y.center2 ≤ R := by
      rcases small with h | h
      · nlinarith
      · subst h
        push_cast at nR ⊢
        nlinarith
    have := mul_le_mul hBLeThreeQuartersSq hScaledNormLeR (by positivity) (by positivity)
    have := mul_le_mul_of_nonneg_left (show 1 ≤ C * Real.log (2 + R * B * a) by nlinarith) (show 0 ≤
        β ^ 2 * R by positivity)
    have : 0 ≤ β * a * norm2 y.center2 := by positivity
    nlinarith
  · push Not at small
    have := neg_adjusted_le d ν c hI fixed hs hC₀ C0 hOneLeBThreeQuarters hBThreeQuartersPowFour hBLe4 small.1 (Nat.one_le_cast.2
        (Nat.pos_of_ne_zero small.2)) compatibility_of_successive_data hy
    have := mul_le_mul_of_nonneg_right hC P0
    have : 0 ≤ β * a * norm2 y.center2 := by positivity
    nlinarith

end Helpers

theorem eventually_disjointBlockDegreeBound : ∀ᶠ C in atTop, d.DisjointBlockDegreeBound C := by
  obtain ⟨C₀, hC₀, C0⟩ := (d.box_estimate_of_components.and (eventually_ge_atTop 0)).exists
  filter_upwards [eventually_ge_atTop (18 * C₀ + 33)] with C hC B I g ν c a hI fixed hs y R compatibility_of_successive_data hy
  rw [← MidpointSplitting.height_move_modular_action d ν g⁻¹ compatibility_of_successive_data, ← MidpointSplitting.norm_truncation_modular_action g⁻¹ y]
  refine bound d (MidpointSplitting.move ν g⁻¹) c hI (fun ℓ hℓ h hh => ?_)
    (fun i => (MidpointSplitting.size_move ν c g⁻¹ i).trans_le (hs i)) hC₀ C0 hC (compatibility_of_successive_data.modularAction g⁻¹)
    (MidpointSplitting.bounds_modular_action g⁻¹ (grid_bounded_one_iff_integer_step.2 hy))
  change h • g⁻¹ • ν.n ℓ = g⁻¹ • ν.n ℓ
  conv_rhs => rw [← fixed ℓ hℓ h hh]
  rw [smul_smul, smul_smul]
  congr 1
  group

end DegreeTheory
end AuxiliaryTheory
