/- Reading edition
Proves that the series of 1/(k+1) − 1/(k+z) converges to ψ(z) + γ for z not a nonpositive
integer, using harmonic partial sums and quadratic tail bounds.
-/

import Mathlib
import P.Analytic.H.HeckeCharactersAndAnalyticHypotheses
import P.SpecialSubvarieties.E.EffectiveNumberTheoryStatements
import P.SpecialSubvarieties.D.DigammaAsGammaSeqLimit

namespace Deduction2
namespace Core
namespace GammaRLogDerivBound

open Complex Filter Topology MeasureTheory

private lemma tendsto_inv_add_nat (c : ℂ) :
    Tendsto (fun N : ℕ => 1 / (c + (N : ℂ))) atTop (𝓝 0) := by
  have h1 : Tendsto (fun N : ℕ => (N : ℝ) + -‖c‖) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have h2 : Tendsto (fun N : ℕ => ‖c + (N : ℂ)‖) atTop atTop := by
    refine tendsto_atTop_mono (fun N => ?_) h1
    have h := norm_sub_le (c + (N : ℂ)) c
    rw [add_sub_cancel_left, Complex.norm_natCast] at h
    linarith
  have h3 : Tendsto (fun N : ℕ => c + (N : ℂ)) atTop (Bornology.cobounded ℂ) :=
    tendsto_norm_atTop_iff_cobounded.mp h2
  exact (tendsto_inv₀_cobounded.comp h3).congr (fun N => by simp [one_div])

private lemma norm_reciprocal_sub_le_inv_sq (z : ℂ) (k : ℕ) (hk : 2 * ‖z‖ + 1 ≤ (k : ℝ)) :
    ‖1 / ((k : ℂ) + 1) - 1 / ((k : ℂ) + z)‖ ≤ 2 * ‖z - 1‖ * (1 / (k : ℝ) ^ 2) := by
  have hKPos : (0 : ℝ) < k := by linarith [norm_nonneg z]
  have hHalfLeNorm : (k : ℝ) / 2 ≤ ‖(k : ℂ) + z‖ := by
    have h := norm_sub_le ((k : ℂ) + z) z
    rw [add_sub_cancel_right, Complex.norm_natCast] at h
    linarith
  have hzpos : 0 < ‖(k : ℂ) + z‖ := by linarith
  have hKZNeZero : (k : ℂ) + z ≠ 0 := norm_pos_iff.mp hzpos
  have hKOneNeZero : (k : ℂ) + 1 ≠ 0 := by
    have : ((k : ℂ) + 1) = ((k + 1 : ℕ) : ℂ) := by push_cast; ring
    rw [this]; exact_mod_cast Nat.succ_ne_zero k
  have hn1 : ‖(k : ℂ) + 1‖ = (k : ℝ) + 1 := by
    have : ((k : ℂ) + 1) = ((k + 1 : ℕ) : ℂ) := by push_cast; ring
    rw [this, Complex.norm_natCast]; push_cast; ring
  have heq : 1 / ((k : ℂ) + 1) - 1 / ((k : ℂ) + z) = (z - 1) / (((k : ℂ) + 1) * ((k : ℂ) + z)) := by
    field_simp
    ring
  rw [heq, norm_div, norm_mul, hn1]
  have hden : (k : ℝ) ^ 2 / 2 ≤ ((k : ℝ) + 1) * ‖(k : ℂ) + z‖ := by
    have : (k : ℝ) * ((k : ℝ) / 2) ≤ ((k : ℝ) + 1) * ‖(k : ℂ) + z‖ :=
      mul_le_mul (by linarith) hHalfLeNorm (by positivity) (by positivity)
    nlinarith
  calc ‖z - 1‖ / (((k : ℝ) + 1) * ‖(k : ℂ) + z‖) ≤ ‖z - 1‖ / ((k : ℝ) ^ 2 / 2) :=
        div_le_div_of_nonneg_left (norm_nonneg _) (by positivity) hden
    _ = 2 * ‖z - 1‖ * (1 / (k : ℝ) ^ 2) := by
        field_simp

private lemma summable_reciprocal_sub (z : ℂ) :
    Summable (fun k : ℕ => 1 / ((k : ℂ) + 1) - 1 / ((k : ℂ) + z)) := by
  have hg : Summable (fun k : ℕ => 2 * ‖z - 1‖ * (1 / (k : ℝ) ^ 2)) :=
    (Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2)).mul_left _
  refine Summable.of_norm_bounded_eventually_nat hg ?_
  obtain ⟨K, hK⟩ := exists_nat_ge (2 * ‖z‖ + 1)
  filter_upwards [eventually_ge_atTop K] with k hk
  exact norm_reciprocal_sub_le_inv_sq z k (hK.trans (by exact_mod_cast hk))

private lemma harmonic_eq_sum_inv (N : ℕ) :
    ((harmonic N : ℝ) : ℂ) = ∑ k ∈ Finset.range N, 1 / ((k : ℂ) + 1) := by
  simp [harmonic, one_div]

theorem hasSum_digamma_series (z : ℂ) (hz : ∀ n : ℕ, z ≠ -(n : ℂ)) :
    HasSum (fun k : ℕ => 1 / ((k : ℂ) + 1) - 1 / ((k : ℂ) + z))
      (digamma z + (Real.eulerMascheroniConstant : ℂ)) := by
  rw [(summable_reciprocal_sub z).hasSum_iff_tendsto_nat]
  set n : ℕ := ⌈‖z‖⌉₊ + 1 with hn
  set w : ℂ := z + (n : ℂ) with hw
  have hW10 : 0 < w.re := by
    have h1 : ‖z‖ ≤ (⌈‖z‖⌉₊ : ℝ) := Nat.le_ceil _
    have h2 := abs_re_le_norm z
    have h3 : w.re = z.re + (n : ℝ) := by simp [hw]
    have h4 : (n : ℝ) = (⌈‖z‖⌉₊ : ℝ) + 1 := by simp [hn]
    rw [h3, h4]
    have := neg_abs_le z.re
    linarith
  set S : ℂ := ∑ k ∈ Finset.range n, 1 / (z + (k : ℂ)) with hS
  have hPartialSum : ∀ N : ℕ, ∑ k ∈ Finset.range N, (1 / ((k : ℂ) + 1) - 1 / ((k : ℂ) + z)) =
      ((((harmonic N : ℝ) - Real.log N : ℝ)) : ℂ)
        + ((Real.log N : ℂ) - ∑ j ∈ Finset.range (N + 1), 1 / (w + (j : ℂ)))
        + 1 / (w + (N : ℂ))
        + ∑ j ∈ Finset.range n, 1 / (z + ((N + j : ℕ) : ℂ)) - S := by
    intro N
    have e1 := Finset.sum_range_add (fun k : ℕ => 1 / (z + (k : ℂ))) n N
    have e2 := Finset.sum_range_add (fun k : ℕ => 1 / (z + (k : ℂ))) N n
    rw [add_comm N n] at e2
    have hShiftSum : ∑ j ∈ Finset.range N, 1 / (z + ((n + j : ℕ) : ℂ)) =
        ∑ j ∈ Finset.range N, 1 / (w + (j : ℂ)) := by
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [hw]; push_cast; ring_nf
    have hSumSucc := Finset.sum_range_succ (fun j : ℕ => 1 / (w + (j : ℂ))) N
    have hPartialSumEq : ∑ k ∈ Finset.range N, (1 / ((k : ℂ) + 1) - 1 / ((k : ℂ) + z)) =
        ∑ k ∈ Finset.range N, 1 / ((k : ℂ) + 1) - ∑ k ∈ Finset.range N, 1 / (z + (k : ℂ)) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      rw [add_comm (k : ℂ) z]
    rw [hShiftSum] at e1
    rw [hPartialSumEq, Complex.ofReal_sub, harmonic_eq_sum_inv, hS]
    linear_combination e2 - e1 + hSumSucc
  have t1 : Tendsto (fun N : ℕ => ((((harmonic N : ℝ) - Real.log N : ℝ)) : ℂ)) atTop
      (𝓝 (Real.eulerMascheroniConstant : ℂ)) :=
    (Complex.continuous_ofReal.tendsto _).comp Real.tendsto_harmonic_sub_log
  have t2 := tendsto_digamma_approx w hW10
  have hTendstoW := tendsto_inv_add_nat w
  have hTailTendsto : Tendsto (fun N : ℕ => ∑ j ∈ Finset.range n, 1 / (z + ((N + j : ℕ) : ℂ))) atTop
      (𝓝 0) := by
    have := tendsto_finsetSum (f := fun (j N : ℕ) => 1 / (z + ((N + j : ℕ) : ℂ)))
      (Finset.range n) (fun j _ =>
      (tendsto_inv_add_nat (z + (j : ℂ))).congr (fun N => by
        push_cast; ring_nf))
    rw [Finset.sum_const_zero] at this
    exact this
  have t := (((t1.add t2).add hTendstoW).add hTailTendsto).sub (tendsto_const_nhds (x := S))
  have hDigammaEq : digamma z + (Real.eulerMascheroniConstant : ℂ) =
      (Real.eulerMascheroniConstant : ℂ) + digamma w + 0 + 0 - S := by
    rw [hw, digamma_apply_add_nat hz n, hS]
    simp only [one_div]
    ring
  rw [hDigammaEq]
  exact t.congr (fun N => (hPartialSum N).symm)

end GammaRLogDerivBound
end Core
end Deduction2
