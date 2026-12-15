/- Reading edition
For an integer q-series converging on the unit disk, summing its values at the points
(τ+i)/h for i below h gives the q-series with coefficients a(hn) at τ.
-/

module
public import P.Consequences.H.HeckeTranslateEquivariance
public import P.Consequences.E.EichlerSeriesSummabilityAndLinearity

@[expose] public section

namespace ArithmeticResults

open StatementData Real UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm

theorem sum_shifted_qseries_eq_coeff_subseq {a : ℕ → ℤ}
    (ha : ∀ q : ℂ, ‖q‖ < 1 → Summable fun n : ℕ => (a n : ℂ) * q ^ n) {h : ℕ} (hh : 0 < h) (τ : ℍ) :
    ∑ i ∈ Finset.range h, eichlerIntegral a (heckeTranslate h i τ) = eichlerIntegral (fun n => a (h * n)) τ := by
  have hhNonneg2 : (h : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hh.ne'
  set ζ : ℂ := Complex.exp (2 * π * Complex.I / h) with hZetaDef2
  set w : ℂ := Function.Periodic.qParam (h : ℝ) τ with hwDef
  have hζ : IsPrimitiveRoot ζ h := Complex.isPrimitiveRoot_exp h hh.ne'
  have hw1 : ‖w‖ < 1 := Function.Periodic.norm_qParam_lt_one (by exact_mod_cast hh) τ.im_pos
  have hHtBound : w ^ h = Function.Periodic.qParam 1 τ := by
    simp only [hwDef, Function.Periodic.qParam, ← Complex.exp_nat_mul]
    congr 1
    push_cast
    field_simp
  have hPoint4 : ∀ i : ℕ, Function.Periodic.qParam 1 (heckeTranslate h i τ) = ζ ^ i * w := by
    intro i
    simp only [Function.Periodic.qParam, coe_heckeTranslate hh, hZetaDef2, hwDef, ← Complex.exp_nat_mul,
      ← Complex.exp_add]
    congr 1
    push_cast
    field_simp
    ring
  have hnorm : ∀ i : ℕ, ‖ζ ^ i * w‖ < 1 := by
    intro i
    rw [norm_mul, norm_pow, hζ.norm'_eq_one hh.ne', one_pow, one_mul]
    exact hw1
  have hGeom : ∀ n : ℕ, ∑ i ∈ Finset.range h, (ζ ^ n) ^ i = if h ∣ n then (h : ℂ) else 0 := by
    intro n
    split_ifs with hdvd
    · rw [(hζ.pow_eq_one_iff_dvd n).mpr hdvd]
      simp
    · have hNonzero : ζ ^ n ≠ 1 := fun h1 => hdvd ((hζ.pow_eq_one_iff_dvd n).mp h1)
      rw [geom_sum_eq hNonzero, ← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow, sub_self,
        zero_div]
  set g : ℕ → ℂ := fun n => if h ∣ n then (h : ℂ) * ((a n : ℂ) / n * w ^ n) else 0 with hgDef
  have hswap : ∑ i ∈ Finset.range h, eichlerIntegral a (heckeTranslate h i τ) = ∑' n : ℕ, g n := by
    simp only [eichlerIntegral, eichlerQSeries, hPoint4]
    rw [← Summable.tsum_finsetSum (fun i _ => summable_div_index_q_series (ha _ (hnorm i)))]
    refine tsum_congr fun n => ?_
    have hPointwise : ∀ i : ℕ, (a n : ℂ) / n * (ζ ^ i * w) ^ n = (a n : ℂ) / n * w ^ n * (ζ ^ n) ^ i := by
      intro i
      rw [mul_pow, ← pow_mul, mul_comm i n, pow_mul]
      ring
    simp only [hPointwise, ← Finset.mul_sum, hGeom, hgDef]
    split_ifs <;> ring
  have hsupp : Function.support g ⊆ Set.range (fun m : ℕ => h * m) := by
    intro n hn
    by_contra hnot
    apply hn
    have hdvd : ¬ h ∣ n := fun ⟨m, hm⟩ => hnot ⟨m, hm.symm⟩
    simp [hgDef, hdvd]
  rw [hswap, ← (mul_right_injective₀ hh.ne').tsum_eq hsupp]
  simp only [eichlerIntegral, eichlerQSeries]
  refine tsum_congr fun m => ?_
  simp only [hgDef, dvd_mul_right, ite_true, ← hHtBound]
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  · have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
    push_cast
    rw [← pow_mul]
    field_simp

end ArithmeticResults
