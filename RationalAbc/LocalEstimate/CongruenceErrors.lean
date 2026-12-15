import RationalAbc.LocalEstimate.CongruencePath

/-!
# Recovering the path comparison from normalized interpolation

Project 11, P.M04019:11–45,86–107,148–175. The estimate in P.M02979:13–29
compares the path divided by k with the unscaled weights. We cancel the
inverse scalar in local distances, then check three separate budgets for
the distance, the failure probability and the number of exceptional primes.

The normalized interpolation estimate itself remains an input.
-/

noncomputable section
open scoped NNReal Real
namespace RationalAbcReading.LocalGeometry
open LinearSystems PrimeGeometry.Estimates Preliminary Preliminary.Selection
open LocalEstimate UniformTransfer WeightedCount.Support
open Preliminary.Selection.IntegerFrame
namespace PrimeCosts
namespace Congruence

variable {D : ArithmeticData} {L : Levels.Geometry D}
  {n Q k b C : ℕ} {W : SizeWitness D n} {J t : ℝ}

/-- The height of the primitive point (−s,1) from P.M69642:20
is log(max s 1), including the endpoint s = 0. -/
theorem height_at_index (hJ : 9 ≤ J) (s : ℕ) (hs : (s : ℝ) ≤ Real.exp (3 * J)) :
    Real.log ((max s 1 : ℕ) : ℝ) ≤ J ^ (3 / 2 : ℝ) := by
  have h3 : Real.log ((max s 1 : ℕ) : ℝ) ≤ 3 * J := by
    have hm : (1 : ℝ) ≤ ((max s 1 : ℕ) : ℝ) := by exact_mod_cast le_max_right s 1
    rw [Real.log_le_iff_le_exp (by linarith), Nat.cast_max, Nat.cast_one]
    exact max_le hs (Real.one_le_exp (by linarith))
  have h32 : J ^ (3 / 2 : ℝ) = J * √J := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add (by linarith),
      Real.rpow_one, Real.sqrt_eq_rpow]
  have hsq : (3 : ℝ) ≤ √J := Real.le_sqrt_of_sq_le (by linarith)
  rw [h32]
  nlinarith

-- P.M04019:11–31,148–150. The two logarithmic scales differ by at least t².
theorem spacing_error (pre : Preconditions W b C J t Q) (hk : k = Q ^ 122)
    {x : ℝ} (hx : x ≤ -t ^ 2) : (k : ℝ) * Real.exp x ≤ tolerance J := by
  have hQ : (100 : ℝ) ≤ Q := by exact_mod_cast pre.large
  have ht : 3 ≤ t := by linarith [pre.scale.parameters.2.1, Nat.cast_nonneg (α := ℝ) n]
  have kle : (k : ℝ) ≤ t := by
    rw [hk, Nat.cast_pow]
    exact (pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ Q) (by norm_num : 122 ≤ 200)).trans pre.power
  have hJ : 1 ≤ J := by linarith [pre.scale.J_large]
  have decay : Real.exp (-t) ≤ J⁻¹ := by
    rw [Real.exp_neg]
    simpa only [one_div] using one_div_le_one_div_of_le (by linarith : 0 < J)
      ((Real.log_le_iff_le_exp (by linarith)).mp pre.scale.log_le)
  have step : Real.exp x ≤ Real.exp (-t) * Real.exp (-t) := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.2 (by nlinarith)
  have budget : t * Real.exp (-t) ≤ 1 := by
    calc t * Real.exp (-t) ≤ Real.exp t * Real.exp (-t) :=
          mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp t]) (Real.exp_pos _).le
      _ = 1 := by rw [← Real.exp_add]; simp
  calc (k : ℝ) * Real.exp x ≤ t * (Real.exp (-t) * Real.exp (-t)) :=
        mul_le_mul kle step (Real.exp_pos x).le (by linarith)
    _ = (t * Real.exp (-t)) * Real.exp (-t) := (mul_assoc _ _ _).symm
    _ ≤ 1 * J⁻¹ := mul_le_mul budget decay (Real.exp_pos _).le zero_le_one
    _ ≤ tolerance J := by
      rw [one_mul, ← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_le hJ (by norm_num : (-1 : ℝ) ≤ -1 / 2)

-- P.M04019:86–107,137–138. The square root error and the unit loss
-- together fit in one more copy of λ/Q⁶⁰.
theorem normalized_error (pre : Preconditions W b C J t Q) (hk : k = Q ^ 122) :
    (W.lam : ℝ) / (Q : ℝ) ^ 60 + 1 + W.lam * √((n : ℝ) / k) ≤
      2 * ((W.lam : ℝ) / (Q : ℝ) ^ 60) := by
  have hQ : (100 : ℝ) ≤ Q := by exact_mod_cast pre.large
  have hn : (n : ℝ) ≤ Q := by exact_mod_cast pre.depth
  have pos : (0 : ℝ) < Q := by linarith
  have one : (1 : ℝ) ≤ Q := by linarith
  have q120 : (0 : ℝ) < (Q : ℝ) ^ 120 := by positivity
  have hq : (n : ℝ) / k ≤ (1 / (10 * (Q : ℝ) ^ 60)) ^ 2 := by
    rw [show (1 / (10 * (Q : ℝ) ^ 60)) ^ 2 = 1 / (100 * (Q : ℝ) ^ 120) by ring,
      hk, Nat.cast_pow, div_le_div_iff₀ (by positivity) (by positivity)]
    calc (n : ℝ) * (100 * (Q : ℝ) ^ 120) ≤ Q * (Q * (Q : ℝ) ^ 120) :=
          mul_le_mul hn (mul_le_mul_of_nonneg_right hQ q120.le) (by positivity) pos.le
      _ = 1 * (Q : ℝ) ^ 122 := by ring
  have hs : √((n : ℝ) / k) ≤ 1 / (10 * (Q : ℝ) ^ 60) :=
    (Real.sqrt_le_sqrt hq).trans_eq (Real.sqrt_sq (by positivity))
  have hl : (W.lam : ℝ) * √((n : ℝ) / k) ≤ (W.lam : ℝ) / (Q : ℝ) ^ 60 / 10 := by
    calc _ ≤ (W.lam : ℝ) * (1 / (10 * (Q : ℝ) ^ 60)) :=
          mul_le_mul_of_nonneg_left hs W.lam.coe_nonneg
      _ = _ := by ring
  have big : 100 ≤ (W.lam : ℝ) / (Q : ℝ) ^ 60 := by
    rw [le_div_iff₀ (by positivity), pre.num.lam]
    have ht : 1 ≤ t := (one_le_pow₀ one).trans pre.power
    have hb := pre.scale.b_large
    calc 100 * (Q : ℝ) ^ 60 ≤ Q * (Q : ℝ) ^ 60 :=
          mul_le_mul_of_nonneg_right hQ (by positivity)
      _ = (Q : ℝ) ^ 61 := by ring
      _ ≤ t := (pow_le_pow_right₀ one (by norm_num : 61 ≤ 200)).trans pre.power
      _ ≤ _ := (le_self_pow₀ ht (by omega : b ≠ 0)).trans (Nat.le_ceil _)
  linarith

/-- P.M04019:156–175 at the normalized output of P.M02979:13–29.
The loss in P.M93939:52–58 uses zero initial error and H = k.
At index n replace Z(digit,false) by Z(digit,false) − n·Z(digit,true). -/
theorem close_of_normalized (pre : Preconditions W b C J t Q)
    (model : Levels.LocalModel L) (hk : k = Q ^ 122)
    {σ : Type} [Fintype σ] [DecidableEq σ] {Z : σ → D.Ω → ℤ}
    {a : σ × Fin n → ℝ≥0} {y : D.Global} {x : ℝ} (hx : x ≤ -t ^ 2)
    (close : CloseOn W Z a (L.scale (k : ℝ≥0)⁻¹ y)
      ((W.lam : ℝ) / (Q : ℝ) ^ 60 + 1 + W.lam * √((n : ℝ) / k))
      (100 * tolerance J - 2 * k * Real.exp x) (J ^ 6 + J ^ 5)) :
    CloseOn W Z ((k : ℝ≥0) • a) y (k * (2 * ((W.lam : ℝ) / (Q : ℝ) ^ 60)))
      (98 * tolerance J) (2 * J ^ 6) := by
  have hJ : 1 ≤ J := by linarith [pre.scale.J_large]
  have kpos : 0 < k := by rw [hk]; exact pow_pos (by have := pre.large; omega) _
  have kp : (0 : ℝ) < k := by exact_mod_cast kpos
  have err : 98 * tolerance J ≤ 100 * tolerance J - 2 * k * Real.exp x := by
    linarith only [spacing_error pre hk hx]
  obtain ⟨bad, count, good⟩ := close
  refine ⟨bad, count.trans ?_, fun P hP outside E hE => ?_⟩
  · linarith [pow_le_pow_right₀ hJ (by norm_num : 5 ≤ 6)]
  · have h := good P hP outside E ⟨hE.1, hE.2.trans err⟩
    have eq : W.ζ P E a = L.localScale P (k : ℝ≥0)⁻¹ (W.ζ P E ((k : ℝ≥0) • a)) := by
      rw [← model.scale_eq P, ← (model.witness_rules W hP).smul E _ _ hE.1,
        inv_smul_smul₀ (by exact_mod_cast kpos.ne' : (k : ℝ≥0) ≠ 0)]
    rw [L.reduce_scale, eq, L.local_scale_dist, NNReal.coe_inv, NNReal.coe_natCast] at h
    exact (inv_mul_le_iff₀ kp).mp (h.trans (normalized_error pre hk))

end Congruence
end PrimeCosts
end RationalAbcReading.LocalGeometry
