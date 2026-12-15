/- Reading edition
Shows a root of a polynomial nonvanishing at 0,…,J−1 avoids an auxiliary product, bounds
the resulting logarithmic cost, and combines these into the supplied lifted growth
estimate.
-/

module

public import P.Consequences.P.PowerfulValuesAndPolynomialRigidity
import P.Consequences.P.PowerfulValuesTruncatedCountAssembly
import P.Consequences.P.PowerfulValuesAtSimpleRoots
import P.Consequences.R.RepeatedPrimeContributionToHeight
import P.Consequences.I.IntegerPrimeIdealNormBound
import P.Consequences.C.ConsecutiveRootPolynomialProperties
import P.Consequences.N.NumberFieldHeightSubtractionBound
import P.Consequences.N.NaturalNumberHeightBound

@[expose] public section

namespace ArithmeticResults.HomogeneousMap

open NumberField Module Polynomial StatementData ArithmeticCore.V.Vojta

private theorem aeval_ne_zero_of_eval_ne {F : Type} [Field F] [NumberField F] {p : ℤ[X]}
    {x : F} {J : ℕ} (hx : aeval x p = 0) (hp : ∀ i : ℕ, i < J → p.eval (i : ℤ) ≠ 0) :
    aeval x (initialSegmentPolynomial J) ≠ 0 := by
  simp only [initialSegmentPolynomial, map_prod, map_sub, aeval_X, map_natCast]
  refine Finset.prod_ne_zero_iff.mpr fun i hi h => hp i (Finset.mem_range.mp hi) ?_
  rw [sub_eq_zero] at h
  rw [h, aeval_def, eval₂_at_natCast, eq_intCast, Int.cast_eq_zero] at hx
  exact_mod_cast hx

private theorem sum_half_log_add_log_two_le {g J : ℕ} (hIndexJ : J ≤ g) :
    ∑ i ∈ Finset.range J, (Real.log (i + 1) + Real.log 2) / 2 ≤ (g : ℝ) * (g + 1) := by
  have hJ' : (J : ℝ) ≤ g := by exact_mod_cast hIndexJ
  have hPointwise : ∀ i ∈ Finset.range J, (Real.log (i + 1) + Real.log 2) / 2 ≤ (g : ℝ) + 1 := by
    intro i hi
    have hi' : (i : ℝ) + 1 ≤ g := by exact_mod_cast (Finset.mem_range.mp hi).trans_le hIndexJ
    have h₁ := Real.log_le_sub_one_of_pos (x := (i : ℝ) + 1) (by positivity)
    have h₂ := Real.log_le_sub_one_of_pos (x := (2 : ℝ)) two_pos
    linarith
  refine (Finset.sum_le_sum hPointwise).trans ?_
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  gcongr

private theorem lift_bound_quadratic {G G' : ℕ → ℕ} (hG : Lift G G') (g : ℕ) :
    G g + g * (g + 1) ≤ G' g := by
  have h₀ : g ≤ G^[0] g := le_rfl
  have h₁ : G g ≤ G^[1] g := hG.1.growth_le_step h₀
  have h₂ : g * G g ≤ G^[2] g := hG.1.val_prod_le_add (hG.1.up h₀ (Nat.zero_le 1)) h₁
  have h₃ : G g + g * G g ≤ G^[3] g := hG.1.val_add_le (hG.1.up h₁ (by norm_num)) h₂
  have h₄ : g * (g + 1) ≤ g * G g := Nat.mul_le_mul_left _ (hG.1.lowerTail g)
  exact hG.le (i := 3) (by omega) (by norm_num)

theorem small_root_avoidance_bound : RootHeightFromAuxiliaryDiscr := by
  intro G G' hG hCardIter g J F _ _ hd hIndexJ p x D hD hdvd hx hp
  have hSAux := hCardIter g (finrank ℚ F) J hd hIndexJ F rfl x
    (aeval_ne_zero_of_eval_ne hx fun i hi => (hp i hi).1)
  rw [(consecutive_roots_separable_and_degree J).2] at hSAux
  have hCount := DiscriminantIdealSquareCriterion.powerful_trunc_count_of_support_bounds repeated_prime_sum_le_half_height
    integer_prime_sum_le_log_abs DiscriminantIdealSquareCriterion.valuation_root_sub_le_of_powerful F p x J D hD hdvd hx hp
  have hsum : ∑ i ∈ Finset.range J, ht (x - (i : F)) / 2 ≤
      ∑ i ∈ Finset.range J, (ht x / 2 + (Real.log (i + 1) + Real.log 2) / 2) :=
    Finset.sum_le_sum fun i _ => by
      linarith [height_sub_le2 F x i, logHeight_natCast_le_log_succ F i]
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
  have hC : ((G g : ℕ) : ℝ) + g * (g + 1) ≤ G' g := by exact_mod_cast lift_bound_quadratic hG g
  have hlog := sum_half_log_add_log_two_le (g := g) hIndexJ
  linarith

end ArithmeticResults.HomogeneousMap
