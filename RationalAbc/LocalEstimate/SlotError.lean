import RationalAbc.ResidueEntropy
import RationalAbc.SelectionApproximation

/-!
# Error bounds for one active coordinate

Numerical estimates for the specialization of P.M40186:68–98.
The sum S.mismatch + 2J⁻⁵ + 100J^(−1/2) is at most τ = t⁻¹⁵ ≤ 1/2.
SlotLift and SlotTests apply these three allowances to the witness
lift, the choice of reindexing and the tuple test. The entropy
bound on the actual difference is a separate hypothesis there.

Evaluate S.entropyError at the fixed cap τ. P.M84917:67–90 at scale
t⁵ gives a bound of 4λ/t. With S.residueError ≤ 5λ/t, the combined
distance error is at most 9λ/t ≤ λ/Q⁶⁰.
-/

noncomputable section
open scoped Real
namespace RationalAbcReading.Preliminary.Selection
open IntegerFrame

variable {A : ArithmeticData} {n b C Q : ℕ} {S : SizeWitness A n} {J t : ℝ}

def slotMismatch (t : ℝ) : ℝ := (t ^ 5)⁻¹ ^ 3

private theorem large_scale (pre : Preconditions S b C J t Q) :
    (100 : ℝ) ≤ Q ∧ 100 ≤ t := by
  have hQ : (100 : ℝ) ≤ Q := by exact_mod_cast pre.large
  exact ⟨hQ, hQ.trans ((le_self_pow₀ (by linarith : (1 : ℝ) ≤ Q)
    (by decide : 200 ≠ 0)).trans pre.power)⟩

theorem slot_mismatch_bound (pre : Preconditions S b C J t Q) :
    S.mismatch + 2 * J⁻¹ ^ 5 + 100 * tolerance J ≤ slotMismatch t ∧
    slotMismatch t ≤ 1 / 2 := by
  have ht := (large_scale pre).2
  have tone : 1 ≤ t := by linarith
  have jone : 1 ≤ J := by linarith [pre.scale.J_large]
  have jp : 0 < J := by linarith
  have small : ∀ i : ℕ, 1 ≤ i → J⁻¹ ^ i ≤ tolerance J := by
    intro i hi
    have le : J⁻¹ ^ i ≤ J⁻¹ ^ 1 :=
      pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ jone) hi
    refine le.trans ?_
    rw [pow_one, ← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le jone (by norm_num)
  have total : S.mismatch + 2 * J⁻¹ ^ 5 + 100 * tolerance J ≤ 103 * tolerance J := by
    linarith only [pre.num.mismatch.2, small 4 (by decide), small 5 (by decide)]
  have root : t ^ 17 ≤ J ^ (1 / 2 : ℝ) := by
    refine le_of_pow_le_pow_left₀ (n := 2) (by norm_num) (by positivity) ?_
    have sq : (J ^ (1 / 2 : ℝ)) ^ (2 : ℕ) = J := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul jp.le]
      norm_num
    rw [sq, ← pow_mul]
    exact (pow_le_pow_right₀ tone (by omega)).trans pre.scale.short_power_le
  have value : slotMismatch t = 1 / t ^ 15 := by
    rw [slotMismatch, inv_pow, ← pow_mul, one_div]
  rw [value]
  constructor
  · refine total.trans ?_
    rw [tolerance, show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by norm_num, Real.rpow_neg jp.le,
      ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    refine le_trans ?_ root
    rw [show t ^ 17 = t ^ 2 * t ^ 15 by ring]
    exact mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
  · exact div_le_div_of_nonneg_left (by norm_num) (by norm_num)
      ((show 2 ≤ t by linarith).trans (le_self_pow₀ tone (by decide)))

theorem slot_distance_budget (pre : Preconditions S b C J t Q) :
    S.residueError + S.entropyError (slotMismatch t) ≤ (S.lam : ℝ) / (Q : ℝ) ^ 60 := by
  obtain ⟨hQ, ht⟩ := large_scale pre
  have tone : 1 ≤ t := by linarith
  have one : (1 : ℝ) ≤ Q := by linarith
  have nt : (n : ℝ) ≤ t := by
    linarith only [pre.scale.parameters.2.1, Nat.cast_nonneg (α := ℝ) n]
  have log : n * S.logCap ≤ t ^ 5 := by
    rw [pre.num.logCap]
    calc (n : ℝ) * (11 * t) ≤ t * (t * t) := by gcongr; linarith
      _ = t ^ 3 := by ring
      _ ≤ t ^ 5 := pow_le_pow_right₀ tone (by decide)
  have power : 3 * t ^ (4 * 1 : ℕ) ≤ t ^ 5 := by
    rw [pow_succ' t 4]
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have root : √(Real.binEntropy (slotMismatch t) + slotMismatch t * (n * S.logCap)) ≤ t⁻¹ := by
    have bound := Levels.entropy_decay (one_le_pow₀ tone) tone power
      (show 0 ≤ slotMismatch t by unfold slotMismatch; positivity) le_rfl log
    simpa only [pow_one] using
      (le_mul_of_one_le_left (Real.sqrt_nonneg _) (one_le_pow₀ tone)).trans bound
  have residual : 4 / t ^ 3 + 1 / t ^ 5 ≤ 5 * t⁻¹ := by
    have a : 4 / t ^ 3 ≤ 4 / t :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity) (le_self_pow₀ tone (by decide))
    have b : 1 / t ^ 5 ≤ 1 / t :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity) (le_self_pow₀ tone (by decide))
    exact (add_le_add a b).trans_eq (by ring)
  have margin : 9 * (Q : ℝ) ^ 60 ≤ t := calc
    9 * (Q : ℝ) ^ 60 ≤ Q * (Q : ℝ) ^ 60 := by gcongr; linarith
    _ ≤ t := by rw [← pow_succ']; exact (pow_le_pow_right₀ one (by decide)).trans pre.power
  unfold SizeWitness.entropyError
  refine (add_le_add (pre.num.residueError.trans (mul_le_mul_of_nonneg_left residual S.lam.2))
    (mul_le_mul_of_nonneg_left root (by positivity))).trans ?_
  calc (S.lam : ℝ) * (5 * t⁻¹) + 4 * S.lam * t⁻¹ = S.lam * (9 / t) := by ring
    _ ≤ (S.lam : ℝ) * (1 / (Q : ℝ) ^ 60) := by
      refine mul_le_mul_of_nonneg_left ?_ S.lam.2
      rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
      exact margin
    _ = _ := mul_one_div _ _

end RationalAbcReading.Preliminary.Selection
