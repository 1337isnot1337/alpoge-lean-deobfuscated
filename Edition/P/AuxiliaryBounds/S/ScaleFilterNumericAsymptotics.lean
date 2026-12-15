/- Reading edition
Collects scale identities for inverse powers of lambda, an upper scale bound of at most
twice lambda, and eventual numeric inequalities relating radii, logarithms and admissible
primes along the scale filter.
-/

module

public import P.AuxiliaryBounds.T.TowerShiftBoundStructures

namespace AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates
export _root_.AuxiliaryTheory.PrimeCoordinates (PowerOfTwoConstraints scaleFilter eventually_mul_lambda_pow_le_J eventually_le_J eventually_admissible eventually_mul_log_pow_le_lambda)
export _root_.AuxiliaryTheory.PrimeCoordinates (eventually_le_lambda)
end AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates
namespace AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates.Sc
export _root_.AuxiliaryTheory.PrimeCoordinates.Sc (t invLambdaPow)
end AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates.Sc
namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open Filter
open scoped NNReal
noncomputable section
namespace AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates.ForwardStep
open _root_.AuxiliaryTheory _root_.AuxiliaryTheory.PrimeCoordinates

theorem coe_inv_lambda_pow_nn {s : Sc} (h : 0 ≤ s.lam) (c : ℕ) : (s.invLambdaPowNN c : ℝ) = s.invLambdaPow c :=
  Real.coe_toNNReal _ (pow_nonneg (inv_nonneg.2 h) c)

theorem inv_lambda_pow_add_mul_pow {s : Sc} (h : 0 < s.lam) (a b : ℕ) :
    s.invLambdaPow (a + b) * s.lam ^ b = s.invLambdaPow a := by
  rw [Sc.invLambdaPow, Sc.invLambdaPow, pow_add, mul_assoc, ← mul_pow, inv_mul_cancel₀ h.ne', one_pow, mul_one]

theorem upper_scale_nn_le_two_mul_lam {s : Sc} (h : 0 ≤ s.lam) (ht : 1 ≤ s.t) :
    (hiNNReal s.etaOfScale s.lam : ℝ) ≤ 2 * s.lam := by
  have e : s.etaOfScale ≤ 1 := pow_le_one₀ (inv_nonneg.2 (by unfold Sc.t at ht; linarith))
    (inv_le_one_of_one_le₀ ht)
  rw [hiNNReal, Real.coe_toNNReal', hi2]
  exact max_le (by nlinarith) (by linarith)

theorem eventually_radius_and_prime_bounds {C₀ : ℕ} (h₀ : 10 ≤ C₀) :
    ∀ᶠ s : Sc in scaleFilter, ∀ r : ℕ, (r : ℝ) * s.invLambdaPowNN 16 ≤ s.lam ^ 4 →
      (r : ℝ) ≤ s.lam ^ 20 ∧ Real.log (2 * (s.floorJPowTriple C₀ + 1) * (2 * r)) ≤ s.lam ∧
      80 * (r : ℝ) ^ 3 ≤ s.floorJPowTriple C₀ + 1 ∧
      ∀ p : PowerOfTwoConstraints C₀ s.J, 16 * s.lam ^ 52 ≤ (p.1 : ℕ) ∧
        4 * (p.1 : ℕ) ≤ s.floorJPowTriple C₀ + 1 := by
  filter_upwards [eventually_le_lambda 1, eventually_le_J 8, eventually_admissible 60, eventually_mul_lambda_pow_le_J 80 60, eventually_mul_lambda_pow_le_J 16 52,
    eventually_mul_log_pow_le_lambda (3 * C₀ + 2) 1] with s hl hIndexJ hA h80 hSixteenLe hLogBound28 r hr
  have lp : 0 < s.lam := one_pos.trans_le hl
  have e : s.invLambdaPow 16 * s.lam ^ 16 = 1 := inv_lambda_pow_add_mul_pow lp 0 16
  rw [coe_inv_lambda_pow_nn lp.le] at hr
  have hRLeLamPowTwenty : (r : ℝ) ≤ s.lam ^ 20 := by
    have := mul_le_mul_of_nonneg_right hr (pow_nonneg lp.le 16)
    rwa [mul_assoc, e, mul_one, ← pow_add] at this
  have hLamPowTwentyLeJ : s.lam ^ 20 ≤ s.J := (pow_le_pow_right₀ hl (by norm_num)).trans hA.2.2
  have hJLeJPow : s.J ≤ s.J ^ C₀ := le_self_pow₀ (by linarith) (by omega)
  have hJPowMulEightLe : s.J ^ C₀ * 8 ≤ s.J ^ (3 * C₀) := by
    rw [show 3 * C₀ = C₀ + 2 * C₀ by ring, pow_add]
    exact mul_le_mul_of_nonneg_left (hIndexJ.trans (le_self_pow₀ (by linarith) (by omega)))
      (by positivity)
  have S1 : (s.floorJPowTriple C₀ : ℝ) ≤ s.J ^ (3 * C₀) := Nat.floor_le (by positivity)
  have hJPowLtFloorSucc : s.J ^ (3 * C₀) < s.floorJPowTriple C₀ + 1 := Nat.lt_floor_add_one _
  refine ⟨hRLeLamPowTwenty, ?_, ?_, fun p => ⟨by linarith [p.2.1], ?_⟩⟩
  · rcases r.eq_zero_or_pos with rfl | shifted_power_root_bound
    · simpa using lp.le
    have x : 2 * ((s.floorJPowTriple C₀ : ℝ) + 1) * (2 * r) ≤ s.J ^ (3 * C₀ + 2) := by
      have hJPowNonneg : 0 ≤ s.J ^ (3 * C₀) := by positivity
      rw [pow_add, pow_two]
      calc _ ≤ 2 * (2 * s.J ^ (3 * C₀)) * (2 * s.J) := by gcongr <;> linarith
        _ ≤ _ := by
          nlinarith [mul_nonneg (mul_nonneg hJPowNonneg (by linarith : (0 : ℝ) ≤ s.J)) (sub_nonneg.2 hIndexJ)]
    refine (Real.log_le_log (by positivity) x).trans ?_
    rw [Real.log_pow]; push_cast; simpa [Sc.t] using hLogBound28
  · nlinarith [pow_le_pow_left₀ r.cast_nonneg hRLeLamPowTwenty 3]
  · refine Nat.le_succ_of_le (Nat.le_floor ?_)
    push_cast; linarith [p.2.2]

end AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates.ForwardStep
