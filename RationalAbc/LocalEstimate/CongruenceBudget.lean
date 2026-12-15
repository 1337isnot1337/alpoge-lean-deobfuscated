import RationalAbc.LocalEstimate.DirectionEstimate

/-!
# Paying for a rounded congruence test

Project 11, P.M40186:100–122,211–293. Inserting two auxiliary cuts between
X and Y gives three costs. A comparison of degrees controls the middle
one after rounding the exponent up. Rank distances control the two
outer ones at the original exponent. All bounds below keep λ and J
separate so that the cancellation of the window length is visible.
-/

noncomputable section
open scoped NNReal Real
namespace RationalAbcReading.LocalGeometry
open LinearSystems PrimeGeometry.Estimates Preliminary Preliminary.Selection
open LocalEstimate UniformTransfer WeightedCount.Support ValuedLattice
namespace PrimeCosts
namespace Congruence

variable {A : PrimeArithmetic} {T : RuleSystem} {S : SizeWitness A.arithmetic T.n}
  {J t : ℝ} {Q b C : ℕ} {B : IntegerFrame (T := T) S J}

-- P.M40186:100–122. The second cap bound is supplied by PrimeStep.cap_bounds.
theorem divisor_log (pre : Preconditions S b C J t Q)
    (cap : ∀ l, (B.cap l : ℝ) * Real.log (B.q : ℕ) ≤ 2 * J)
    {z : T.ι → ℤ} (hz : InBox B.q B.cap J Q z) {l : T.ι} (hl : 0 < z l)
    {u : ℕ} (hu : (u : ℤ) ∣ z l) : Real.log u ≤ 3 * J := by
  have hQ : (100 : ℝ) ≤ Q := by exact_mod_cast pre.large
  have hq : (0 : ℝ) < (B.q : ℕ) := by exact_mod_cast B.q.2.pos
  have h₁ : ((B.q : ℕ) : ℝ) ^ B.cap l = Real.exp (B.cap l * Real.log (B.q : ℕ)) := by
    rw [← Real.log_pow, Real.exp_log (pow_pos hq _)]
  have h₂ : J / (Q : ℝ) ^ 12 ≤ J :=
    div_le_self (by linarith [pre.scale.J_large]) (one_le_pow₀ (by linarith))
  have h₃ : (z l : ℝ) ≤ Real.exp (3 * J) := by
    calc (z l : ℝ) ≤ |(z l : ℝ)| := le_abs_self _
      _ ≤ ((B.q : ℕ) : ℝ) ^ B.cap l * Real.exp (J / (Q : ℝ) ^ 12) := hz l
      _ = Real.exp (B.cap l * Real.log (B.q : ℕ) + J / (Q : ℝ) ^ 12) := by
        rw [h₁, Real.exp_add]
      _ ≤ Real.exp (3 * J) := Real.exp_le_exp.2 (by linarith [cap l])
  have he : ((z l).toNat : ℤ) = z l := Int.toNat_of_nonneg hl.le
  have pos : 0 < (z l).toNat := by omega
  have dvd : u ∣ (z l).toNat := by rw [← he] at hu; exact_mod_cast hu
  rw [Real.log_le_iff_le_exp (by exact_mod_cast Nat.pos_of_dvd_of_pos dvd pos)]
  have hu' : (u : ℝ) ≤ (z l).toNat := by exact_mod_cast Nat.le_of_dvd pos dvd
  exact hu'.trans ((show ((z l).toNat : ℝ) = z l by exact_mod_cast he).le.trans h₃)

private theorem ratio (hQ : (100 : ℝ) ≤ Q) {a : ℝ} (ha : 0 ≤ a)
    (i j : ℕ) (hij : i < j) :
    100 * (a / (Q : ℝ) ^ j) ≤ a / (Q : ℝ) ^ i := by
  have pos : 0 < (Q : ℝ) := by linarith
  rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
  have le : 100 * (Q : ℝ) ^ i ≤ (Q : ℝ) ^ j := by
    apply (mul_le_mul_of_nonneg_right hQ (by positivity : 0 ≤ (Q : ℝ) ^ i)).trans
    rw [← pow_succ']
    exact pow_le_pow_right₀ (by linarith) hij
  linarith only [mul_le_mul_of_nonneg_left le ha]

-- P.M40186:125–126,211–232. The middle cost is averaged over k⌈λ/Q⁴⌉ cuts.
theorem average {k : ℕ} {lam cost D D₀ reference : ℝ}
    (hQ : (100 : ℝ) ≤ Q) (hJ : 0 ≤ J) (hk : 0 < k)
    (big : 1 ≤ lam / (Q : ℝ) ^ 60) (hc : 0 ≤ cost)
    (upper : D ≤ reference + lam / (Q : ℝ) ^ 60 * lam * J)
    (lower : (k : ℝ) * (reference - 3 * (lam / (Q : ℝ) ^ 9) * lam * J) ≤ D₀)
    (window : ((k * ⌈lam / (Q : ℝ) ^ 4⌉₊ : ℕ) : ℝ) * cost ≤ k * D - D₀ + J) :
    cost ≤ 5 * (lam / (Q : ℝ) ^ 5) * J := by
  have pos : 0 < (Q : ℝ) := by linarith
  have kp : 0 < (k : ℝ) := by exact_mod_cast hk
  have one : (1 : ℝ) ≤ Q := by linarith
  have hl : 1 ≤ lam := by
    have aux := (one_le_div (by positivity : 0 < (Q : ℝ) ^ 60)).mp big
    exact (one_le_pow₀ one).trans aux
  have lp : 0 < lam := by linarith
  have sm : lam / (Q : ℝ) ^ 60 ≤ lam / (Q : ℝ) ^ 9 :=
    div_le_div_of_nonneg_left lp.le (by positivity) (pow_le_pow_right₀ one (by decide))
  have mult : 1 ≤ (k : ℝ) * (lam / (Q : ℝ) ^ 9) * lam :=
    one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (by exact_mod_cast hk) (big.trans sm)) hl
  have err := le_mul_of_one_le_left hJ mult
  have cmp := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right sm lp.le) hJ) kp.le
  have round := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Nat.le_ceil (lam / (Q : ℝ) ^ 4)) kp.le) hc
  have eq : (k : ℝ) * (lam / (Q : ℝ) ^ 4) * (5 * (lam / (Q : ℝ) ^ 5) * J) =
      5 * (k * (lam / (Q : ℝ) ^ 9) * lam * J) := by field_simp
  push_cast at window
  refine le_of_mul_le_mul_left ?_ (mul_pos kp (by positivity : 0 < lam / (Q : ℝ) ^ 4))
  linarith only [round, window, eq, lower, mul_le_mul_of_nonneg_left upper kp.le, cmp, err]

-- P.M40186:238–261. The order of each relative value matters for the triangle inequality.
theorem outer_rel {L : Type} [CompleteValuedLattice L] {X X' Y' Y : L} {lam : ℝ}
    (hQ : (100 : ℝ) ≤ Q) (hl : 0 < lam)
    (left : latticeDistance X X' ≤ 2 * (1 / (Q : ℝ) ^ 32 +
      (1 / (Q : ℝ) ^ 32 + 2 * (2 * (lam / (Q : ℝ) ^ 4)) / lam) + 1 / (Q : ℝ) ^ 60))
    (right : latticeDistance Y' Y ≤ 2 * ((1 / (Q : ℝ) ^ 32 +
      2 * (5 * (lam / (Q : ℝ) ^ 4)) / lam) + 1 / (Q : ℝ) ^ 32 + 1 / (Q : ℝ) ^ 60)) :
    rel X X' + rel Y' Y ≤ 30 * (1 / (Q : ℝ) ^ 4) := by
  have pos : 0 < (Q : ℝ) := by linarith
  have hr (a : ℝ) : 2 * (a * (lam / (Q : ℝ) ^ 4)) / lam = 2 * a * (1 / (Q : ℝ) ^ 4) := by
    field_simp
  rw [hr, distance_eq_sum] at left right
  linarith only [left, right, rel_nonneg X' X, rel_nonneg Y Y',
    ratio hQ zero_le_one 4 32 (by decide), ratio hQ zero_le_one 4 60 (by decide),
    show 0 ≤ 1 / (Q : ℝ) ^ 4 by positivity]

-- P.M40186:233–237,262–293. Only the two intermediate cuts have to be regular.
theorem sandwich (P : Places) (d : Degree P) (q : Nat.Primes) {u : ℕ}
    {φ lam : ℝ} (X X' Y' Y : P.space)
    (hQ : (100 : ℝ) ≤ Q) (hJ : 0 ≤ J) (hl : 0 < lam)
    (log : Real.log u ≤ 3 * J) (hφ : 0 ≤ φ) (leφ : φ ≤ Q * lam)
    (hX : P.regular X') (hY : P.regular Y')
    (outer : rel X X' + rel Y' Y ≤ 30 * (1 / (Q : ℝ) ^ 4))
    (mid : cost P u ⌈φ⌉₊ X' Y' ≤ 5 * (lam / (Q : ℝ) ^ 5) * J) :
    cost P u φ X Y ≤ 3 * (lam / (Q : ℝ) ^ 2) * J := by
  have mono := (integer_costs P d q X' Y' hX hY).1 u φ _ hφ (Nat.le_ceil φ)
  have pos : 0 < (Q : ℝ) := by linarith
  have terms : Real.log u * φ * (rel X X' + rel Y' Y) ≤ 90 * (lam / (Q : ℝ) ^ 3) * J := by
    have step := mul_le_mul log leφ hφ (by positivity)
    apply (mul_le_mul step outer (add_nonneg (rel_nonneg _ _) (rel_nonneg _ _))
      (by positivity)).trans_eq
    field_simp
    ring
  have budget : 90 * (lam / (Q : ℝ) ^ 3) * J + 5 * (lam / (Q : ℝ) ^ 5) * J ≤
      3 * (lam / (Q : ℝ) ^ 2) * J := by
    linarith only [mul_le_mul_of_nonneg_right (ratio hQ hl.le 2 3 (by decide)) hJ,
      mul_le_mul_of_nonneg_right (ratio hQ hl.le 2 5 (by decide)) hJ,
      show 0 ≤ lam / (Q : ℝ) ^ 2 * J by positivity]
  linarith only [cost_triangle P u φ X X' Y hφ, cost_triangle P u φ X' Y' Y hφ,
    (cost_bound P u φ X X' hφ).2, (cost_bound P u φ Y' Y hφ).2, mono, mid, terms, budget]

end Congruence
end PrimeCosts
end RationalAbcReading.LocalGeometry
