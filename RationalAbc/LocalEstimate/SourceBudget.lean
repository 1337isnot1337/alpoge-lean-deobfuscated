import RationalAbc.ExchangeWeights
import RationalAbc.WitnessSelection

/-!
# From the raw lift degree to the two source bounds

Project 11, P.M14276:62–64 and P.M29632:8–35,101–164. Sum the row
moments scaled by κ and their sizes to get R. Set X = λ²J. Assume
d ≤ (1 + 3/√t) R + X/t¹³ as in P.M87778:14–25. Total weight ≤ Q²⁸,
n ≤ Q, sizes in [0,2J] and κ ≤ 2λ²/5 give R ≤ Q²⁹ X. Since √t ≥ Q¹⁰⁰,
the excess over R costs at most 4 X/Q⁷¹, within the target X/Q⁶⁰.

From this additive degree bound and scale_room we derive d ≤ J^(6/5),
hence the J^(5/4) cap used in the point estimate. Constructing a lift
and comparing its reductions with residue targets are separate steps.
-/

noncomputable section
open scoped NNReal Real
namespace RationalAbcReading.Preliminary.Selection
open Exchange

variable {A : ArithmeticData} {n b C Q : ℕ} {S : SizeWitness A n} {J t : ℝ}
  {σ : Type} [Fintype σ]

def weightedReference (S : SizeWitness A n) (z : σ → ℝ) (a : σ × Fin n → ℝ≥0) : ℝ :=
  ∑ i, weightedMoment n S.κ (fun j => a (i, j)) * z i

private theorem moment_nonneg {κ : ℝ} (hk : 0 ≤ κ) (a : Fin n → ℝ≥0) :
    0 ≤ weightedMoment n κ a :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (by positivity) hk

private theorem moment_le_mass {κ : ℝ} (hk : 0 ≤ κ) (a : Fin n → ℝ≥0) :
    weightedMoment n κ a ≤ n * κ * ∑ j, (a j : ℝ) := by
  rw [weightedMoment, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  have hj : ((j : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast j.isLt
  have ha : (0 : ℝ) ≤ a j := (a j).2
  nlinarith only [mul_nonneg (mul_nonneg ha hk) (sub_nonneg.2 hj)]

theorem weightedReference_bounds (S : SizeWitness A n) (z : σ → ℝ)
    (a : σ × Fin n → ℝ≥0) {B : ℝ} (hz : ∀ i, 0 ≤ z i ∧ z i ≤ B) :
    0 ≤ weightedReference S z a ∧
      weightedReference S z a ≤ B * (n * S.κ) * ∑ x, (a x : ℝ) := by
  have hk := S.mass_nonneg
  refine ⟨Finset.sum_nonneg fun i _ => mul_nonneg (moment_nonneg hk _) (hz i).1, ?_⟩
  rw [weightedReference, Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have hs : 0 ≤ ∑ j, (a (i, j) : ℝ) := Finset.sum_nonneg fun j _ => (a (i, j)).2
  calc weightedMoment n S.κ (fun j => a (i, j)) * z i
      ≤ (n * S.κ * ∑ j, (a (i, j) : ℝ)) * B :=
        mul_le_mul (moment_le_mass hk _) (hz i).2 (hz i).1 (by positivity)
    _ = B * (n * S.κ) * ∑ j, (a (i, j) : ℝ) := by ring

private theorem absorb_slope {q X R : ℝ} (hq : 100 ≤ q) (power : q ^ 200 ≤ t)
    (hX : 0 ≤ X) (lo : 0 ≤ R) (hi : R ≤ q ^ 29 * X) :
    (1 + 3 / √t) * R + X / t ^ 13 ≤ R + X / q ^ 60 := by
  have qp : 0 < q := by linarith
  have one : 1 ≤ q := by linarith
  have qt : q ^ 71 ≤ t := (pow_le_pow_right₀ one (by decide)).trans power
  have ht := (one_le_pow₀ one).trans qt
  have root : q ^ 100 ≤ √t := Real.le_sqrt_of_sq_le (by rw [← pow_mul]; exact power)
  have slope : 3 / √t * R ≤ 3 * (X / q ^ 71) := calc
    3 / √t * R ≤ 3 / q ^ 100 * (q ^ 29 * X) :=
      mul_le_mul (div_le_div_of_nonneg_left (by norm_num) (by positivity) root) hi lo
        (by positivity)
    _ = 3 * (X / q ^ 71) := by
      rw [div_mul_eq_mul_div, mul_left_comm, show q ^ 100 = q ^ 29 * q ^ 71 by ring,
        mul_div_mul_left _ _ (pow_ne_zero 29 qp.ne'), mul_div_assoc]
  have remainder : X / t ^ 13 ≤ X / q ^ 71 :=
    div_le_div_of_nonneg_left hX (by positivity) (qt.trans (le_self_pow₀ ht (by decide)))
  have margin : 4 * (X / q ^ 71) ≤ X / q ^ 60 := by
    rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
    have big : 4 * q ^ 60 ≤ q ^ 71 := calc
      4 * q ^ 60 ≤ q * q ^ 60 := by gcongr; linarith
      _ ≤ q ^ 71 := by rw [← pow_succ']; exact pow_le_pow_right₀ one (by decide)
    rw [mul_right_comm, mul_comm _ X]
    exact mul_le_mul_of_nonneg_left big hX
  rw [add_mul, one_mul]
  linarith only [slope, remainder, margin]

private theorem scale_room (pre : Preconditions S b C J t Q) (ht : 2 ≤ t) :
    (S.lam : ℝ) * t ^ 29 ≤ J ^ (1 / 10 : ℝ) := by
  have one : 1 ≤ t := by linarith
  have jp : 0 < J := by linarith [pre.scale.J_large]
  have high : t ^ (b + 30) ≤ J ^ (1 / 10 : ℝ) := by
    refine le_of_pow_le_pow_left₀ (n := 10) (by norm_num) (by positivity) ?_
    have root : (J ^ (1 / 10 : ℝ)) ^ (10 : ℕ) = J := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul jp.le]
      norm_num
    rw [root, ← pow_mul, Nat.mul_comm]
    exact pre.scale.short_power_le
  have ceil : (S.lam : ℝ) ≤ t ^ b * t := by
    rw [pre.num.lam]
    refine (Nat.ceil_lt_add_one (show 0 ≤ t ^ b by positivity)).le.trans ?_
    nlinarith only [mul_le_mul_of_nonneg_left ht (show 0 ≤ t ^ b by positivity), one_le_pow₀ one (n := b)]
  refine (mul_le_mul_of_nonneg_right ceil (show 0 ≤ t ^ 29 by positivity)).trans ?_
  rw [mul_assoc, ← pow_succ', ← pow_add]
  exact high

/-- Two bounds for any real d satisfying the raw lift estimate. -/
theorem source_bounds (pre : Preconditions S b C J t Q)
    (z : σ → ℝ) (a : σ × Fin n → ℝ≥0) (hz : ∀ i, z i ∈ S.sizes)
    (mass : ∑ x, (a x : ℝ) ≤ (Q : ℝ) ^ 28) {d : ℝ}
    (raw : d ≤ (1 + 3 / √t) * weightedReference S z a + (S.lam : ℝ) ^ 2 * J / t ^ 13) :
    d ≤ weightedReference S z a + (S.lam : ℝ) / (Q : ℝ) ^ 60 * S.lam * J ∧
      d ≤ J ^ (5 / 4 : ℝ) := by
  have hQ : (100 : ℝ) ≤ Q := by exact_mod_cast pre.large
  have one : (1 : ℝ) ≤ Q := by linarith
  have qt : (Q : ℝ) ≤ t := (le_self_pow₀ one (by decide : 200 ≠ 0)).trans pre.power
  have ht : 1 ≤ t := one.trans qt
  have hJ : 1 ≤ J := by linarith [pre.scale.J_large]
  have jp : 0 < J := by linarith
  let X := (S.lam : ℝ) ^ 2 * J
  have hx : 0 ≤ X := by unfold X; positivity
  obtain ⟨lo, cap⟩ := weightedReference_bounds S z a (B := 2 * J)
    (fun i => ⟨S.sizes_nonneg _ (hz i), (pre.num.sizes _ (hz i)).2⟩)
  have upper : weightedReference S z a ≤ (Q : ℝ) ^ 29 * X := by
    have hκ := pre.num.mass.2.1.trans pre.num.mass.2.2.2
    have nQ : (n : ℝ) ≤ Q := by exact_mod_cast pre.depth
    have hk := S.mass_nonneg
    refine cap.trans ?_
    calc 2 * J * (n * S.κ) * ∑ x, (a x : ℝ)
        ≤ 2 * J * (Q * (2 / 5 * (S.lam : ℝ) ^ 2)) * (Q : ℝ) ^ 28 := by gcongr
      _ = 4 / 5 * ((Q : ℝ) ^ 29 * X) := by unfold X; ring
      _ ≤ (Q : ℝ) ^ 29 * X := mul_le_of_le_one_left (by positivity) (by norm_num)
  have bound := raw.trans (absorb_slope hQ pre.power hx lo upper)
  refine ⟨bound.trans_eq ?_, ?_⟩
  · ring

  have q29 : 2 * (Q : ℝ) ^ 29 ≤ t ^ 29 := calc
    2 * (Q : ℝ) ^ 29 ≤ Q * (Q : ℝ) ^ 29 := by gcongr; linarith
    _ ≤ t ^ 29 := by
      rw [← pow_succ']
      exact ((pow_le_pow_right₀ one (by decide : 30 ≤ 200)).trans pre.power).trans
        (le_self_pow₀ ht (by decide))
  have extra : X / (Q : ℝ) ^ 60 ≤ (Q : ℝ) ^ 29 * X :=
    (div_le_self hx (one_le_pow₀ one)).trans (le_mul_of_one_le_left hx (one_le_pow₀ one))
  have room := scale_room pre (by linarith)
  have lam := (le_mul_of_one_le_right S.lam.2 (one_le_pow₀ ht)).trans room
  calc d ≤ 2 * (Q : ℝ) ^ 29 * X := by linarith only [bound, upper, extra]
    _ ≤ t ^ 29 * X := mul_le_mul_of_nonneg_right q29 hx
    _ = ((S.lam : ℝ) * t ^ 29) * S.lam * J := by unfold X; ring
    _ ≤ J ^ (1 / 10 : ℝ) * J ^ (1 / 10 : ℝ) * J := by gcongr; exact lam
    _ = J ^ (6 / 5 : ℝ) := by
      rw [← Real.rpow_add jp, ← Real.rpow_add_one jp.ne']
      norm_num
    _ ≤ J ^ (5 / 4 : ℝ) := Real.rpow_le_rpow_of_exponent_le hJ (by norm_num)

end RationalAbcReading.Preliminary.Selection
