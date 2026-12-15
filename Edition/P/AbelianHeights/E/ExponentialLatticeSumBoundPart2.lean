/- Reading edition
Computes the sum of exp(−|n|) over the integers via geometric series, bounds it by three,
and by induction on dimension bounds the product lattice sum by 3^g.
-/

import P.AbelianHeights.A.AckermannBoundStatementsPart2

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open ThetaLinearIndependence

private lemma has_sum_exp_neg_abs_int :
    HasSum (fun n : ℤ => Real.exp (-|(n : ℝ)|))
      ((1 - Real.exp (-1))⁻¹ + Real.exp (-1) * (1 - Real.exp (-1))⁻¹) := by
  have hx0 : 0 ≤ Real.exp (-1) := (Real.exp_pos _).le
  have hx1 : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have hg := hasSum_geometric_of_lt_one hx0 hx1
  refine HasSum.of_nat_of_neg_add_one ?_ ?_
  · convert hg using 1
    funext n
    rw [← Real.exp_nat_mul]
    congr 1
    push_cast
    rw [abs_of_nonneg (Nat.cast_nonneg n)]
    ring
  · convert hg.mul_left (Real.exp (-1)) using 1
    funext n
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    congr 1
    push_cast
    rw [abs_of_nonpos (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])]
    ring

private lemma tsum_exp_neg_abs_int_le_three : ∑' n : ℤ, Real.exp (-|(n : ℝ)|) ≤ 3 := by
  rw [has_sum_exp_neg_abs_int.tsum_eq]
  have he : 2 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hx : Real.exp (-1) ≤ 1 / 2 := by
    rw [Real.exp_neg]
    rw [inv_le_comm₀ (Real.exp_pos 1) (by norm_num)]
    linarith
  have hx0 : 0 < Real.exp (-1) := Real.exp_pos _
  have hpos : 0 < 1 - Real.exp (-1) := by linarith
  have hsum : (1 - Real.exp (-1))⁻¹ + Real.exp (-1) * (1 - Real.exp (-1))⁻¹ =
      (1 + Real.exp (-1)) / (1 - Real.exp (-1)) := by
    field_simp
  rw [hsum, div_le_iff₀ hpos]
  linarith

private lemma summable_prod_exp_neg_abs (g : ℕ) :
    Summable fun m : Fin g → ℤ => ∏ j, Real.exp (-|(m j : ℝ)|) :=
  summable_prod_of_summable3 (h := fun n : ℤ => Real.exp (-|(n : ℝ)|))
    has_sum_exp_neg_abs_int.summable (fun _ => (Real.exp_pos _).le) g

private lemma lattice_exp_sum_succ (g : ℕ) :
    expAbsLatticeSum (g + 1) = (∑' n : ℤ, Real.exp (-|(n : ℝ)|)) * expAbsLatticeSum g := by
  let h : ℤ → ℝ := fun n => Real.exp (-|(n : ℝ)|)
  have h0 : ∀ n, 0 ≤ h n := fun _ => (Real.exp_pos _).le
  have hs : Summable h := has_sum_exp_neg_abs_int.summable
  have hm : Summable fun m : Fin g → ℤ => ∏ j, h (m j) := summable_prod_exp_neg_abs g
  have hp : Summable fun p : ℤ × (Fin g → ℤ) => h p.1 * ∏ j, h (p.2 j) :=
    Summable.mul_of_nonneg (f := h) (g := fun m : Fin g → ℤ => ∏ j, h (m j)) hs hm
      (fun n => h0 n) fun m => Finset.prod_nonneg fun j _ => h0 (m j)
  have hsplit : ∀ p : ℤ × (Fin g → ℤ),
      ∏ j, h (Fin.consEquiv (fun _ : Fin (g + 1) => ℤ) p j) = h p.1 * ∏ j, h (p.2 j) := by
    rintro ⟨a, m⟩
    simp only [Fin.consEquiv, Equiv.coe_fn_mk, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
  have hd : ∀ k, expAbsLatticeSum k = ∑' m : Fin k → ℤ, ∏ j, h (m j) := fun _ => rfl
  rw [hd, hd, ← (Fin.consEquiv fun _ : Fin (g + 1) => ℤ).tsum_eq, tsum_congr hsplit,
    hs.tsum_mul_tsum hm hp]

theorem lattice_exp_sum_le_three_pow : ConstantLeThreePow := by
  intro g
  induction g with
  | zero => simp [expAbsLatticeSum]
  | succ g ih =>
    rw [lattice_exp_sum_succ, pow_succ, mul_comm ((3 : ℝ) ^ g)]
    exact mul_le_mul tsum_exp_neg_abs_int_le_three ih
      (tsum_nonneg fun _ => Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le) (by norm_num)

end ArithmeticCore.AbelianHeights2
