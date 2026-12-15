/- Reading edition
Defines an auxiliary genus scale and bounds two products involving that scale by comparing
their required growth iterations with the prescribed genus limit.
-/

import P.GeometricBounds.C.CellDecompositionStepInterfaces

namespace ArithmeticCore.MilnorWood2.Genus2.HasUniversalTranslatedEvaluator.GenusScaleBounds

theorem monotone_ex : Monotone ex := by
  intro a b h
  unfold ex
  calc (a + 2) ^ (a + 2) ≤ (b + 2) ^ (a + 2) := Nat.pow_le_pow_left (by omega) _
    _ ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) (by omega)

theorem add_two_sq_le_ex2 (n : ℕ) : (n + 2) ^ 2 ≤ ex n := by
  unfold ex
  exact Nat.pow_le_pow_right (by omega) (by omega)

theorem two_mul_add_one_le_ex (n : ℕ) : 2 * n + 1 ≤ ex n := by
  have := add_two_sq_le_ex2 n
  nlinarith

theorem monotone_iterate_ex (g : ℕ) : Monotone fun k => ex^[k] g := by
  refine monotone_nat_of_le_succ fun k => ?_
  simp only [Function.iterate_succ_apply']
  have := two_mul_add_one_le_ex (ex^[k] g)
  omega

def towerBound6 (g : ℕ) : ℕ := 8 * ex (ex (ex^[20 * (9 * g + 3)] g))

theorem four_mul_add_two_sq_le_iterate_ex (g : ℕ) : (4 * g + 2) ^ 2 ≤ ex^[20 * (9 * g + 3)] g := by
  have h1 : 4 * g + 2 ≤ ex g := by
    have := add_two_sq_le_ex2 g
    nlinarith
  have h2 : (4 * g + 2) ^ 2 ≤ ex^[2] g := by
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    calc (4 * g + 2) ^ 2 ≤ (ex g + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      _ ≤ ex (ex g) := add_two_sq_le_ex2 _
  exact h2.trans (monotone_iterate_ex g (show 2 ≤ 20 * (9 * g + 3) by omega))

theorem double_ex_four_genus_le_scale (g : ℕ) : ex (ex (4 * g)) ≤ towerBound6 g := by
  have h : 4 * g ≤ ex^[20 * (9 * g + 3)] g := by
    have := four_mul_add_two_sq_le_iterate_ex g
    nlinarith
  unfold towerBound6
  have := monotone_ex (monotone_ex h)
  omega

theorem eight_mul_succ_sq_le_ex {m : ℕ} (hm : 2 ≤ m) : 8 * (m + 1) ^ 2 ≤ ex m := by
  unfold ex
  have h1 : (m + 2) ^ 4 ≤ (m + 2) ^ (m + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have h2 : 16 ≤ (m + 2) ^ 2 := by nlinarith
  have h3 : (m + 2) ^ 4 = (m + 2) ^ 2 * (m + 2) ^ 2 := by ring
  nlinarith

theorem iterate_ex_succ_apply (g k : ℕ) : ex^[k + 1] g = ex (ex^[k] g) :=
  Function.iterate_succ_apply' ex k g

theorem two_le_ex (n : ℕ) : 2 ≤ ex n := by
  unfold ex
  calc 2 ≤ n + 2 := by omega
    _ ≤ (n + 2) ^ (n + 2) := Nat.le_self_pow (by omega) _

theorem factorial_le_ex (n : ℕ) : n.factorial ≤ ex n := by
  unfold ex
  calc n.factorial ≤ n ^ n := Nat.factorial_le_pow n
    _ ≤ (n + 2) ^ n := Nat.pow_le_pow_left (by omega) n
    _ ≤ (n + 2) ^ (n + 2) := Nat.pow_le_pow_right (by omega) (by omega)

theorem scale_count_le_ninth_iterate {g : ℕ} (hg : 0 < g) : 20 * (9 * g + 3) + 5 ≤ ex^[9] g := by
  have h1 : 2 * g + 1 ≤ ex^[1] g := by
    rw [iterate_ex_succ_apply]; exact two_mul_add_one_le_ex g
  have h2 : 8 * (ex^[1] g + 1) ^ 2 ≤ ex^[2] g := by
    rw [iterate_ex_succ_apply g 1]; exact eight_mul_succ_sq_le_ex (by omega)
  have h3 : 8 * (ex^[2] g + 1) ^ 2 ≤ ex^[3] g := by
    rw [iterate_ex_succ_apply g 2]; exact eight_mul_succ_sq_le_ex (by nlinarith)
  have hIterLe : ex^[3] g ≤ ex^[9] g := monotone_iterate_ex g (by norm_num)
  nlinarith

theorem iterate_le_bound_of_scale_count {g k : ℕ} (hg : 0 < g) (hk : k ≤ 20 * (9 * g + 3) + 5) : ex^[k] g ≤ genusBound2 g := by
  unfold genusBound2
  exact monotone_iterate_ex g (hk.trans (scale_count_le_ninth_iterate hg))

theorem twice_scale_add_one_le_iterate (g : ℕ) :
    2 * towerBound6 g + 1 ≤ ex^[20 * (9 * g + 3) + 3] g := by
  unfold towerBound6
  have e2 : ex (ex (ex^[20 * (9 * g + 3)] g)) = ex^[20 * (9 * g + 3) + 2] g := by
    rw [iterate_ex_succ_apply, iterate_ex_succ_apply]
  rw [e2, iterate_ex_succ_apply g (20 * (9 * g + 3) + 2)]
  have hm : 2 ≤ ex^[20 * (9 * g + 3) + 2] g := by
    rw [iterate_ex_succ_apply g (20 * (9 * g + 3) + 1)]; exact two_le_ex _
  have := eight_mul_succ_sq_le_ex hm
  nlinarith

theorem scaled_genus_square_le_bound {g : ℕ} (hg : 0 < g) :
    5 * ((4 * g + 2) ^ 2 * (2 * towerBound6 g + 1)) ≤ genusBound2 g := by
  set m := ex^[20 * (9 * g + 3) + 3] g with hm
  have hB := twice_scale_add_one_le_iterate g
  have hsq : (4 * g + 2) ^ 2 ≤ m :=
    (four_mul_add_two_sq_le_iterate_ex g).trans (monotone_iterate_ex g (by omega))
  have hTwoLeM2 : 2 ≤ m := by rw [hm]; exact iterate_ex_succ_apply g _ ▸ two_le_ex _
  have hStepDistLe : 8 * (m + 1) ^ 2 ≤ ex^[20 * (9 * g + 3) + 4] g := by
    rw [iterate_ex_succ_apply]; exact eight_mul_succ_sq_le_ex hTwoLeM2
  have hProductApprox : (4 * g + 2) ^ 2 * (2 * towerBound6 g + 1) ≤ m * m := Nat.mul_le_mul hsq hB
  calc 5 * ((4 * g + 2) ^ 2 * (2 * towerBound6 g + 1)) ≤ 8 * (m + 1) ^ 2 := by nlinarith
    _ ≤ ex^[20 * (9 * g + 3) + 4] g := hStepDistLe
    _ ≤ genusBound2 g := iterate_le_bound_of_scale_count hg (by omega)

theorem scale_small_product_le_bound {g : ℕ} (hg : 0 < g) : (ex (towerBound6 g) + 2) * (small g + 1) ≤ genusBound2 g := by
  have hBoundG := twice_scale_add_one_le_iterate g
  set k := 20 * (9 * g + 3) with hk
  have hB : towerBound6 g ≤ ex^[k + 3] g := by omega
  have hExLe : ex (towerBound6 g) ≤ ex^[k + 4] g := by
    rw [iterate_ex_succ_apply]; exact monotone_ex hB
  have hs0 : 2 ≤ ex^[k] g := by
    obtain ⟨k', hk'⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    rw [hk', iterate_ex_succ_apply]; exact two_le_ex _
  have hsq : (4 * g + 2) ^ 2 ≤ ex^[k] g := four_mul_add_two_sq_le_iterate_ex g
  have h4 : (4 * g + 2) ^ 4 ≤ ex^[k + 1] g := by
    rw [iterate_ex_succ_apply]
    have := eight_mul_succ_sq_le_ex hs0
    have e : (4 * g + 2) ^ 4 = (4 * g + 2) ^ 2 * (4 * g + 2) ^ 2 := by ring
    have := Nat.mul_le_mul hsq hsq
    nlinarith
  have hSmallLe : small g ≤ ex^[k + 4] g := by
    unfold small
    calc ((4 * g + 2) ^ 4).factorial ≤ ex ((4 * g + 2) ^ 4) := factorial_le_ex _
      _ ≤ ex (ex^[k + 1] g) := monotone_ex h4
      _ = ex^[k + 2] g := (iterate_ex_succ_apply g (k + 1)).symm
      _ ≤ ex^[k + 4] g := monotone_iterate_ex g (by omega)
  set m := ex^[k + 4] g with hm
  have hTwoLeM2 : 2 ≤ m := by rw [hm]; exact iterate_ex_succ_apply g _ ▸ two_le_ex _
  have hStepDistLe : 8 * (m + 1) ^ 2 ≤ ex^[k + 5] g := by
    rw [iterate_ex_succ_apply]; exact eight_mul_succ_sq_le_ex hTwoLeM2
  have hProductApprox : (ex (towerBound6 g) + 2) * (small g + 1) ≤ (m + 2) * (m + 1) :=
    Nat.mul_le_mul (by omega) (by omega)
  calc (ex (towerBound6 g) + 2) * (small g + 1) ≤ 8 * (m + 1) ^ 2 := by nlinarith
    _ ≤ ex^[k + 5] g := hStepDistLe
    _ ≤ genusBound2 g := iterate_le_bound_of_scale_count hg (by omega)

end ArithmeticCore.MilnorWood2.Genus2.HasUniversalTranslatedEvaluator.GenusScaleBounds
