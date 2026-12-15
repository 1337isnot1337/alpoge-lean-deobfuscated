/- Reading edition
Bounds the self-power function (b+2)^(b+2), its iterates and the jump construction by
Ackermann levels, then combines these with height monotonicity to derive explicit point
height bounds from system bounds.
-/

import P.GeometricBounds.A.AuxiliaryReductionStatements

noncomputable section

open NumberField Module ArithmeticCore.V.Vojta

namespace ArithmeticCore.MilnorWood2.Genus2.Scheme2
open Cone LaurentFiltrations

private def selfPowerGrowth (b : ℕ) : ℕ := (b + 2) ^ (b + 2)

private theorem sq_le_ack_three (a : ℕ) : a ^ 2 ≤ ack 3 a := by
  have h := ack_add_one_sq_lt_ack_add_three 0 a
  rw [ack_zero] at h
  exact le_trans (Nat.pow_le_pow_left (by omega) 2) h

private theorem add_two_sq_le_ack_three (b : ℕ) : (b + 2) ^ 2 ≤ ack 3 b := by
  have h := ack_add_one_sq_lt_ack_add_three 0 b
  rw [ack_zero] at h
  exact h

private theorem two_pow_le_ack_three3 (a : ℕ) : 2 ^ a ≤ ack 3 a := by
  rw [ack_three]
  have h1 : 2 ^ (a + 3) = 2 ^ a * 8 := by rw [pow_add]; norm_num
  have h2 : 1 ≤ 2 ^ a := Nat.one_le_two_pow
  omega

private theorem linear_le_ack_three_add_four (b : ℕ) : 2 * b + 99 ≤ ack 3 (b + 4) := by
  rw [ack_three]
  have h1 : 2 ^ (b + 4 + 3) = 2 ^ b * 128 := by rw [show b + 4 + 3 = b + 7 by ring, pow_add]; norm_num
  have h2 : b < 2 ^ b := Nat.lt_two_pow_self
  omega

private theorem factorial_le_two_pow_sq2 (a : ℕ) : a.factorial ≤ 2 ^ (a ^ 2) :=
  calc a.factorial ≤ a ^ a := Nat.factorial_le_pow a
    _ ≤ (2 ^ a) ^ a := Nat.pow_le_pow_left Nat.lt_two_pow_self.le a
    _ = 2 ^ (a ^ 2) := by rw [← pow_mul, pow_two]

private theorem iterate_le_ack_succ {f : ℕ → ℕ} {m : ℕ} (hf : ∀ x, f x ≤ ack m x) (b : ℕ) :
    ∀ k, f^[k] b ≤ ack (m + 1) (b + k)
  | 0 => (lt_ack_right _ _).le
  | k + 1 => by
    rw [Function.iterate_succ_apply', ← add_assoc, ack_succ_succ]
    exact (hf _).trans (ack_mono_right m (iterate_le_ack_succ hf b k))

private theorem self_power_le_ack_five (b : ℕ) : selfPowerGrowth b ≤ ack 5 b :=
  calc (b + 2) ^ (b + 2) ≤ (2 ^ (b + 2)) ^ (b + 2) := Nat.pow_le_pow_left Nat.lt_two_pow_self.le _
    _ = 2 ^ ((b + 2) ^ 2) := by rw [← pow_mul, pow_two]
    _ ≤ ack 3 ((b + 2) ^ 2) := two_pow_le_ack_three3 _
    _ ≤ ack 3 (ack 3 b) := ack_mono_right 3 (add_two_sq_le_ack_three b)
    _ ≤ ack 5 b := (ack_ack_lt_ack_max_add_two 3 3 b).le

private theorem jump_self_power_le_ack_twelve (b : ℕ) : jump2 selfPowerGrowth b ≤ ack 12 (b + 4) := by
  have hIterLe : selfPowerGrowth^[99] b ≤ ack 8 (b + 4) :=
    calc selfPowerGrowth^[99] b ≤ ack 6 (b + 99) := iterate_le_ack_succ self_power_le_ack_five b 99
      _ ≤ ack 6 (ack 3 (b + 4)) := ack_mono_right 6 ((by omega : b + 99 ≤ 2 * b + 99).trans
          (linear_le_ack_three_add_four b))
      _ ≤ ack 8 (b + 4) := (ack_ack_lt_ack_max_add_two 6 3 _).le
  have hb : b + 4 < ack 8 (b + 4) := lt_ack_right _ _
  have hsum : b + selfPowerGrowth^[99] b ≤ ack 10 (b + 4) :=
    calc b + selfPowerGrowth^[99] b ≤ ack 2 (ack 8 (b + 4)) := by rw [ack_two]; omega
      _ ≤ ack 10 (b + 4) := (ack_ack_lt_ack_max_add_two 2 8 _).le
  calc jump2 selfPowerGrowth b ≤ ack 6 (b + selfPowerGrowth^[99] b) := iterate_le_ack_succ self_power_le_ack_five b _
    _ ≤ ack 6 (ack 10 (b + 4)) := ack_mono_right 6 hsum
    _ ≤ ack 12 (b + 4) := (ack_ack_lt_ack_max_add_two 6 10 _).le

private theorem self_power_is_growth : Good selfPowerGrowth := by
  refine ⟨fun a b hab => ?_, fun _ => le_rfl⟩
  unfold selfPowerGrowth
  exact (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (by omega))

private theorem self_power_iterated_lift : IteratedLift 1 selfPowerGrowth (jump2 selfPowerGrowth) :=
  ⟨self_power_is_growth, fun b => by rw [Function.iterate_one]⟩

private theorem bounded_mono222 {σ : Type} {P : MvPolynomial σ ℤ} {s s' : ℕ} (h : Bounded2 s P) (hs : s ≤ s') :
    Bounded2 s' P :=
  ⟨h.1.trans hs, h.2.trans (Nat.pow_le_pow_right (by norm_num) hs)⟩

private theorem size_mono38 {Q : System} {s s' : ℕ} (h : Q.Size2 s) (hs : s ≤ s') : Q.Size2 s' :=
  ⟨h.1.trans hs, fun i => ⟨bounded_mono222 (h.2 i).1 hs,
    fun S => ⟨bounded_mono222 ((h.2 i).2 S).1 hs, bounded_mono222 ((h.2 i).2 S).2 hs⟩⟩⟩

private theorem prime_sum_add_log_discr_nonneg2 (hFacts : ArithmeticModel.FinitePlaceFacts) (F : Type) [Field F] [NumberField F]
    (S : Set (FinitePlace F)) : 0 ≤ primeSum2 S + Real.log |(discr F : ℝ)| := by
  have h1 : 0 ≤ primeSum2 S := (hFacts.1 F S S).1
  have h2 : (1 : ℝ) ≤ |(discr F : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  linarith [Real.log_nonneg h2]

private theorem system_height_mono (hFacts : ArithmeticModel.FinitePlaceFacts) {Q : System} {r r' : ℕ} {ε ε' B B' : ℝ}
    (h : Q.PlaceSumBound r ε B) (hr : r' ≤ r) (hε : ε ≤ ε') (hB : B ≤ B') : Q.PlaceSumBound r' ε' B' := by
  intro F _ _ hF x S hx hS hBound
  obtain ⟨E, _, _, _, a, b, ha, hb, hfin, hsum⟩ := h F (hF.trans hr) x S hx hS hBound
  refine ⟨E, inferInstance, inferInstance, inferInstance, a, b, ha, hb, hfin, hsum.trans ?_⟩
  have hP := prime_sum_add_log_discr_nonneg2 hFacts F S
  exact mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_right (by linarith) hP) hB)
    (Nat.cast_nonneg _)

private theorem point_height_at_mono {g r : ℕ} {ε B B' : ℝ} (h : PointHeightAt2 g r ε B) (hB : B ≤ B') :
    PointHeightAt2 g r ε B' := by
  intro F _ _ hF A S hA hS
  obtain ⟨E, _, _, _, μ, ν, h1, h2, h3, h4⟩ := h F hF A S hA hS
  exact ⟨E, inferInstance, inferInstance, inferInstance, μ, ν, h1, h2, h3,
    h4.trans (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _))⟩

private theorem mul_exp_add_small_le_ack_eleven {g s : ℕ} (hg : g ≤ s) :
    s * (2 ^ (4 * g + 4) ^ 2 + 2 * small g) ≤ ack 11 s := by
  have hp : 4 * g + 4 ≤ ack 4 s :=
    calc 4 * g + 4 ≤ ack 2 (ack 2 s) := by rw [ack_two, ack_two]; omega
      _ ≤ ack 4 s := (ack_ack_lt_ack_max_add_two 2 2 s).le
  have hp2 : 2 ^ (4 * g + 4) ^ 2 ≤ ack 7 s :=
    calc 2 ^ (4 * g + 4) ^ 2 ≤ ack 3 ((4 * g + 4) ^ 2) := two_pow_le_ack_three3 _
      _ ≤ ack 3 (ack 3 (4 * g + 4)) := ack_mono_right 3 (sq_le_ack_three _)
      _ ≤ ack 5 (4 * g + 4) := (ack_ack_lt_ack_max_add_two 3 3 _).le
      _ ≤ ack 5 (ack 4 s) := ack_mono_right 5 hp
      _ ≤ ack 7 s := (ack_ack_lt_ack_max_add_two 5 4 s).le
  have hn : (4 * g + 2) ^ 4 ≤ ack 5 (4 * g + 4) :=
    calc (4 * g + 2) ^ 4 ≤ ((4 * g + 4) ^ 2) ^ 2 := by
          rw [← pow_mul]; exact Nat.pow_le_pow_left (by omega) 4
      _ ≤ ack 3 ((4 * g + 4) ^ 2) := sq_le_ack_three _
      _ ≤ ack 3 (ack 3 (4 * g + 4)) := ack_mono_right 3 (sq_le_ack_three _)
      _ ≤ ack 5 (4 * g + 4) := (ack_ack_lt_ack_max_add_two 3 3 _).le
  have hSmallLe : small g ≤ ack 9 s :=
    calc small g = ((4 * g + 2) ^ 4).factorial := rfl
      _ ≤ 2 ^ (((4 * g + 2) ^ 4) ^ 2) := factorial_le_two_pow_sq2 _
      _ ≤ ack 3 (((4 * g + 2) ^ 4) ^ 2) := two_pow_le_ack_three3 _
      _ ≤ ack 3 (ack 3 ((4 * g + 2) ^ 4)) := ack_mono_right 3 (sq_le_ack_three _)
      _ ≤ ack 5 ((4 * g + 2) ^ 4) := (ack_ack_lt_ack_max_add_two 3 3 _).le
      _ ≤ ack 5 (ack 5 (4 * g + 4)) := ack_mono_right 5 hn
      _ ≤ ack 7 (4 * g + 4) := (ack_ack_lt_ack_max_add_two 5 5 _).le
      _ ≤ ack 7 (ack 4 s) := ack_mono_right 7 hp
      _ ≤ ack 9 s := (ack_ack_lt_ack_max_add_two 7 4 s).le
  have hAckLe : ack 7 s ≤ ack 9 s := ack_le_ack (by norm_num) le_rfl
  have hs : s ≤ ack 9 s := (lt_ack_right 9 s).le
  calc s * (2 ^ (4 * g + 4) ^ 2 + 2 * small g) ≤ ack 9 s * (3 * ack 9 s) := Nat.mul_le_mul hs (by omega)
    _ ≤ ack 2 (ack 9 s) ^ 2 := by rw [ack_two]; nlinarith
    _ ≤ ack 3 (ack 2 (ack 9 s)) := sq_le_ack_three _
    _ ≤ ack 5 (ack 9 s) := (ack_ack_lt_ack_max_add_two 3 2 _).le
    _ ≤ ack 11 s := (ack_ack_lt_ack_max_add_two 5 9 s).le

private theorem jump_add_le_ack_nineteen {g s : ℕ} (hg : g ≤ s) : jump2 selfPowerGrowth g + s + 6 ≤ ack 19 (s + 4) := by
  have h1 := (jump_self_power_le_ack_twelve g).trans (ack_mono_right 12 (by omega : g + 4 ≤ s + 4))
  have h2 : s + 4 < ack 12 (s + 4) := lt_ack_right _ _
  calc jump2 selfPowerGrowth g + s + 6 ≤ ack 2 (ack 12 (s + 4)) := by rw [ack_two]; omega
    _ ≤ ack 14 (s + 4) := (ack_ack_lt_ack_max_add_two 2 12 _).le
    _ ≤ ack 19 (s + 4) := ack_le_ack (by norm_num) le_rfl

private theorem combined_bound_le_ack_nineteen {g s t : ℕ} (hg : g ≤ s) (hst : s ≤ t) (ht : t + 6 ≤ ack 19 (s + 4)) :
    ack 18 (t + 5) + s * (2 ^ (4 * g + 4) ^ 2 + 2 * small g) ≤ ack 19 (s + 5) := by
  have hX := (mul_exp_add_small_le_ack_eleven hg).trans (ack_le_ack (by norm_num : 11 ≤ 18) (by omega : s ≤ t + 5))
  calc ack 18 (t + 5) + s * (2 ^ (4 * g + 4) ^ 2 + 2 * small g) ≤ ack 2 (ack 18 (t + 5)) := by
        rw [ack_two]; omega
    _ ≤ ack 17 (ack 18 (t + 5)) := ack_le_ack (by norm_num) le_rfl
    _ = ack 18 (t + 6) := (ack_succ_succ 17 (t + 5)).symm
    _ ≤ ack 18 (ack 19 (s + 4)) := ack_mono_right 18 ht
    _ = ack 19 (s + 5) := (ack_succ_succ 18 (s + 4)).symm

private theorem point_height_ack_bound (hFacts : ArithmeticModel.FinitePlaceFacts) (Lemmas2 : ExistsBoundedSystem)
    (additionLawsExistIff : ForAllMarkedSystems System.BoxEstimates) (forms2 : ForAllMarkedSystems System.Approximation3)
    (height : UniformConeHeightBound fun s => ack 18 (s + 5)) (markedHeight : MarkedHeightFromSystemHeights) {g t r : ℕ} {ε : ℝ}
    (hg : 0 < g) (ht : jump2 selfPowerGrowth g ≤ t) (hr : r ≤ t) (hε : 1 / ((t : ℝ) + 1) ≤ ε) :
    PointHeightAt2 g r ε (ack 18 (t + 5) + r * (2 ^ (4 * g + 4) ^ 2 + 2 * small g)) := by
  refine markedHeight g r ε _ hg fun S₀ hS => ?_
  obtain ⟨Q, co, cell, hD, hsize⟩ := Lemmas2 _ _ self_power_iterated_lift g S₀ hg hS
  have hQ := height t Q (size_mono38 hsize ht) (additionLawsExistIff g S₀ Q co cell hg hD) (forms2 g S₀ Q co cell hg hD)
  exact ⟨Q, co, cell, hD, system_height_mono hFacts hQ hr hε le_rfl⟩

theorem point_height_from_system_bounds2 : PointHeightFromSystemBounds := by
  intro hFacts Lemmas2 additionLawsExistIff forms2 height markedHeight
  refine ⟨fun s g hg hgs => ?_, fun g r hg ε hε => ?_⟩
  · have hε : 1 / (((jump2 selfPowerGrowth g + s : ℕ) : ℝ) + 1) ≤ 1 / ((s : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by push_cast; linarith [(Nat.cast_nonneg _ : (0 : ℝ) ≤ jump2 selfPowerGrowth g)])
    refine point_height_at_mono (point_height_ack_bound hFacts Lemmas2 additionLawsExistIff forms2 height markedHeight hg
      (by omega) (by omega) hε) ?_
    exact_mod_cast combined_bound_le_ack_nineteen hgs (by omega) (by have := jump_add_le_ack_nineteen hgs; omega)
  · obtain ⟨n, hn⟩ := exists_nat_gt (1 / ε)
    refine ⟨_, point_height_ack_bound hFacts Lemmas2 additionLawsExistIff forms2 height markedHeight (t := jump2 selfPowerGrowth g + r + n) hg
      (by omega) (by omega) ?_⟩
    generalize jump2 selfPowerGrowth g = J
    have hn' : (n : ℝ) ≤ ((J + r + n : ℕ) : ℝ) + 1 := by
      push_cast
      linarith [(Nat.cast_nonneg J : (0 : ℝ) ≤ J), (Nat.cast_nonneg r : (0 : ℝ) ≤ r)]
    have h1 : 1 < n * ε := (div_lt_iff₀ hε).mp hn
    rw [div_le_iff₀ (by positivity)]
    nlinarith

end ArithmeticCore.MilnorWood2.Genus2.Scheme2
