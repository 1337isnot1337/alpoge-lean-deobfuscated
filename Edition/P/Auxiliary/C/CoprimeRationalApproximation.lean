/- Reading edition
Approximates reals by sums of fractions with pairwise coprime denominators and uses this
to build controlled approximations of valued tensors from congruent bounded pieces.
-/

module

public import P.Auxiliary.C.ControlledApproximationOfTensors

@[expose] public section

open Finset Filter Topology

namespace AuxiliaryTheory

namespace TensorPow

theorem rat_partial_fraction_bounded {ι : Type} (S : Finset ι) (q : ι → ℕ) (hq : ∀ i ∈ S, 0 < q i)
    (hRouting3 : (S : Set ι).Pairwise fun i j => (q i).Coprime (q j)) (c : ℤ) :
    ∃ (k : ι → ℤ) (n : ℤ), (∀ i ∈ S, |k i| ≤ q i) ∧
      (c : ℚ) / ∏ i ∈ S, (q i : ℚ) = ∑ i ∈ S, (k i : ℚ) / q i + n := by
  classical
  rcases S.eq_empty_or_nonempty with rfl | hS
  · exact ⟨0, c, by simp, by simp⟩
  obtain ⟨μ, hμ⟩ := (exists_sum_eq_one_iff_pairwise_coprime hS (s := fun i => (q i : ℤ))).2
    ((pairwise_subtype_iff_pairwise_finset' _ fun i => (q i : ℤ)).2
      (hRouting3.mono' fun i j => Nat.isCoprime_iff_coprime.2))
  refine ⟨fun i => c * μ i % q i, ∑ i ∈ S, c * μ i / q i, fun i hi => ?_, ?_⟩
  · have := hq i hi
    rw [abs_of_nonneg (Int.emod_nonneg _ (by omega))]
    exact (Int.emod_lt_of_pos _ (by omega)).le
  rw [← mul_one (c : ℚ), ← show ∑ i ∈ S, (μ i : ℚ) * ∏ j ∈ S \ {i}, (q j : ℚ) = 1 by
    exact_mod_cast hμ, mul_sum, sum_div, Int.cast_sum, ← sum_add_distrib]
  refine sum_congr rfl fun i hi => ?_
  rw [prod_eq_mul_prod_sdiff_singleton_of_mem hi, ← mul_assoc, mul_div_mul_right _ _
    (prod_ne_zero_iff.2 fun j hj => by exact_mod_cast (hq j (mem_sdiff.1 hj).1).ne'),
    ← show ((c * μ i % q i : ℤ) : ℚ) + q i * ((c * μ i / q i : ℤ) : ℚ) = c * μ i by
      exact_mod_cast Int.emod_add_mul_ediv (c * μ i) (q i),
    add_div, mul_div_cancel_left₀ _ (by exact_mod_cast (hq i hi).ne')]

theorem real_simultaneous_approx_coprime {ι : Type} (S : Finset ι) (q : ι → ℕ) (hq : ∀ i ∈ S, 0 < q i)
    (hRouting3 : (S : Set ι).Pairwise fun i j => (q i).Coprime (q j)) (θ : ℝ) :
    ∃ (k : ι → ℤ) (n : ℤ), (∀ i ∈ S, |k i| ≤ q i) ∧
      |θ - ∑ i ∈ S, (k i : ℝ) / q i - n| * ∏ i ∈ S, (q i : ℝ) ≤ 1 := by
  have hQ : 0 < ∏ i ∈ S, (q i : ℝ) := prod_pos fun i hi => by exact_mod_cast hq i hi
  obtain ⟨k, n, hk, he⟩ := rat_partial_fraction_bounded S q hq hRouting3 ⌊θ * ∏ i ∈ S, (q i : ℝ)⌋
  refine ⟨k, n, hk, ?_⟩
  have hCastEq := congrArg (Rat.cast : ℚ → ℝ) he
  push_cast at hCastEq
  rw [sub_sub, ← hCastEq, ← abs_of_pos hQ, ← abs_mul, abs_of_pos hQ, sub_mul, div_mul_cancel₀ _ hQ.ne',
    Int.self_sub_floor, abs_of_nonneg (Int.fract_nonneg _)]
  exact (Int.fract_lt_one _).le

end TensorPow

variable {P V : Type} {X : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] {F : TensorValuation P}
  {x : (∀ v, X v) → ℚ} {y : V → P} {δ h s : ℝ}

theorem TensorValuation.ControlledApprox.of_congruent_bounded {w : (∀ v, X v) → ℚ} {q : ℕ} (hq : 0 < q)
    (hw : ∀ z, ∃ n : ℤ, x z - w z = q * n) (hh : ∀ z, |(w z : ℝ)| ≤ h) (hs : F.val (mkLabeled w y) ≤ s)
    {k : ℤ} (hk : |k| ≤ q) : F.ControlledApprox x y (k / q) 0 h s := by
  choose n hn using hw
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have hAbsKDivQLeOne : |(k : ℝ) / q| ≤ 1 := by
    rw [abs_div, Nat.abs_cast, div_le_one hq']
    exact_mod_cast hk
  refine ⟨((k : ℚ) / q) • w, fun z => k * n z, fun z => ?_, fun z => ?_, ?_⟩
  · have e : ((x z : ℚ) : ℝ) - w z = q * n z := by exact_mod_cast hn z
    simp only [Pi.smul_apply, smul_eq_mul]
    push_cast
    rw [← mul_sub, e, show (k : ℝ) / q * (q * n z) = k * n z by field_simp, sub_self, abs_zero]
  · simp only [Pi.smul_apply, smul_eq_mul]
    push_cast
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) hAbsKDivQLeOne).trans (hh z)
  · by_cases hkReal : k = 0
    · rw [hkReal, Int.cast_zero, zero_div, zero_smul, F.zero]
      exact (F.nonneg2 _).trans hs
    · rwa [F.smul (div_ne_zero (by exact_mod_cast hkReal) (by exact_mod_cast hq.ne'))]

theorem TensorValuation.ControlledApprox.of_coprime_family {ι : Type} (S : Finset ι) {q : ι → ℕ} (hq : ∀ i ∈ S, 0 < q i)
    (hRouting3 : (S : Set ι).Pairwise fun i j => (q i).Coprime (q j)) {w : ι → (∀ v, X v) → ℚ}
    (hx : Integral x) (hw : ∀ i ∈ S, ∀ z, ∃ n : ℤ, x z - w i z = q i * n)
    (hh : ∀ i ∈ S, ∀ z, |(w i z : ℝ)| ≤ h) (hs0 : 0 ≤ s) (hs : ∀ i ∈ S, F.val (mkLabeled (w i) y) ≤ s)
    (hδ : ∀ z, |(x z : ℝ)| ≤ δ * ∏ i ∈ S, (q i : ℝ)) (θ : ℝ) :
    F.ControlledApprox x y θ δ (#S * h) (s + F.g y * Real.log #S) := by
  obtain ⟨k, n, hk, hθ⟩ := TensorPow.real_simultaneous_approx_coprime S q hq hRouting3 θ
  choose m hm using hx
  have hQ : 0 < ∏ i ∈ S, (q i : ℝ) := prod_pos fun i hi => by exact_mod_cast hq i hi
  have hacc : ∀ z, |θ * (x z : ℝ) - ∑ j : S, (k j : ℝ) / q j * x z - ((n * m z : ℤ) : ℝ)| ≤ δ := by
    intro z
    have hDeltaNonneg : 0 ≤ δ :=
      le_of_mul_le_mul_right (by rw [zero_mul]; exact (abs_nonneg _).trans (hδ z)) hQ
    have e : ((x z : ℚ) : ℝ) = m z := by exact_mod_cast hm z
    rw [sum_coe_sort S fun i => (k i : ℝ) / q i * x z, ← sum_mul, Int.cast_mul, ← e, ← sub_mul,
      ← sub_mul, abs_mul]
    exact (mul_le_mul_of_nonneg_left (hδ z) (abs_nonneg _)).trans (by nlinarith)
  have H := TensorValuation.ControlledApprox.sum2 (T := fun _ : S => x) (a := fun j => (k j : ℝ) / q j) (δ := 0)
    (fun j => TensorValuation.ControlledApprox.of_congruent_bounded (hq j j.2) (hw j j.2) (hh j j.2) (hs j j.2) (hk j j.2)) hs0 hacc
  simpa using H

end AuxiliaryTheory
