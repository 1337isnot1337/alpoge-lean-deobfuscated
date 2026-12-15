/- Reading edition
Bounds coefficients of products of linear factors at integers and factorial absolute
values, then proves polynomials small along an arithmetic progression have controlled
Taylor metric.
-/

import P.SurfaceInequalities.V.VolumeArgumentStepInterfaces

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.HodgeIndexProperty

open Module ValuedFunctionFields IntermediateField NumberField Coordinates4 TangentFrame Polynomial
open SmoothCurveData (embeddingMass IsBaseChange2 IsBoundedPlanePresentation coefficientHeightSum3)
open scoped Classical

theorem prod_X_sub_nat_coeff_le_one (v : AbsoluteValue Qbar ℝ) (hWitness : IsNonarchimedean v) (T : Finset ℕ) :
    ∀ j, v ((∏ m ∈ T, (X - C (m : Qbar))).coeff j) ≤ 1 := by
  have hA : ∀ a : ℕ, v (a : Qbar) ≤ 1 := fun a =>
    IsNonarchimedean.apply_natCast_le_one (by simp) (by simp) hWitness
  induction T using Finset.induction_on with
  | empty =>
    intro j
    rw [Finset.prod_empty, coeff_one]
    split_ifs <;> simp
  | insert a T ha ih =>
    intro j
    rw [Finset.prod_insert ha, mul_comm]
    cases j with
    | zero =>
      rw [mul_coeff_zero]
      simp only [coeff_sub, coeff_X_zero, coeff_C_zero, zero_sub, map_mul, AbsoluteValue.map_neg]
      exact (mul_le_mul (ih 0) (hA a) (v.nonneg _) zero_le_one).trans (by norm_num)
    | succ j =>
      rw [coeff_mul_X_sub_C, sub_eq_add_neg]
      refine (hWitness _ _).trans (max_le (ih j) ?_)
      rw [AbsoluteValue.map_neg, map_mul]
      exact (mul_le_mul (ih (j + 1)) (hA a) (v.nonneg _) zero_le_one).trans (by norm_num)

theorem prod_X_sub_nat_coeff_le_pow (v : AbsoluteValue Qbar ℝ) (hWitness : ∀ j : ℕ, v j = j) (N : ℕ)
    (T : Finset ℕ) (hT : ∀ m ∈ T, m ≤ N) :
    ∀ j, v ((∏ m ∈ T, (X - C (m : Qbar))).coeff j) ≤ ((N : ℝ) + 1) ^ T.card := by
  induction T using Finset.induction_on with
  | empty =>
    intro j
    rw [Finset.prod_empty, coeff_one]
    split_ifs <;> simp
  | insert a T ha ih =>
    intro j
    have ih' := ih (fun m hm => hT m (Finset.mem_insert_of_mem hm))
    have haN : (a : ℝ) ≤ N := by exact_mod_cast hT a (Finset.mem_insert_self a T)
    have h0 : (0 : ℝ) ≤ ((N : ℝ) + 1) ^ T.card := by positivity
    rw [Finset.prod_insert ha, mul_comm, Finset.card_insert_of_notMem ha, pow_succ]
    cases j with
    | zero =>
      rw [mul_coeff_zero]
      simp only [coeff_sub, coeff_X_zero, coeff_C_zero, zero_sub, map_mul, AbsoluteValue.map_neg,
        hWitness]
      exact mul_le_mul (ih' 0) (by linarith) (by positivity) h0
    | succ j =>
      rw [coeff_mul_X_sub_C, sub_eq_add_neg]
      refine (v.add_le _ _).trans ?_
      rw [AbsoluteValue.map_neg, map_mul, hWitness]
      have h1 := ih' j
      have h2 := mul_le_mul (ih' (j + 1)) haN (by positivity) h0
      nlinarith

theorem factorial_abs_le_nat_abs (v : AbsoluteValue Qbar ℝ) (hWitness : IsNonarchimedean v) {N k : ℕ}
    (hk : 0 < k) (hkLe : k ≤ N) : v (N.factorial : Qbar) ≤ v (k : Qbar) := by
  obtain ⟨r, hr⟩ := Nat.dvd_factorial hk hkLe
  rw [hr, Nat.cast_mul, map_mul]
  exact mul_le_of_le_one_right (v.nonneg _)
    (IsNonarchimedean.apply_natCast_le_one (by simp) (by simp) hWitness)

theorem exists_nat_eq_diff_abs (v : AbsoluteValue Qbar ℝ) {N l m : ℕ} (hl : l ≤ N) (hm : m ≤ N)
    (hlm : l ≠ m) : ∃ k : ℕ, 0 < k ∧ k ≤ N ∧ v ((l : Qbar) - m) = v (k : Qbar) := by
  rcases le_total m l with h | h
  · refine ⟨l - m, by omega, by omega, ?_⟩
    rw [Nat.cast_sub h]
  · refine ⟨m - l, by omega, by omega, ?_⟩
    rw [Nat.cast_sub h, ← AbsoluteValue.map_neg, neg_sub]

theorem progression_interpolation_holds : ProgressionInterpolationStep := by
  intro v p c e N Λ t he hΛ hdeg
  set q : Qbar[X] := (taylor c p).comp (C e * X) with hqDef2
  have hqc : ∀ j, q.coeff j = (taylor c p).coeff j * e ^ j := fun j => comp_C_mul_X_coeff
  have hqBound2 : ∀ l : ℕ, q.eval (l : Qbar) = p.eval (c + l * e) := by
    intro l
    rw [hqDef2, eval_comp, eval_mul, eval_C, eval_X, taylor_eval]
    ring_nf
  have hqBound : q.degree < Λ.card := by
    have h1 : q.natDegree ≤ p.natDegree := by
      refine natDegree_comp_le.trans ?_
      rw [natDegree_taylor, natDegree_C_mul_X e he, mul_one]
    exact (degree_le_natDegree).trans_lt (by exact_mod_cast h1.trans_lt hdeg)
  have hinj : Set.InjOn (fun l : ℕ => (l : Qbar)) (Λ : Set ℕ) :=
    fun a _ b _ h => Nat.cast_injective h
  have hq := Lagrange.eq_interpolate (v := fun l : ℕ => (l : Qbar)) hinj hqBound
  rw [Lagrange.interpolate_apply] at hq
  have hcoeff : ∀ j, q.coeff j = ∑ l ∈ Λ, q.eval (l : Qbar) *
      (∏ m ∈ Λ.erase l, ((l : Qbar) - m))⁻¹ * (∏ m ∈ Λ.erase l, (X - C (m : Qbar))).coeff j := by
    intro j
    conv_lhs => rw [hq]
    rw [finsetSum_coeff]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp only [Lagrange.basis, Lagrange.basisDivisor, Finset.prod_mul_distrib, ← map_prod,
      ← mul_assoc, ← C_mul, coeff_C_mul, Finset.prod_inv_distrib]
  have hTransport : ∀ j, v ((taylor c p).coeff j) * v e ^ j = v (q.coeff j) := by
    intro j; rw [hqc, map_mul, map_pow]
  have hNonzero : Λ.Nonempty := Finset.card_pos.mp (by omega)
  have hcard : Λ.card ≤ N + 1 := by
    calc Λ.card ≤ (Finset.range (N + 1)).card :=
          Finset.card_le_card fun l hl => Finset.mem_range.mpr (Nat.lt_succ_of_le (hΛ l hl).1)
      _ = N + 1 := Finset.card_range _
  have hCardCast : ∀ l ∈ Λ, (Λ.erase l).card ≤ N := by
    intro l hl; rw [Finset.card_erase_of_mem hl]; omega
  have hmem : ∀ l ∈ Λ, ∀ m ∈ Λ.erase l, m ≤ N ∧ m ≠ l := fun l _ m hm =>
    ⟨(hΛ m (Finset.mem_of_mem_erase hm)).1, Finset.ne_of_mem_erase hm⟩
  have hPos12 : 0 ≤ t := by
    obtain ⟨l, hl⟩ := hNonzero
    exact (v.nonneg _).trans (hΛ l hl).2
  constructor
  · intro hWitness
    have hfNeZero2 : 0 < v (N.factorial : Qbar) :=
      v.pos (by exact_mod_cast (Nat.factorial_pos N).ne')
    have hf1 : v (N.factorial : Qbar) ≤ 1 :=
      IsNonarchimedean.apply_natCast_le_one (by simp) (by simp) hWitness
    have hpos : 0 < v (N.factorial : Qbar) ^ N := pow_pos hfNeZero2 N
    have hValBound28 : ∀ j, ∀ l ∈ Λ, v (N.factorial : Qbar) ^ N * v (q.eval (l : Qbar) *
        (∏ m ∈ Λ.erase l, ((l : Qbar) - m))⁻¹ *
          (∏ m ∈ Λ.erase l, (X - C (m : Qbar))).coeff j) ≤ t := by
      intro j l hl
      have hD : v (N.factorial : Qbar) ^ N ≤ v (∏ m ∈ Λ.erase l, ((l : Qbar) - m)) := by
        rw [map_prod]
        calc v (N.factorial : Qbar) ^ N ≤ v (N.factorial : Qbar) ^ (Λ.erase l).card :=
              pow_le_pow_of_le_one hfNeZero2.le hf1 (hCardCast l hl)
          _ = ∏ m ∈ Λ.erase l, v (N.factorial : Qbar) := (Finset.prod_const _).symm
          _ ≤ ∏ m ∈ Λ.erase l, v ((l : Qbar) - m) := by
            refine Finset.prod_le_prod₀ (fun _ _ => v.nonneg _) fun m hm => ?_
            obtain ⟨k, hkPos16, hkLe, hk⟩ :=
              exists_nat_eq_diff_abs v (hΛ l hl).1 (hmem l hl m hm).1 (hmem l hl m hm).2.symm
            rw [hk]; exact factorial_abs_le_nat_abs v hWitness hkPos16 hkLe
      have hDPos : 0 < v (∏ m ∈ Λ.erase l, ((l : Qbar) - m)) := hpos.trans_le hD
      rw [map_mul, map_mul, map_inv₀, hqBound2]
      have hc := prod_X_sub_nat_coeff_le_one v hWitness (Λ.erase l) j
      have hp := (hΛ l hl).2
      have hDivEq2 : v (N.factorial : Qbar) ^ N * (v (∏ m ∈ Λ.erase l, ((l : Qbar) - m)))⁻¹ ≤ 1 := by
        rw [← div_eq_mul_inv, div_le_one hDPos]; exact hD
      calc v (N.factorial : Qbar) ^ N * (v (p.eval (c + l * e)) *
            (v (∏ m ∈ Λ.erase l, ((l : Qbar) - m)))⁻¹ *
              v ((∏ m ∈ Λ.erase l, (X - C (m : Qbar))).coeff j))
          = (v (N.factorial : Qbar) ^ N * (v (∏ m ∈ Λ.erase l, ((l : Qbar) - m)))⁻¹) *
              v (p.eval (c + l * e)) * v ((∏ m ∈ Λ.erase l, (X - C (m : Qbar))).coeff j) := by ring
        _ ≤ 1 * t * 1 := by
          gcongr
        _ = t := by ring
    have hle : taylorGaussNorm v p c (v e) ≤ t / v (N.factorial : Qbar) ^ N := by
      refine ciSup_le fun j => ?_
      rw [hTransport, le_div_iff₀ hpos, mul_comm, hcoeff]
      obtain ⟨l, hl, hb⟩ := IsNonarchimedean.finset_image_add_of_nonempty
        (fun l : ℕ => q.eval (l : Qbar) * (∏ m ∈ Λ.erase l, ((l : Qbar) - m))⁻¹ *
          (∏ m ∈ Λ.erase l, (X - C (m : Qbar))).coeff j) hWitness hNonzero
      exact (mul_le_mul_of_nonneg_left hb hpos.le).trans (hValBound28 j l hl)
    rw [le_div_iff₀ hpos] at hle
    linarith
  · intro hWitness
    have hN1 : (1 : ℝ) ≤ (N : ℝ) + 1 := by linarith [(N.cast_nonneg : (0 : ℝ) ≤ N)]
    have hValBound28 : ∀ j, ∀ l ∈ Λ, v (q.eval (l : Qbar) * (∏ m ∈ Λ.erase l, ((l : Qbar) - m))⁻¹ *
          (∏ m ∈ Λ.erase l, (X - C (m : Qbar))).coeff j) ≤ t * ((N : ℝ) + 1) ^ N := by
      intro j l hl
      have hD : 1 ≤ v (∏ m ∈ Λ.erase l, ((l : Qbar) - m)) := by
        rw [map_prod]
        calc (1 : ℝ) = ∏ m ∈ Λ.erase l, (1 : ℝ) := by simp
          _ ≤ _ := by
            refine Finset.prod_le_prod₀ (fun _ _ => zero_le_one) fun m hm => ?_
            obtain ⟨k, hkPos16, hkLe, hk⟩ :=
              exists_nat_eq_diff_abs v (hΛ l hl).1 (hmem l            hl m hm).1 (hmem l hl m hm).2.symm
            rw [hk, hWitness]; exact_mod_cast hkPos16
      have hc := (prod_X_sub_nat_coeff_le_pow v hWitness N (Λ.erase l) (fun m hm => (hmem l hl m hm).1) j).trans
        (pow_le_pow_right₀ hN1 (hCardCast l hl))
      rw [map_mul, map_mul, map_inv₀, hqBound2]
      have hp := (hΛ l hl).2
      have hinv : (v (∏ m ∈ Λ.erase l, ((l : Qbar) - m)))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hD
      calc v (p.eval (c + l * e)) * (v (∏ m ∈ Λ.erase l, ((l : Qbar) - m)))⁻¹ *
              v ((∏ m ∈ Λ.erase l, (X - C (m : Qbar))).coeff j)
          ≤ t * 1 * ((N : ℝ) + 1) ^ N := by
            gcongr
        _ = t * ((N : ℝ) + 1) ^ N := by ring
    refine ciSup_le fun j => ?_
    rw [hTransport, hcoeff]
    refine (v.sum_le _ _).trans ?_
    refine (Finset.sum_le_card_nsmul _ _ _ (hValBound28 j)).trans ?_
    rw [nsmul_eq_mul, pow_succ]
    have : (Λ.card : ℝ) ≤ N + 1 := by exact_mod_cast hcard
    have h0 : 0 ≤ t * ((N : ℝ) + 1) ^ N := by positivity
    nlinarith

end ArithmeticCore.BogomolovMiyaokaYauTheory.HodgeIndexProperty
