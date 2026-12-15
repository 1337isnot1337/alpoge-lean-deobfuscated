/- Reading edition
Bounds binary homogeneous integer polynomial evaluations and shows the radical of an m-th
power is at most the base absolute value to deduce the superelliptic height bound from the
Thue-type bound hypothesis.
-/

import P.GeometricBounds.S.SuperellipticHeightReductionChain

noncomputable section

namespace ArithmeticCore.MilnorWood2.Curves2

open NumberField Height Module Polynomial
open ArithmeticModel
open ArithmeticCore.MilnorWood2.ArithmeticModel

namespace thue_implies_superelliptic_bound

theorem finsupp_weight_one_fin_two (s : Fin 2 →₀ ℕ) : Finsupp.weight (1 : Fin 2 → ℕ) s = s 0 + s 1 := by
  simp [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_two]

theorem card_support_binary_form_le {G : MvPolynomial (Fin 2) ℤ} {d : ℕ} (hG : G.IsHomogeneous d) :
    G.support.card ≤ d + 1 := by
  have key : ∀ s ∈ G.support, s 0 + s 1 = d := fun s hs =>
    (finsupp_weight_one_fin_two s).symm.trans (hG (MvPolynomial.mem_support_iff.mp hs))
  calc G.support.card ≤ (Finset.range (d + 1)).card := by
        refine Finset.card_le_card_of_injOn (fun s => s 0) ?_ ?_
        · intro s hs
          have := key s hs
          simp only [Finset.coe_range, Set.mem_Iio]
          omega
        · intro s hs t ht hst
          have h1 := key s hs
          have h2 := key t ht
          simp only at hst
          ext i
          fin_cases i
          · exact hst
          · simp only [Fin.mk_one, Fin.isValue]
            omega
    _ = d + 1 := Finset.card_range _

theorem abs_eval_binary_form_le {G : MvPolynomial (Fin 2) ℤ} {d : ℕ} {L : ℝ} (hG : G.IsHomogeneous d)
    (hL : ∀ s, |(G.coeff s : ℝ)| ≤ L) (x z : ℤ) :
    |((MvPolynomial.eval ![x, z] G : ℤ) : ℝ)| ≤
      (d + 1) * L * max |(x : ℝ)| |(z : ℝ)| ^ d := by
  have hH : 0 ≤ max |(x : ℝ)| |(z : ℝ)| := le_max_of_le_left (abs_nonneg _)
  have hLBound : 0 ≤ L := (abs_nonneg _).trans (hL 0)
  rw [MvPolynomial.eval_eq', Int.cast_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hPointwise : ∀ s ∈ G.support, |((G.coeff s * ∏ i, (![x, z] i) ^ (s i) : ℤ) : ℝ)| ≤
      L * max |(x : ℝ)| |(z : ℝ)| ^ d := by
    intro s hs
    have hd : s 0 + s 1 = d :=
      (finsupp_weight_one_fin_two s).symm.trans (hG (MvPolynomial.mem_support_iff.mp hs))
    rw [Int.cast_mul, abs_mul, Int.cast_prod, Fin.prod_univ_two]
    simp only [Int.cast_pow, Matrix.cons_val_zero, Matrix.cons_val_one,
      abs_mul, abs_pow]
    rw [← hd, pow_add]
    gcongr
    all_goals first | exact hL s | exact le_max_left _ _ | exact le_max_right _ _
  calc ∑ s ∈ G.support, |((G.coeff s * ∏ i, (![x, z] i) ^ (s i) : ℤ) : ℝ)|
      ≤ ∑ s ∈ G.support, L * max |(x : ℝ)| |(z : ℝ)| ^ d := Finset.sum_le_sum hPointwise
    _ = G.support.card * (L * max |(x : ℝ)| |(z : ℝ)| ^ d) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (d + 1) * (L * max |(x : ℝ)| |(z : ℝ)| ^ d) := by
        gcongr
        exact_mod_cast card_support_binary_form_le hG
    _ = _ := by ring

theorem rad_pow_le_abs {y : ℤ} {m : ℕ} (hy : y ≠ 0) (hm : 0 < m) : radical3 (y ^ m) ≤ |(y : ℝ)| := by
  unfold radical3
  rw [Int.natAbs_pow, Nat.primeFactors_pow _ hm.ne']
  have h1 : (∏ p ∈ y.natAbs.primeFactors, p) ≤ y.natAbs :=
    Nat.le_of_dvd (Int.natAbs_pos.mpr hy) (Nat.prod_primeFactors_dvd _)
  have h2 : ((∏ p ∈ y.natAbs.primeFactors, p : ℕ) : ℝ) ≤ (y.natAbs : ℝ) := by exact_mod_cast h1
  rw [Nat.cast_prod] at h2
  refine h2.trans (le_of_eq ?_)
  rw [Nat.cast_natAbs, Int.cast_abs]

end thue_implies_superelliptic_bound

theorem thue_implies_superelliptic_bound : thueImpliesSuperellipticBound := by
  intro hT d m hd hm ε hε
  obtain ⟨B, hB⟩ := hT d hd ε hε
  refine ⟨max B 0 * ((d : ℝ) + 1) ^ (1 / m : ℝ), ?_⟩
  intro G L hG hsq hL x z y H hxz hy hV hH
  have hGNeZero : G ≠ 0 := by
    rintro rfl
    rw [map_zero] at hsq
    exact not_squarefree_zero hsq
  obtain ⟨s0, hs0⟩ := MvPolynomial.ne_zero_iff.mp hGNeZero
  have hLBound2 : 1 ≤ L := by
    have h := hL s0
    have h' : (1 : ℝ) ≤ |(G.coeff s0 : ℝ)| := by
      rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hs0
    linarith
  have hLBound : 0 ≤ L := by linarith
  have hLower2 : 0 < L := by linarith
  have hOneLeH : 1 ≤ H := by
    rw [hH]
    by_cases hx : x = 0
    · have hz : z ≠ 0 := by
        rintro rfl
        subst hx
        exact not_isUnit_zero (isCoprime_zero_left.mp hxz)
      exact le_max_of_le_right (by rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hz)
    · exact le_max_of_le_left (by rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hx)
  have hHNonneg : 0 ≤ H := by linarith
  have hPositive : 0 < H := by linarith
  have hV0 : MvPolynomial.eval ![x, z] G ≠ 0 := by rw [← hV]; exact pow_ne_zero m hy
  have hHeightBound35 := hB G L hG hsq hL x z H hxz hV0 hH
  have hMemRadical : radical3 (MvPolynomial.eval ![x, z] G) ≤ |(y : ℝ)| := by
    rw [← hV]; exact thue_implies_superelliptic_bound.rad_pow_le_abs hy hm
  have hRadNonneg : 0 ≤ radical3 (MvPolynomial.eval ![x, z] G) :=
    Finset.prod_nonneg (fun p _ => Nat.cast_nonneg p)
  have hMean : |(y : ℝ)| ^ m ≤ (d + 1) * L * H ^ d := by
    have h := thue_implies_superelliptic_bound.abs_eval_binary_form_le hG hL x z
    rw [← hH, ← hV, Int.cast_pow, abs_pow] at h
    exact h
  have hK0 : 0 ≤ ((d : ℝ) + 1) * L * H ^ d :=
    mul_nonneg (mul_nonneg (by positivity) hLBound) (pow_nonneg hHNonneg _)
  have hyAux : |(y : ℝ)| ≤ (((d : ℝ) + 1) * L * H ^ d) ^ (1 / m : ℝ) := by
    have hm0 : m ≠ 0 := hm.ne'
    calc |(y : ℝ)| = (|(y : ℝ)| ^ m) ^ ((m : ℝ)⁻¹) :=
          (Real.pow_rpow_inv_natCast (abs_nonneg _) hm0).symm
      _ ≤ (((d : ℝ) + 1) * L * H ^ d) ^ ((m : ℝ)⁻¹) :=
          Real.rpow_le_rpow (pow_nonneg (abs_nonneg _) _) hMean (by positivity)
      _ = _ := by rw [one_div]
  have hK : (((d : ℝ) + 1) * L * H ^ d) ^ (1 / m : ℝ) =
      ((d : ℝ) + 1) ^ (1 / m : ℝ) * L ^ (1 / m : ℝ) * H ^ ((d : ℝ) / m) := by
    rw [Real.mul_rpow (mul_nonneg (by positivity) hLBound) (pow_nonneg hHNonneg _),
      Real.mul_rpow (by positivity) hLBound, ← Real.rpow_natCast H d, ← Real.rpow_mul hHNonneg,
      mul_one_div]
  have hP : 0 ≤ L ^ (2 * d - 3) * (H * L) ^ ε :=
    mul_nonneg (pow_nonneg hLBound _) (Real.rpow_nonneg (mul_nonneg hHNonneg hLBound) _)
  have h1 : B * radical3 (MvPolynomial.eval ![x, z] G) ≤
      max B 0 * (((d : ℝ) + 1) * L * H ^ d) ^ (1 / m : ℝ) :=
    mul_le_mul (le_max_left _ _) (hMemRadical.trans hyAux) hRadNonneg (le_max_right _ _)
  have hMainBound : H ^ (d - 2) ≤
      max B 0 * (((d : ℝ) + 1) * L * H ^ d) ^ (1 / m : ℝ) * (L ^ (2 * d - 3) * (H * L) ^ ε) := by
    calc H ^ (d - 2) ≤ B * radical3 (MvPolynomial.eval ![x, z] G) * L ^ (2 * d - 3) * (H * L) ^ ε :=
          hHeightBound35
      _ = B * radical3 (MvPolynomial.eval ![x, z] G) * (L ^ (2 * d - 3) * (H * L) ^ ε) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h1 hP
  have hHLocal : H ^ (d - 2) = H ^ ((d : ℝ) - 2) := by
    rw [← Real.rpow_natCast, Nat.cast_sub (by omega : 2 ≤ d)]
    norm_num
  have haAux2 : L ^ (2 * d - 3) = L ^ (2 * (d : ℝ) - 3) := by
    rw [← Real.rpow_natCast, Nat.cast_sub (by omega : 3 ≤ 2 * d)]
    push_cast
    ring_nf
  rw [hHLocal, haAux2, hK] at hMainBound
  rw [Real.rpow_sub hPositive, Real.rpow_add hLower2, div_le_iff₀ (Real.rpow_pos_of_pos hPositive _)]
  refine hMainBound.trans (le_of_eq ?_)
  ring

end ArithmeticCore.MilnorWood2.Curves2
