/- Reading edition
Bounds the product of pairwise root differences times a power of max norm by a constant
times root heights, linear factor values, and one transformed root difference.
-/

import P.GeometricBounds.A.AbcConsequenceAssembly

noncomputable section

namespace ArithmeticCore.MilnorWood2.ArithmeticModel

open NumberField Height Module Polynomial

namespace root_pair_product_bound

open Finset

lemma pair2 (x y hActive hj3 : ℂ) :
    max ‖x‖ ‖y‖ * ‖hActive - hj3‖ ≤
      max 1 ‖hj3‖ * ‖x - hActive * y‖ + max 1 ‖hActive‖ * ‖x - hj3 * y‖ := by
  have h1 : ‖y‖ * ‖hActive - hj3‖ ≤ ‖x - hActive * y‖ + ‖x - hj3 * y‖ := by
    rw [← norm_mul, show y * (hActive - hj3) = (x - hj3 * y) - (x - hActive * y) by ring]
    exact (norm_sub_le _ _).trans_eq (add_comm _ _)
  have h2 : ‖x‖ * ‖hActive - hj3‖ ≤
      ‖hj3‖ * ‖x - hActive * y‖ + ‖hActive‖ * ‖x - hj3 * y‖ := by
    rw [← norm_mul, ← norm_mul, ← norm_mul,
      show x * (hActive - hj3) = hActive * (x - hj3 * y) - hj3 * (x - hActive * y) by ring]
    exact (norm_sub_le _ _).trans_eq (add_comm _ _)
  have n1 := norm_nonneg (x - hActive * y)
  have hFirstBound4 := norm_nonneg (x - hj3 * y)
  have e1 := mul_le_mul_of_nonneg_right (le_max_right 1 ‖hj3‖) n1
  have e2 := mul_le_mul_of_nonneg_right (le_max_right 1 ‖hActive‖) hFirstBound4
  have e3 := le_mul_of_one_le_left n1 (le_max_left 1 ‖hj3‖)
  have hEstimate12 := le_mul_of_one_le_left hFirstBound4 (le_max_left 1 ‖hActive‖)
  rw [max_mul_of_nonneg _ _ (norm_nonneg _)]
  exact max_le (by linarith) (by linarith)

lemma prod_pairs_le_two_pow_mul {d : ℕ} (F ψ : Fin d → Fin d → ℝ) (hF0 : ∀ i j, 0 ≤ F i j)
    (hF : ∀ i j, i ≠ j → F i j ≤ 2 * (ψ i j * ψ j i)) :
    ∏ i, ∏ j ∈ Ioi i, F i j ≤
      (∏ i : Fin d, ∏ _j ∈ Ioi i, (2 : ℝ)) * ∏ i, ∏ j ∈ {i}ᶜ, ψ i j := by
  have h : ∏ i, ∏ j ∈ Ioi i, ψ i j * ψ j i = ∏ i, ∏ j ∈ {i}ᶜ, ψ i j :=
    prod_prod_Ioi_mul_eq_prod_prod_off_diag (fun u v => ψ v u)
  rw [← h, ← prod_mul_distrib]
  refine prod_le_prod₀ (fun i _ => prod_nonneg fun j _ => hF0 i j) fun i _ => ?_
  rw [← prod_mul_distrib]
  exact prod_le_prod₀ (fun j _ => hF0 i j) fun j hj => hF i j (ne_of_lt (mem_Ioi.1 hj))

lemma prod_compl_singleton_const {d : ℕ} (g : Fin d → ℝ) (i k : Fin d) (hik : k ≠ i) (v : ℝ)
    (hg : ∀ j, j ≠ i → j ≠ k → g j = v) : ∏ j ∈ {i}ᶜ, g j = g k * v ^ (d - 2) := by
  have hk : k ∈ ({i}ᶜ : Finset (Fin d)) := by simpa using hik
  rw [← mul_prod_erase _ _ hk]
  congr 1
  rw [prod_congr rfl (g := fun _ => v), prod_const, card_erase_of_mem hk, card_compl,
    card_singleton, Fintype.card_fin]
  · rw [Nat.sub_sub]
  · intro j hj
    simp only [mem_erase, mem_compl, mem_singleton] at hj
    exact hg j hj.2 hj.1

end root_pair_product_bound

theorem root_pair_product_bound : RootPairProductBound := by
  classical
  intro d hd
  refine ⟨∏ i : Fin d, ∏ _j ∈ Finset.Ioi i, (2 : ℝ),
    Finset.prod_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => by norm_num, ?_⟩
  intro α x y hl
  have hLowerBound : ∀ i, 0 < ‖x - α i * y‖ := fun i => norm_pos_iff.2 (hl i)
  have hM1 : ∀ i, 1 ≤ max 1 ‖α i‖ := fun i => le_max_left _ _
  have hMBound : ∀ i, 0 < max 1 ‖α i‖ := fun i => lt_of_lt_of_le one_pos (hM1 i)
  obtain ⟨a, -, ha⟩ := Finset.exists_min_image Finset.univ
    (fun i => ‖x - α i * y‖ / max 1 ‖α i‖) ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  obtain ⟨b, hb⟩ := Fintype.exists_ne_of_one_lt_card (by simp; omega) a
  have hH : 0 < max ‖x‖ ‖y‖ := by
    by_contra h
    push Not at h
    have hx : x = 0 := norm_le_zero_iff.1 ((le_max_left _ _).trans h)
    have hy : y = 0 := norm_le_zero_iff.1 ((le_max_right _ _).trans h)
    exact hl a (by simp [hx, hy])
  set H := max ‖x‖ ‖y‖ with hHDef
  set M : Fin d → ℝ := fun i => max 1 ‖α i‖ with hMDef
  set l : Fin d → ℝ := fun i => ‖x - α i * y‖ with hlDef
  have controlled_approx_of_same_point : ∀ j, ‖α a - α j‖ ≤ 2 * (M a / H * l j) := by
    intro j
    have hp := root_pair_product_bound.pair2 x y (α a) (α j)
    have hm : l a * M j ≤ l j * M a := by
      have := ha j (Finset.mem_univ _)
      rwa [div_le_div_iff₀ (hMBound a) (hMBound j)] at this
    rw [show 2 * (M a / H * l j) = 2 * M a * l j / H by ring, le_div_iff₀ hH]
    simp only [hMDef, hlDef, hHDef] at hm ⊢
    nlinarith
  let ψ : Fin d → Fin d → ℝ := fun i j =>
    if i = a then (if j = b then ‖α a - α b‖ else M a / H)
    else if j = a then (if i = b then 1 else l i) else M i
  have hF : ∀ i j, i ≠ j → ‖α i - α j‖ ≤ 2 * (ψ i j * ψ j i) := by
    intro i j hij
    by_cases hi : i = a
    · subst hi
      have hj : j ≠ i := Ne.symm hij
      by_cases hJ6 : j = b
      · subst hJ6
        simp only [ψ, ↓reduceIte, if_neg hj, mul_one]
        linarith [norm_nonneg (α i - α j)]
      · simp only [ψ, ↓reduceIte, if_neg hJ6, if_neg hj]
        exact controlled_approx_of_same_point j
    · by_cases hj : j = a
      · subst hj
        by_cases hib : i = b
        · subst hib
          simp only [ψ, ↓reduceIte, if_neg hi, one_mul]
          rw [norm_sub_rev]
          linarith [norm_nonneg (α j - α i)]
        · simp only [ψ, ↓reduceIte, if_neg hi, if_neg hib]
          rw [norm_sub_rev, mul_comm (l i)]
          exact controlled_approx_of_same_point i
      · simp only [ψ, if_neg hi, if_neg hj]
        have h1 := norm_sub_le (α i) (α j)
        have h2 : ‖α i‖ ≤ M i := le_max_right _ _
        have h3 : ‖α j‖ ≤ M j := le_max_right _ _
        have h4 : 1 ≤ M i := hM1 i
        have h5 : 1 ≤ M j := hM1 j
        nlinarith
  have hP := root_pair_product_bound.prod_pairs_le_two_pow_mul (fun i j => ‖α i - α j‖) ψ
    (fun _ _ => norm_nonneg _) hF
  set C := ∏ i : Fin d, ∏ _j ∈ Finset.Ioi i, (2 : ℝ) with hCEq
  have hC : 0 ≤ C := Finset.prod_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => by norm_num
  have hProdAtA : ∏ j ∈ {a}ᶜ, ψ a j = ‖α a - α b‖ * (M a / H) ^ (d - 2) := by
    rw [root_pair_product_bound.prod_compl_singleton_const (ψ a) a b hb (M a / H) fun j _ hJ6 => by simp [ψ, hJ6]]
    simp [ψ]
  have hProdAwayA : ∀ i, i ≠ a →
      ∏ j ∈ {i}ᶜ, ψ i j = (if i = b then 1 else l i) * M i ^ (d - 2) := by
    intro i hi
    rw [root_pair_product_bound.prod_compl_singleton_const (ψ i) i a (Ne.symm hi) (M i)
      fun j hji hajNe => by simp [ψ, hi, hajNe]]
    simp [ψ, hi]
  rw [← Finset.mul_prod_erase Finset.univ (fun i => ∏ j ∈ {i}ᶜ, ψ i j) (Finset.mem_univ a),
    hProdAtA, Finset.prod_congr rfl (fun i hi => hProdAwayA i (Finset.ne_of_mem_erase hi)),
    Finset.prod_mul_distrib] at hP
  have hSizeEq2 : b ∈ Finset.univ.erase a := Finset.mem_erase.2 ⟨hb, Finset.mem_univ _⟩
  have hQ' : ∏ i ∈ (Finset.univ.erase a).erase b, (if i = b then (1 : ℝ) else l i) =
      ∏ i ∈ (Finset.univ.erase a).erase b, l i :=
    Finset.prod_congr rfl fun i hi => if_neg (Finset.ne_of_mem_erase hi)
  rw [← Finset.mul_prod_erase _ (fun i => if i = b then (1 : ℝ) else l i) hSizeEq2, if_pos rfl,
    one_mul, hQ'] at hP
  refine ⟨a, b, ?_⟩
  set Q := ∏ i ∈ (Finset.univ.erase a).erase b, l i with hQ
  set R := ∏ i ∈ Finset.univ.erase a, M i ^ (d - 2) with hR
  have hBezout3 : Finset.univ.prod M ^ (d - 2) = M a ^ (d - 2) * R := by
    rw [← Finset.prod_pow, ← Finset.mul_prod_erase _ _ (Finset.mem_univ a)]
  have eL : Finset.univ.prod l = l a * (l b * Q) := by
    rw [← Finset.mul_prod_erase Finset.univ l (Finset.mem_univ a),
      ← Finset.mul_prod_erase _ l hSizeEq2]
  rw [norm_div, norm_mul, hBezout3, eL, show ‖x - α a * y‖ = l a from rfl,
    show ‖x - α b * y‖ = l b from rfl]
  have hla : 0 < l a := hLowerBound a
  have hlb : 0 < l b := hLowerBound b
  have key : H ^ (d - 2) * (C * (‖α a - α b‖ * (M a / H) ^ (d - 2) * (Q * R))) =
      C * (M a ^ (d - 2) * R) * (l a * (l b * Q)) * (‖α a - α b‖ / (l a * l b)) := by
    have hH2 : H ^ (d - 2) ≠ 0 := pow_ne_zero _ hH.ne'
    rw [div_pow]
    field_simp
  calc H ^ (d - 2) * ∏ i, ∏ j ∈ Finset.Ioi i, ‖α i - α j‖
      ≤ H ^ (d - 2) * (C * (‖α a - α b‖ * (M a / H) ^ (d - 2) * (Q * R))) :=
        mul_le_mul_of_nonneg_left hP (pow_nonneg hH.le _)
    _ = _ := key

end ArithmeticCore.MilnorWood2.ArithmeticModel
