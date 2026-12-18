/- Reading edition
Bounds the multiplicative height of a vector by a product of heights of coordinate pairs
sharing one fixed coordinate, then deduces that one such pair controls the absolute log
projective height up to a factor of one less than the number of coordinates. The pair
theorem name says affine height. The height it bounds is `absoluteLogProjectiveHeight`.
-/

module
public import P.Roth.D.DiscriminantControlledArithmeticBounds

@[expose] public section

noncomputable section
namespace ArithmeticCore.Roth2.Subspace2
open NumberField

theorem mul_height_le_prod_pair_heights {N : ℕ} {F : Type} [Field F] [NumberField F]
    (ξ : Fin N → F) (j₁ : Fin N) (h₁ : ξ j₁ ≠ 0) :
    Height.mulHeight ξ ≤
      ∏ j ∈ Finset.univ.erase j₁, Height.mulHeight (![ξ j₁, ξ j] : Fin 2 → F) := by
  have hc : (ξ j₁)⁻¹ ≠ 0 := inv_ne_zero h₁
  let x : {j : Fin N // j ≠ j₁} → Fin 2 → F := fun a => ![1, (ξ j₁)⁻¹ * ξ a]
  have hx : ∀ a, x a ≠ 0 := fun a h => one_ne_zero (congrFun h 0)
  let f : Fin N → {j : Fin N // j ≠ j₁} → Fin 2 := fun i a => if (a : Fin N) = i then 1 else 0
  have hy : (ξ j₁)⁻¹ • ξ = (fun I : {j : Fin N // j ≠ j₁} → Fin 2 => ∏ a, x a (I a)) ∘ f := by
    funext i
    simp only [Pi.smul_apply, smul_eq_mul, Function.comp_apply, f, x]
    by_cases hi : i = j₁
    · subst hi
      rw [Finset.prod_eq_one]
      · exact inv_mul_cancel₀ h₁
      · intro a _
        simp [a.2]
    · rw [Finset.prod_eq_single (⟨i, hi⟩ : {j : Fin N // j ≠ j₁})]
      · simp
      · intro a _ ha
        have hai : (a : Fin N) ≠ i := fun h => ha (Subtype.ext h)
        simp [hai]
      · intro h
        exact absurd (Finset.mem_univ _) h
  calc Height.mulHeight ξ = Height.mulHeight ((ξ j₁)⁻¹ • ξ) :=
        (Height.mulHeight_smul_eq_mulHeight ξ hc).symm
    _ ≤ Height.mulHeight (fun I : {j : Fin N // j ≠ j₁} → Fin 2 => ∏ a, x a (I a)) := by
        rw [hy]
        exact Height.mulHeight_comp_le _ _
    _ = ∏ a, Height.mulHeight (x a) := Height.mulHeight_fun_prod_eq hx
    _ = ∏ a : {j : Fin N // j ≠ j₁}, Height.mulHeight (![ξ j₁, ξ a] : Fin 2 → F) := by
        refine Finset.prod_congr rfl fun a _ => ?_
        rw [← Height.mulHeight_smul_eq_mulHeight (![ξ j₁, ξ a] : Fin 2 → F) hc]
        congr 1
        funext k
        fin_cases k <;> simp [x, h₁]
    _ = ∏ j ∈ Finset.univ.erase j₁, Height.mulHeight (![ξ j₁, ξ j] : Fin 2 → F) :=
        (Finset.prod_subtype (Finset.univ.erase j₁) (fun j => by simp)
          (fun j => Height.mulHeight (![ξ j₁, ξ j] : Fin 2 → F))).symm

theorem exists_pair_affine_height_bound : PairAffineHeightBound := by
  intro N F _ _ hN ξ hξ
  obtain ⟨j₁, h₁⟩ := Function.ne_iff.mp hξ
  have hcard : (Finset.univ.erase j₁).card = N - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
  have hEraseNonempty : (Finset.univ.erase j₁).Nonempty := Finset.card_pos.1 (by omega)
  obtain ⟨j₂, hj₂, hmax⟩ := (Finset.univ.erase j₁).exists_max_image
    (fun j => absoluteLogProjectiveHeight (![ξ j₁, ξ j] : Fin 2 → F)) hEraseNonempty
  refine ⟨j₁, j₂, (Finset.ne_of_mem_erase hj₂).symm, h₁, ?_⟩
  have hd : (0 : ℝ) < (Module.finrank ℚ F : ℝ) := by exact_mod_cast Module.finrank_pos
  have hrel : ∀ {m : ℕ} (x : Fin m → F), x ≠ 0 → relativeMultiplicativeHeight x = Height.mulHeight x := by
    intro m x hx
    rw [NumberField.mulHeight_eq hx]
    rfl
  have hPairNeZero : ∀ j, (![ξ j₁, ξ j] : Fin 2 → F) ≠ 0 := fun j h => h₁ (by simpa using congrFun h 0)
  have hLogSumEq : ∑ j ∈ Finset.univ.erase j₁, Real.log (relativeMultiplicativeHeight (![ξ j₁, ξ j] : Fin 2 → F)) =
      Real.log (∏ j ∈ Finset.univ.erase j₁, Height.mulHeight (![ξ j₁, ξ j] : Fin 2 → F)) := by
    rw [Real.log_prod (fun j _ => Height.mulHeight_ne_zero _)]
    exact Finset.sum_congr rfl fun j _ => by rw [hrel _ (hPairNeZero j)]
  have hsum : absoluteLogProjectiveHeight ξ ≤ ∑ j ∈ Finset.univ.erase j₁, absoluteLogProjectiveHeight (![ξ j₁, ξ j] : Fin 2 → F) := by
    unfold absoluteLogProjectiveHeight
    rw [← Finset.sum_div, hLogSumEq, hrel ξ hξ]
    exact (div_le_div_iff_of_pos_right hd).2
      (Real.log_le_log (Height.mulHeight_pos _) (mul_height_le_prod_pair_heights ξ j₁ h₁))
  calc absoluteLogProjectiveHeight ξ ≤ ∑ j ∈ Finset.univ.erase j₁, absoluteLogProjectiveHeight (![ξ j₁, ξ j] : Fin 2 → F) := hsum
    _ ≤ (Finset.univ.erase j₁).card • absoluteLogProjectiveHeight (![ξ j₁, ξ j₂] : Fin 2 → F) :=
        Finset.sum_le_card_nsmul _ _ _ hmax
    _ = ((N : ℝ) - 1) * absoluteLogProjectiveHeight (![ξ j₁, ξ j₂] : Fin 2 → F) := by
        rw [nsmul_eq_mul, hcard, Nat.cast_sub (by omega), Nat.cast_one]

end ArithmeticCore.Roth2.Subspace2
