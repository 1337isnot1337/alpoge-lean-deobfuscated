/- Reading edition
Combines three auxiliary estimates for number field data and a pair of polynomials,
absorbing the resulting numerical error into a lifted growth function.
-/

module
public import P.Consequences.R.RationalDistanceHeightReductions
public import P.Consequences.N.NumberFieldHeightAutomorphismInvariance
public import P.Consequences.N.NumberFieldHeightSubtractionBound
public import P.Consequences.N.NumberFieldHeightNonnegativity

@[expose] public section

namespace ArithmeticResults.HomogeneousMap

open Polynomial StatementData ArithmeticCore.V.Vojta

private theorem auxiliary_count_error_le_lift {G G' : ℕ → ℕ} (hG : Lift G G') (g : ℕ) :
    50 * (g + 1) + 3 * G (g + 40) ≤ G' g := by
  have h₀ := hG.1.thousand_le_iterate g
  have h₀' : 1000 ≤ G^[3] g := hG.1.up h₀ (by norm_num)
  have h₁ : g + 40 ≤ G^[3] g := hG.1.val_add_le (hG.1.le_growth_iterate 2 g) (by omega)
  have h₂ : 3 * G (g + 40) ≤ G^[5] g :=
    hG.1.val_prod_le_add (hG.1.up (i := 3) (by omega) (by norm_num)) (hG.1.growth_le_step h₁)
  have h₃ : 50 * (g + 1) ≤ G^[4] g := hG.1.val_prod_le_add (by omega) (by omega)
  exact hG.le (hG.1.val_add_le (hG.1.up h₃ (by norm_num)) h₂) (by norm_num)

open scoped Classical in
theorem combine_auxiliary_count_estimates : OffCurveHeightReduction := by
  intro G G' hG hSAux hCount hSign g F _ _ τ T p A B hF hT hp hpT hpg hAn hBn hA hB hAB z hz hL
  have hHtLe : ∀ ρ ∈ pointsAndConjugates τ p, ht ρ ≤ g := by
    intro ρ hρ
    rcases Finset.mem_union.mp hρ with h | h <;> obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp h
    · exact hpg i
    · rw [height_automorphism_invariant F τ]
      exact hpg i
  have hR : (pointsAndConjugates τ p).card ≤ 40 := by
    refine (Finset.card_union_le _ _).trans ?_
    have h₁ := Finset.card_image_le (s := (Finset.univ : Finset (Fin 20))) (f := p)
    have h₂ := Finset.card_image_le (s := (Finset.univ : Finset (Fin 20))) (f := fun i => τ (p i))
    simp only [Finset.card_univ, Fintype.card_fin] at h₁ h₂
    omega
  have hN : ((50 * (g + 1) + 3 * G (g + 40) : ℕ) : ℝ) ≤ G' g := by
    exact_mod_cast auxiliary_count_error_le_lift hG g
  refine le_trans ?_ hN
  push_cast
  have hG₁ : (0 : ℝ) ≤ G (g + 40) := Nat.cast_nonneg _
  by_cases hMem214 : z ∈ pointsAndConjugates τ p
  · linarith [hHtLe z hMem214]
  have hg₁ : (g : ℝ) ≤ (g + 40 : ℕ) := by exact_mod_cast (by omega : g ≤ g + 40)
  have hSApplied := hSAux g F hF (g + 40) (pointsAndConjugates τ p) (by omega) (by omega)
    (fun ρ hρ => (hHtLe ρ hρ).trans hg₁) z hMem214
  have hCountApplied := hCount (g + 40) F τ 20 p A B (by omega) (fun i => (hpg i).trans hg₁)
    (hA.mono (by omega)) (hB.mono (by omega)) hAB z (fun i => hT z hz (p i) (hpT i)) hMem214 hL
  have hSignApplied := hSign (g + 40) 10 F A B (by omega) hAn hBn (hA.mono (by omega))
    (hB.mono (by omega)) z (τ z)
  rw [height_automorphism_invariant F τ] at hCountApplied hSignApplied
  set R := pointsAndConjugates τ p
  set E := R \ Finset.univ.image p
  have hsub : Finset.univ.image p ⊆ R := Finset.subset_union_left
  have hcard : (R.card : ℝ) = 20 + E.card := by
    rw [← Finset.card_sdiff_add_card_eq_card hsub,
      Finset.card_image_of_injective _ hp, Finset.card_univ, Fintype.card_fin]
    push_cast
    ring
  have hE : (E.card : ℝ) ≤ 40 := by
    exact_mod_cast (Finset.card_le_card Finset.sdiff_subset).trans hR
  have hdiff : ∑ i, ht (z - p i) ≤ ∑ _i : Fin 20, (ht z + (g + 1)) :=
    Finset.sum_le_sum fun i _ => by
      linarith [height_sub_le2 F z (p i), hpg i, Real.log_two_lt_d9]
  have hSumHtLe : ∑ ρ ∈ E, ht (z - ρ) ≤ ∑ rho12 ∈ E, (ht z + (g + 1)) :=
    Finset.sum_le_sum fun ρ hρ => by
      linarith [height_sub_le2 F z ρ, hHtLe ρ (Finset.sdiff_subset hρ), Real.log_two_lt_d9]
  clear_value E R
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_ofNat] at hdiff hSumHtLe
  rw [hcard] at hSApplied
  push_cast at hSApplied hSignApplied
  have hh := height_nonneg23 F z
  have hε : 1 / ((g : ℝ) + 40 + 1) * ht z ≤ 1 / 2 * ht z :=
    mul_le_mul_of_nonneg_right
      (one_div_le_one_div_of_le (by norm_num) (by linarith [(g.cast_nonneg : (0 : ℝ) ≤ g)])) hh
  have hCardMul : (E.card : ℝ) * ((g : ℝ) + 1) ≤ 40 * ((g : ℝ) + 1) :=
    mul_le_mul_of_nonneg_right hE (by positivity)
  linarith

end ArithmeticResults.HomogeneousMap
