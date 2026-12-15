/- Reading edition
Combines polynomial degree and auxiliary estimates with an explicit bound by five growth
iterations to obtain a lifted bound for polynomial divisors.
-/

module
public import P.Consequences.P.PolynomialHeightAndGapEstimateInputs

@[expose] public section

noncomputable section

namespace ArithmeticResults.HomogeneousMap

open Polynomial StatementData ArithmeticCore.V.Vojta

private theorem divisor_error_le_fifth_iterate {G : ℕ → ℕ} (h : Good G) (g : ℕ) :
    2 ^ g * (2 * (g + 1) * g + 2) ≤ G^[5] g := by
  have h₁ : g + 2 ≤ G^[1] g := by
    rw [Function.iterate_one]
    exact h.add_two_le_growth g
  have ha : 2 * (g + 1) ≤ G^[2] g := h.val_prod_le_add (by omega) (by omega)
  have hb : 2 * (g + 1) * g ≤ G^[3] g := h.val_prod_le_add ha (h.up (h.le_growth_iterate 1 g) (by norm_num))
  have hc : 2 * (g + 1) * g + 2 ≤ G^[4] g :=
    h.val_add_le hb (h.up (show 2 ≤ G^[1] g by omega) (by norm_num))
  exact h.val_prod_le_add (h.up (h.two_pow_le_growth (h.le_growth_iterate 1 g)) (by norm_num)) hc

theorem derive_polynomial_divisor_bound : MonicDivisorHeightReduction := by
  intro G G' hG hGMono hHeightBound g F _ _ P Q hP hPb hQ hQP
  have hQDegLe : Q.natDegree ≤ g := (natDegree_le_of_dvd hQP hP).trans hPb.1
  refine ⟨hQDegLe.trans (hG.le (i := 0) le_rfl (by norm_num)), fun k ↦ ?_⟩
  let L := Q.SplittingField
  have : NumberField L := NumberField.of_module_finite F L
  have hsplit := SplittingField.splits Q
  have hQMapMonic : (Q.map (algebraMap F L)).Monic := hQ.map _
  have hroots : ∀ r ∈ (Q.map (algebraMap F L)).roots, ht r ≤ 2 * ((g : ℝ) + 1) * g + 1 := by
    intro r hr
    have hQRoot : aeval r Q = 0 := by
      rw [mem_roots hQMapMonic.ne_zero, IsRoot.def] at hr
      rwa [aeval_def, eval₂_eq_eval_map]
    have hPRoot : aeval r P = 0 := by
      obtain ⟨c, rfl⟩ := hQP
      simp [hQRoot]
    exact hGMono F L P g g r hP hPb.1 hPb.2 hPRoot
  have hcoeff := hHeightBound L _ _ (by positivity) hroots k
  rw [← hsplit.eq_prod_roots_of_monic hQMapMonic, coeff_map, height_algebraMap_eq] at hcoeff
  have hcard : (Q.map (algebraMap F L)).roots.card ≤ g := by
    rw [← hsplit.natDegree_eq_card_roots, natDegree_map]
    exact hQDegLe
  have hGBound : 2 ^ g * (2 * (g + 1) * g + 2) ≤ G' g :=
    hG.le (divisor_error_le_fifth_iterate hG.1 g) (by norm_num)
  calc ht (Q.coeff k)
      ≤ 2 ^ (Q.map (algebraMap F L)).roots.card * (2 * ((g : ℝ) + 1) * g + 1 + 1) := hcoeff
    _ ≤ 2 ^ g * (2 * ((g : ℝ) + 1) * g + 2) := by
      rw [add_assoc, one_add_one_eq_two]
      gcongr
      norm_num
    _ ≤ G' g := by exact_mod_cast hGBound

end ArithmeticResults.HomogeneousMap
