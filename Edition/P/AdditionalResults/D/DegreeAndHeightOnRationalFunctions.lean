/- Reading edition
Studies the degree function on rational functions over algebraic numbers, showing
constants have degree zero, inversion preserves it, sums and products are subadditive, and
homogeneous evaluations scale height by degree.
-/

import P.AdditionalResults.S.SingularZerosOfBinaryForms
import P.AdditionalResults.P.PlaceOrdersOfProjectivePointsAndCurves
import P.AdditionalResults.W.WronskianHeightInequalities
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace SupplementaryConditions.TraceForms.U
open MvPolynomial Matrix
open Filter hiding map map_map map_id map_one map_mul map_add map_zero map_injective map_neg map_inv map_div map_smul
open E291425 (Qbar ArithmeticCompatibleForms CoordDual)
open SupplementaryConditions.ThetaHeights (Support2 IsRelAlgClosed2 SpecializationProperty)
open scoped Classical
open E291425 (indexWeight IndexSet)
abbrev Φ : Type := RatFunc Qbar
instance : E291425.OneVariableFunctionField Qbar Φ := E291425.of_adjoin_eq_top RatFunc.transcendental_X RatFunc.adjoin_X
def encoding_of_combined_input : Fin 2 → Φ := ![RatFunc.X, 1]
theorem basePoint_ne_zero2 : encoding_of_combined_input ≠ 0 := fun h => one_ne_zero (congrFun h 1)
theorem eq_zero_of_aeval_basePoint {G : ArithmeticCompatibleForms Qbar 1} {d : ℕ} (h : G.IsHomogeneous d) (z : aeval encoding_of_combined_input G = 0) : G = 0 := by
  rw [← Polynomial.homogenize_eq_of_isHomogeneous h rfl, transcendental_iff.1 RatFunc.transcendental_X _
    ((comp_aeval_apply _ (Polynomial.aeval RatFunc.X) G).trans ((congrArg (aeval · G) (funext fun i => by
      fin_cases i <;> simp [encoding_of_combined_input])).trans z)), Polynomial.homogenize_zero]
theorem height_eval_homogeneous_eq {ι : Type} [Fintype ι] {G : ι → ArithmeticCompatibleForms Qbar 1} {m : ℕ} (h : ∀ i, (G i).IsHomogeneous m)
    (z : ∀ t, (∀ i, eval t (G i) = 0) → t = 0) : E291425.ht Qbar (fun i => aeval encoding_of_combined_input (G i)) = m * E291425.ht Qbar encoding_of_combined_input := by
  have : ∀ v : IndexSet Qbar Φ, v.placeOrder3 (fun i => aeval encoding_of_combined_input (G i)) = m * v.placeOrder3 encoding_of_combined_input := fun v => by
    obtain ⟨x, hx⟩ := v.exists_lift_of_ne_zero basePoint_ne_zero2
    obtain ⟨i, hi⟩ := not_forall.1 fun h => hx.1 (z x h)
    exact IndexSet.minOrd_eq_of_attained (i := i) (fun j => ((IndexSet.vanishes_iff_zero_or_le_order (h j)).1 (v.vanishesToOrder_zero encoding_of_combined_input _)).mono (add_zero _).ge)
      fun k => hi ((hx.vanishes_iff_zero_or_le_order (h i)).1 ((IndexSet.vanishes_iff_zero_or_le_order (h i)).2 k))
  simp only [E291425.ht, this, ← mul_neg]
  exact ((AddMonoidHom.mulLeft (m : ℤ)).map_finsum (E291425.support_neg_finite encoding_of_combined_input)).symm
theorem degree_algebraMap_eq_zero (c : Qbar) : indexWeight Qbar (algebraMap Qbar Φ c) = 0 := by
  simpa [-RatFunc.algebraMap_eq_C] using (E291425.finsum_pos_part_ord_eq_degree (k := Qbar) (algebraMap Qbar Φ c)).symm
theorem degree_one_eq_zero : indexWeight Qbar (1 : Φ) = 0 := map_one (algebraMap Qbar Φ) ▸ degree_algebraMap_eq_zero 1
theorem degree_inv_eq (u : Φ) : indexWeight Qbar u⁻¹ = indexWeight Qbar u := by
  have := E291425.finsum_pos_part_ord_eq_degree (k := Qbar) u⁻¹
  simp only [IndexSet.order_inv2, E291425.finsum_neg_part_ord_eq_degree] at this
  exact_mod_cast this.symm
theorem ht_vec_one_eq_indexWeight (u : Φ) : E291425.ht Qbar ![u, 1] = indexWeight Qbar u :=
  le_antisymm (by simpa [degree_one_eq_zero] using E291425.height_le_sum_degree_ratios (k := Qbar) ![u, 1] (j := 1) one_ne_zero)
    (by simpa using E291425.degree_ratio_le_height (k := Qbar) ![u, 1] 0 1)
theorem height_basePoint_pos : 0 < E291425.ht Qbar encoding_of_combined_input := (Nat.cast_pos.2 (E291425.index_weight_pos_of_transcendental RatFunc.transcendental_X)).trans_eq (ht_vec_one_eq_indexWeight _).symm
theorem height_le_sum_weights (u w : Φ) : E291425.ht Qbar ![1, u, w] ≤ indexWeight Qbar u + indexWeight Qbar w := by
  simpa [degree_one_eq_zero, Fin.sum_univ_succ] using E291425.height_le_sum_degree_ratios (k := Qbar) ![1, u, w] (j := 0) one_ne_zero
theorem multiIndexWeight_add (u w : Φ) : indexWeight Qbar (u + w) ≤ indexWeight Qbar u + indexWeight Qbar w := by
  exact_mod_cast (E291425.degree_le_height_of_pole_bound (k := Qbar) (y := ![1, u, w]) (u := u + w) (j := 0) fun h => ⟨one_ne_zero, fun v _ => by
    simpa using (v.ordGe_iff_le_ord h).1 ((v.ordGe_minOrd ![1, u, w] 1).add (v.ordGe_minOrd ![1, u, w] 2))⟩).trans (height_le_sum_weights u w)
theorem indexWeight_mul_le (u w : Φ) : indexWeight Qbar (u * w) ≤ indexWeight Qbar u + indexWeight Qbar w := by
  have := (E291425.degree_ratio_le_height (k := Qbar) ![1, u, w⁻¹] 1 2).trans (height_le_sum_weights u w⁻¹)
  rw [degree_inv_eq, show ![1, u, w⁻¹] 1 / ![1, u, w⁻¹] 2 = u * w from div_inv_eq_mul u w] at this
  exact_mod_cast this

end SupplementaryConditions.TraceForms.U
