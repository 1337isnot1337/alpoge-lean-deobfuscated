/- Reading edition
Proves that Witt vanishing, prime selection, and nonsingular modular lifting combine to
give small homogeneous relations from modular membership data, under the stated lifting of
growth functions.
-/

import P.NumberFields.M.ModularRelationAuxiliaryEstimates
import P.Arithmetic.T.TransferCertificateGrowthAssembly

noncomputable section
namespace ArithmeticCore.NumberFields.Constants2.ExplicitInequalities2
open NumberField Module ArithmeticCore.V
open ArithmeticCore.V.Vojta (Good Lift)
open ArithmeticCore.V.QuotientClosure (hasSmallHomogeneousRelation)
open ArithmeticCore.V.Vojta.TransferCertificate.FixedDegree4 (HomogeneousExponent card_fixed_degree_exponent_le)
open ArithmeticCore.ExtendedVars.CombinedExplicitBoundsForm.TransferCertificate.TransferCertificateAssembly (add_le_later_iterate mul_le_later_iterate pow_le_later_iterate growth_le_later_iterate factorial_le_later_iterate constant_le_own_iterate)
open ArithmeticCore.NumberFields.Constants2.ExplicitInequalities2.AuxiliaryParameterBounds2 (auxiliary_parameter_estimate)
open Fintype (card)

set_option maxHeartbeats 800000 in
theorem vanishing_to_modular_relation : vanishingToModularRelation := by
  intro hEstimates cancel G G' hL wide algebra short bound γ α β σ _ _ _ _ den num e u n k a a' κ E g r hn hsize hden hnum
    hgr
  classical
  have hG : Good G := hL.1
  have hg : 1 ≤ g := by
    rcases Nat.eq_zero_or_pos g with h | h
    · subst h
      norm_num at hgr
    · exact h
  have hOneLeG : (1 : ℝ) ≤ g := by exact_mod_cast hg
  have hg0 : (0 : ℝ) < g := by linarith
  set μ := HomogeneousExponent σ κ with hμ
  obtain ⟨c₀, hcZeroBound, hc₀⟩ := algebra g n k a a' κ E hn
  set m := card μ with hm
  set cs := G m with hcs
  set W := κ * k + cs + 2 with hW
  set Γ := 2 * g * (c₀ * k + a' * (W + 1) + 1) with hΓ
  set h := g * g + g + 4 with hh
  set k' := G (g + n + k + a + a' + κ + E + Γ) + (c₀ * k + 4 + E * (G g * (k + 1)) + 2 * W + cs + k +
    G g * (k + 1) + m * (W + cs) + m.factorial + h) with hk'
  have hkPos : 0 < k' := by
    have := hG.add_two_le_growth (g + n + k + a + a' + κ + E + Γ)
    omega
  obtain ⟨ρ', hRhoPos2, hRhoAux⟩ := wide (AuxiliaryRelationVar α β μ) (β ⊕ Unit ⊕ μ × μ) n 3 k' hn hkPos
  set N := card (AuxiliaryRelationVar α β μ) + card (β ⊕ Unit ⊕ μ × μ) + n + 3 + k' with hN
  have hgLeIter : g ≤ G^[0] g := le_rfl
  have ln : n ≤ G^[0] g := by show n ≤ g; omega
  have hkLe : k ≤ G^[0] g := by show k ≤ g; omega
  have la : a ≤ G^[0] g := by show a ≤ g; omega
  have la' : a' ≤ G^[0] g := by show a' ≤ g; omega
  have hKappaLeIter : κ ≤ G^[0] g := by show κ ≤ g; omega
  have lE : E ≤ G^[0] g := by show E ≤ g; omega
  have lα : card α ≤ G^[0] g := by show card α ≤ g; omega
  have hCardBetaLe : card β ≤ G^[0] g := by show card β ≤ g; omega
  have hCardSigmaLe : card σ ≤ G^[0] g := by show card σ ≤ g; omega
  have l1 : 1 ≤ G^[0] g := hg
  have hTwoLeIter : 2 ≤ G^[2] g := constant_le_own_iterate hG 2
  have hThreeLeIter : 3 ≤ G^[3] g := constant_le_own_iterate hG 3
  have hFourLe : 4 ≤ G^[4] g := constant_le_own_iterate hG 4
  have lm : m ≤ G^[2] g := (card_fixed_degree_exponent_le σ κ).trans (pow_le_later_iterate hG (add_le_later_iterate (l := 1) hG hKappaLeIter l1) hCardSigmaLe)
  have lcs : cs ≤ G^[3] g := growth_le_later_iterate hG lm
  have hSumLe : g + n + k + a + a' + κ + E ≤ G^[6] g :=
    add_le_later_iterate hG (add_le_later_iterate (l := 5) hG (add_le_later_iterate (l := 4) hG (add_le_later_iterate (l := 3) hG (add_le_later_iterate (l := 2) hG
      (add_le_later_iterate (l := 1) hG hgLeIter ln) hkLe) la) la') hKappaLeIter) lE
  have hcZeroLe : c₀ ≤ G^[7] g := hcZeroBound.trans (growth_le_later_iterate hG hSumLe)
  have hcZeroMulKLe : c₀ * k ≤ G^[8] g := mul_le_later_iterate hG hcZeroLe hkLe
  have hWLe : W ≤ G^[5] g := add_le_later_iterate hG (add_le_later_iterate (l := 4) hG (mul_le_later_iterate (l := 1) hG hKappaLeIter hkLe) lcs) hTwoLeIter
  have hGammaLe : Γ ≤ G^[11] g :=
    mul_le_later_iterate hG (mul_le_later_iterate (l := 3) hG hTwoLeIter hgLeIter) (add_le_later_iterate (l := 10) hG (add_le_later_iterate (l := 9) hG hcZeroMulKLe
      (mul_le_later_iterate (l := 7) hG la' (add_le_later_iterate (l := 6) hG hWLe l1))) l1)
  have hGLeIter : G g ≤ G^[1] g := growth_le_later_iterate hG hgLeIter
  have solve_for_b : k + 1 ≤ G^[1] g := add_le_later_iterate hG hkLe l1
  have hGgMulKSuccLe : G g * (k + 1) ≤ G^[2] g := mul_le_later_iterate hG hGLeIter solve_for_b
  have hhLe : h ≤ G^[5] g := add_le_later_iterate hG (add_le_later_iterate (l := 2) hG (mul_le_later_iterate (l := 1) hG hgLeIter hgLeIter) hgLeIter) hFourLe
  have hWAddCsLe : W + cs ≤ G^[6] g := add_le_later_iterate hG hWLe lcs
  have hTotalLe : c₀ * k + 4 + E * (G g * (k + 1)) + 2 * W + cs + k + G g * (k + 1) + m * (W + cs) + m.factorial + h ≤
      G^[17] g :=
    add_le_later_iterate hG (add_le_later_iterate (l := 16) hG (add_le_later_iterate (l := 15) hG (add_le_later_iterate (l := 14) hG (add_le_later_iterate (l := 13) hG
      (add_le_later_iterate (l := 12) hG (add_le_later_iterate (l := 11) hG (add_le_later_iterate (l := 10) hG (add_le_later_iterate (l := 9) hG hcZeroMulKLe hFourLe)
        (mul_le_later_iterate (l := 3) hG lE hGgMulKSuccLe)) (mul_le_later_iterate (l := 6) hG hTwoLeIter hWLe)) lcs) hkLe) hGgMulKSuccLe)
      (mul_le_later_iterate (l := 7) hG lm hWAddCsLe)) (factorial_le_later_iterate (l := 3) hG lm)) hhLe
  have hkPrimeLe : k' ≤ G^[18] g :=
    add_le_later_iterate hG (growth_le_later_iterate (l := 13) hG (add_le_later_iterate (l := 12) hG hSumLe hGammaLe)) hTotalLe
  have hCardVar : card (AuxiliaryRelationVar α β μ) = card α + card β + (3 + (m + m * (m * 2))) := by
    simp only [AuxiliaryRelationVar, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, hm]
  have hCardSum : card (β ⊕ Unit ⊕ μ × μ) = card β + (1 + m * m) := by
    simp only [Fintype.card_sum, Fintype.card_unit, Fintype.card_prod, hm]
  have hMuExtendedCardLe : card (AuxiliaryRelationVar α β μ) ≤ G^[7] g := by
    rw [hCardVar]
    exact add_le_later_iterate hG (add_le_later_iterate (l := 1) hG lα hCardBetaLe) (add_le_later_iterate (l := 6) hG hThreeLeIter (add_le_later_iterate (l := 5) hG lm
      (mul_le_later_iterate (l := 4) hG lm (mul_le_later_iterate (l := 3) hG lm hTwoLeIter))))
  have hUnitSumCardLe : card (β ⊕ Unit ⊕ μ × μ) ≤ G^[5] g := by
    rw [hCardSum]
    exact add_le_later_iterate hG hCardBetaLe (add_le_later_iterate (l := 4) hG l1 (mul_le_later_iterate (l := 3) hG lm lm))
  have hNLe : N ≤ G^[19] g :=
    add_le_later_iterate hG (add_le_later_iterate (l := 10) hG (add_le_later_iterate (l := 9) hG (add_le_later_iterate (l := 8) hG hMuExtendedCardLe hUnitSumCardLe) ln) hThreeLeIter) hkPrimeLe
  have hGNLe : G N ≤ G^[20] g := growth_le_later_iterate hG hNLe
  have hGhLe : G h ≤ G^[6] g := growth_le_later_iterate hG hhLe
  have hCsLe : 2 * g * (cs + 1) ≤ G' g := hL.le (mul_le_later_iterate (l := 5) hG (mul_le_later_iterate (l := 3) hG hTwoLeIter hgLeIter) (add_le_later_iterate (l := 4) hG lcs l1))
    (by norm_num)
  have hL2 : G h * G N ≤ G' g := hL.le (mul_le_later_iterate (l := 21) hG hGhLe hGNLe) (by norm_num)
  have hOneLeGh : 1 ≤ G h := (hG.add_two_le_growth h).trans' (by omega)
  have hGNNonneg : (0 : ℝ) ≤ G N := Nat.cast_nonneg _
  have hRhoPrimePos : 0 < ρ' := by
    by_contra hle
    have := mul_nonpos_of_nonneg_of_nonpos hGNNonneg (not_lt.1 hle)
    linarith
  have hOneLeGhReal : (1 : ℝ) ≤ G h := by exact_mod_cast hOneLeGh
  have hDenomPos : (0 : ℝ) < 2 * g * (cs + 1) := by positivity
  set ρ : ℝ := min (min 1 (1 / (2 * g * (cs + 1)))) (ρ' / G h) with hρ
  have hRhoPos : 0 < ρ := lt_min (lt_min one_pos (by positivity)) (div_pos hRhoPrimePos (by linarith))
  have hRhoLeOne : ρ ≤ 1 := (min_le_left _ _).trans (min_le_left _ _)
  have hRhoMulLe : ρ * (2 * g * (cs + 1)) ≤ 1 := by
    have := mul_le_mul_of_nonneg_right ((min_le_left _ _).trans (min_le_right _ _) : ρ ≤ 1 / (2 * g * (cs + 1)))
      hDenomPos.le
    rwa [one_div_mul_cancel hDenomPos.ne'] at this
  have hRhoGhLe : ρ * G h ≤ ρ' := by
    have := mul_le_mul_of_nonneg_right (min_le_right _ _ : ρ ≤ ρ' / G h) (by linarith : (0 : ℝ) ≤ G h)
    rwa [div_mul_cancel₀ _ (by linarith)] at this
  have hRhoLe : ρ ≤ ρ' := by nlinarith
  have hOneLeGPrime : (1 : ℝ) ≤ G' g := by
    have : (2 * g * (cs + 1) : ℕ) ≤ G' g := hCsLe
    have h2 : (1 : ℝ) ≤ ((2 * g * (cs + 1) : ℕ) : ℝ) := by exact_mod_cast (Nat.mul_pos (Nat.mul_pos two_pos hg) (Nat.succ_pos cs))
    exact h2.trans (by exact_mod_cast this)
  have hGNLeGPrime : G N ≤ G' g := (Nat.le_mul_of_pos_left _ (by omega)).trans hL2
  refine ⟨ρ, ?_, ?_⟩
  ·
    have hGPrimeNonneg : (0 : ℝ) ≤ G' g := by linarith
    rw [hρ, mul_min_of_nonneg _ _ hGPrimeNonneg, mul_min_of_nonneg _ _ hGPrimeNonneg]
    refine le_min (le_min (by linarith) ?_) ?_
    · rw [mul_one_div, le_div_iff₀ hDenomPos, one_mul]
      exact_mod_cast hCsLe
    · rw [← mul_div_assoc, le_div_iff₀ (by linarith), one_mul]
      have h1 : ((G h * G N : ℕ) : ℝ) ≤ G' g := by exact_mod_cast hL2
      push_cast at h1
      have h2 := mul_le_mul_of_nonneg_left hRhoPos2 (by linarith : (0 : ℝ) ≤ G h)
      nlinarith
  intro F _ _ J γ' c z τ M hP hγ' hJBound hJSpec
  have hJNonneg : 0 ≤ J := by
    have h1 := ((hEstimates F).2 (G' g)).1
    exact (pos_of_mul_pos_right (lt_of_lt_of_le one_pos (h1.trans hP.transferCost)) hRhoPos.le).le
  have hr₀ : (1 / g : ℝ) * g = 1 := one_div_mul_cancel hg0.ne'
  have hr₀r : (1 / g : ℝ) ≤ r := by rw [div_le_iff₀ hg0]; linarith [mul_comm (g : ℝ) r]
  obtain ⟨H, hH, hhom, hSelection, hEval⟩ := auxiliary_parameter_estimate hEstimates cancel hG bound short den num e u n k a a' κ E g c₀ W Γ
    k' (G' g) (1 / g) ρ ρ' hn hg hden hnum (by omega) (by omega) hc₀ rfl rfl le_rfl hRhoAux (by exact_mod_cast hOneLeGPrime)
    hGNLeGPrime hRhoPos hRhoLeOne hRhoMulLe hRhoGhLe hRhoLe hr₀ F J γ' c z τ M hP hγ' hJBound hJSpec
  exact ⟨H, hH, hhom, fun i => (hSelection i).trans (mul_le_mul_of_nonneg_right hr₀r hJNonneg), hEval⟩

end ArithmeticCore.NumberFields.Constants2.ExplicitInequalities2
