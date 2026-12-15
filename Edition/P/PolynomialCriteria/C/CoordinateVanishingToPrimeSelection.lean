/- Reading edition
Bounds the cardinalities of enlarged index sets and transfers a uniform coordinate
vanishing bound to prime selection using a squared growth bound.
-/

import P.PolynomialCriteria.E.ExplicitPrimeSelectionRadicalCutoffs
import P.Arithmetic.L.LiftedTowerEstimateAssembly

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.AbcCriteria
open E AuxiliaryTheory MvPolynomial
open E.PositivelyHomogeneous

theorem extended_index_and_relation_card_bounds {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {s a k : ℕ} (hι : Fintype.card ι ≤ a)
    (hκ : Fintype.card κ ≤ a) (hφ : Fintype.card φ ≤ a) (ha : 0 < a) (hak : a ≤ k) (hs : s ≤ k) :
    Fintype.card (ExtendedIndex2 ι φ s) ≤ (4 * s + 2) * a ∧ Fintype.card (RelationIndex κ φ s) ≤ (4 * s + 2) * a ∧
      Fintype.card φ ≤ (4 * s + 2) * a ∧ (4 * s + 2) * a ≤ hSecondCoord k := by
  have hk : 1 ≤ k := ha.trans_le hak
  have hKMulKLePow : k * k ≤ k ^ 8 := (sq k).symm.trans_le (Nat.pow_le_pow_right hk (by norm_num))
  have hKLe : k ≤ k * k := Nat.le_mul_self k
  have hScaledCardLe : s * Fintype.card φ ≤ s * a := Nat.mul_le_mul_left s hφ
  have hsa : s * a ≤ k * k := Nat.mul_le_mul hs hak
  have e : (4 * s + 2) * a = 4 * (s * a) + 2 * a := by ring
  simp only [hSecondCoord, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_unit, e]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> omega

theorem prime_selection_of_coordinate_vanishing : PrimeSelectionOfCoordinateVanishing := by
  intro F hF ι κ φ _ _ _ n s a k hι hκ hφ ha hak hn hnk hsk
  show PrimeSelectionBound ι κ φ n s k (constantH2 (F ((4 * s + 2) * a) s n) k) (constantH2 (F ((4 * s + 2) * a) s n) k)
  set AdjointCharts : ℕ → ℕ := F ((4 * s + 2) * a) s n
  have hIotaLe := hι.trans hak
  have hKappaLe := hκ.trans hak
  have hMapEq41 := hφ.trans hak
  obtain ⟨hι', hκ', hφ', hDvd4⟩ := extended_index_and_relation_card_bounds (κ := κ) hι hκ hφ ha hak hsk
  obtain ⟨-, -, -, hn', hs', hKLe, hkBound5⟩ := cardinality_bounds ι κ φ n s k hIotaLe hKappaLe hMapEq41 hn hnk hsk
  intro J z ρ u g τ γ M hJPos2 hz hρ hu hM hLeJ
  have hH : ConstantTuple2.arithmeticHypotheses s k (constantH2 AdjointCharts k) J z ρ u g τ γ := ⟨hz, hρ, hu⟩
  have hA : 1 ≤ 10 ^ 4 * k ^ 8 := Nat.one_le_iff_ne_zero.2 (by have := Nat.one_le_pow 8 k hkBound5; omega)
  have hCardSuccLe : AdjointCharts (hSecondCoord k) + 1 ≤ constantH2 AdjointCharts k := by
    unfold constantH2 hSecondCoord
    calc AdjointCharts (1000 * k ^ 8) + 1 ≤ 10 ^ 4 * k ^ 8 * (AdjointCharts (1000 * k ^ 8) + 1) := Nat.le_mul_of_pos_left _ hA
      _ ≤ (10 ^ 4 * k ^ 8 * (AdjointCharts (1000 * k ^ 8) + 1)) ^ 2 := Nat.le_self_pow (by norm_num) _
  have hJ' : (((10 ^ 4 * k ^ 8 * (AdjointCharts (hSecondCoord k) + 1)) ^ 2 : ℕ) : ℝ) ≤ J := hJPos2
  have hJPos : (0 : ℝ) < J := lt_of_lt_of_le (by exact_mod_cast (Nat.succ_pos _).trans_le hCardSuccLe) hJPos2
  have hCardLeMulJ : ((AdjointCharts (hSecondCoord k) : ℕ) : ℝ) ≤ weightDenominator k * J := by
    have h1 : ((AdjointCharts (hSecondCoord k) : ℕ) : ℝ) ≤ (constantH2 AdjointCharts k : ℝ) := by exact_mod_cast (Nat.le_succ _).trans hCardSuccLe
    have h2 : (1 : ℝ) ≤ weightDenominator k := by exact_mod_cast (show 1 ≤ weightDenominator k by unfold weightDenominator; omega)
    exact h1.trans (hJPos2.trans (le_mul_of_one_le_left hJPos.le h2))
  obtain ⟨hτ', hRhoBound, hMBound, hFinal⟩ :=
    height_transfer_bounds ι κ φ n s k hIotaLe hKappaLe hMapEq41 hn hnk hsk (constantH2 AdjointCharts k) J z ρ u g τ γ M hJPos hH hM hLeJ
  obtain ⟨q, hq, hMBound3, hTwoLe7, imported_bound_spec⟩ := hF (ExtendedIndex2 ι φ s) (RelationIndex κ φ s) φ n s ((4 * s + 2) * a) (hSecondCoord k) hι' hκ' hφ'
    (Nat.mul_pos (by omega) ha) hDvd4 hn hn' hs' (weightDenominator k * J) (stageChoice s) (fun j f => eval z (u j f)) g (variableWeights n k τ u) (levelWeight3 k γ) (M' s z u M) hCardLeMulJ hτ' hRhoBound hMBound hFinal
  obtain ⟨hrel, hRelSpec⟩ := relation_polys_bound_and_vanishing ι κ φ n s k hIotaLe hKappaLe hMapEq41 hn hnk hsk (constantH2 AdjointCharts k) (AdjointCharts (hSecondCoord k)) J z ρ
    u g τ γ q hJ' hCardSuccLe hH hq hTwoLe7
  obtain ⟨p, hp, hPSpec, hkp, hVanish⟩ := imported_bound_spec (y' n k q J z u) (e' n k q J τ z u) (relationPolys n k τ ρ u)
    (extended_coordinate_height_bounds ι κ φ n s k hIotaLe hKappaLe hMapEq41 hn hnk hsk (constantH2 AdjointCharts k) (AdjointCharts (hSecondCoord k)) J z ρ u g τ γ q hJ' hCardSuccLe hH hq hTwoLe7) hrel hRelSpec
  refine ⟨p, hp, fun hd => hPSpec (Dvd.dvd.mul_left (by unfold M'; exact Dvd.dvd.mul_right hd _) _),
    lt_trans hKLe hkp, ?_⟩
  exact TowerConstants2.assemble_lifted_polynomial_estimate ι κ φ n s k hIotaLe hKappaLe hMapEq41 hn hnk hsk (constantH2 AdjointCharts k) J z ρ u g τ γ q hJPos hH p
    (fun h => hPSpec (Dvd.dvd.mul_right h _)) hVanish

end ArithmeticCore.AbcCriteria
