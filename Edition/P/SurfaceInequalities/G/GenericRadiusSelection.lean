/- Reading edition
Shows radii can be perturbed below ρ without changing which finitely many values lie under
the threshold, and picks a radius avoiding any finite set, then assembles an imported
statement.
-/

import P.AdditionalResults.D.DualInternalImportBarrel

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.Val.GenericRadiusSelection

open ValuedFunctionFields
open scoped NNReal Classical

theorem stability_of_bounds {s : ℕ} (t : Fin s → ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ m, 0 ≤ m ∧ m < ρ ∧ ∀ ρ', m < ρ' → ρ' ≤ ρ → ∀ l, (t l < ρ' ↔ t l < ρ) := by
  rcases (Finset.univ.filter fun l => t l < ρ).eq_empty_or_nonempty with hS | hS
  · refine ⟨0, le_rfl, hρ, fun ρ' _ h1 l => ⟨fun h => lt_of_lt_of_le h h1, fun h => ?_⟩⟩
    have hl : l ∈ Finset.univ.filter fun l => t l < ρ := by simp [h]
    rw [hS] at hl
    simp at hl
  · obtain ⟨l₀, hl₀, hmax⟩ := (Finset.univ.filter fun l => t l < ρ).exists_max_image t hS
    refine ⟨max 0 (t l₀), le_max_left _ _, max_lt hρ (Finset.mem_filter.1 hl₀).2,
      fun ρ' h0 h1 l => ⟨fun h => lt_of_lt_of_le h h1, fun h => ?_⟩⟩
    exact lt_of_le_of_lt ((hmax l (by simp [h])).trans (le_max_right _ _)) h0

theorem exists_between_not_mem_finite {F : Set ℝ} (hF : F.Finite) {a ρ : ℝ} (h : a < ρ) : ∃ ρ', a < ρ' ∧ ρ' < ρ ∧ ρ' ∉ F := by
  obtain ⟨x, hx, hxF⟩ := ((Set.Ioo_infinite h).sdiff hF).nonempty
  exact ⟨x, hx.1, hx.2, hxF⟩

end ArithmeticCore.BogomolovMiyaokaYauTheory.Val.GenericRadiusSelection

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.Val

open ValuedFunctionFields
open scoped NNReal Classical

theorem radius_perturbation_assembly : PairingSmallStep := by
  intro hSumAux hFormHeight hDiscr hMain k K _ _ _ _ X s b hb β η hη u hfin hlv hVMem
  obtain ⟨hSum, -⟩ := hSumAux k K X s b hb η hη
  obtain ⟨-, -, -, hHeightEq⟩ := hFormHeight k K X s b hb η hη
  rw [hHeightEq u]
  refine hMain k β s b (fun i => fiberResidueSum X (b i) η) u hb.inj hSum ?_ ?_ hlv hVMem
  · intro i j
    rcases eq_or_lt_of_le (zero_le : 0 ≤ β (b i - b j)) with h0 | h0
    · rw [← h0, mul_zero]
      exact zero_le_one
    · by_contra hcon
      replace hcon := not_le.1 hcon
      have hρ : (0 : ℝ) < β (b i - b j) := by exact_mod_cast h0
      have hA : 1 < (β (∑ l with β (b l - b i) < β (b i - b j), fiberResidueSum X (b l) η) : ℝ) * β (b i - b j) := by
        exact_mod_cast hcon
      have hWeightPos : (0 : ℝ) < β (∑ l with β (b l - b i) < β (b i - b j), fiberResidueSum X (b l) η) := by
        refine lt_of_le_of_ne (NNReal.coe_nonneg _) fun h => ?_
        rw [← h, zero_mul] at hA
        exact absurd hA (by norm_num)
      have hinv : 1 / (β (∑ l with β (b l - b i) < β (b i - b j), fiberResidueSum X (b l) η) : ℝ) < β (b i - b j) := by
        rw [div_lt_iff₀ hWeightPos]
        linarith
      obtain ⟨m, hm0, hmLt2, hm⟩ := GenericRadiusSelection.stability_of_bounds (fun l => (β (b l - b i) : ℝ)) hρ
      obtain ⟨ρ', h1, h2, h3⟩ := GenericRadiusSelection.exists_between_not_mem_finite (hfin i) (max_lt hmLt2 hinv)
      have hRhoPos26 : 0 < ρ' := hm0.trans_lt ((le_max_left _ _).trans_lt h1)
      have hgs : auxiliaryImage (valuationReal β) X b 2 η (b i) ρ' < 1 := lt_of_not_ge fun h => h3 ⟨hRhoPos26, h⟩
      have key := (hDiscr k K X s b hb β η hη (b i) ρ' hRhoPos26).1
      have hFilterEq4 : (Finset.univ.filter fun l => (β (b l - b i) : ℝ) < ρ') =
          Finset.univ.filter fun l => β (b l - b i) < β (b i - b j) :=
        Finset.filter_congr fun l _ => (hm ρ' ((le_max_left _ _).trans_lt h1) h2.le l).trans NNReal.coe_lt_coe
      rw [hFilterEq4] at key
      have h4 : 1 < ρ' * β (∑ l with β (b l - b i) < β (b i - b j), fiberResidueSum X (b l) η) :=
        (div_lt_iff₀ hWeightPos).1 ((le_max_right _ _).trans_lt h1)
      linarith
  · intro i ρ
    rcases le_or_gt ρ 0 with hρ | hρ
    · rw [Finset.sum_eq_zero fun l hl =>
        absurd (Finset.mem_filter.1 hl).2 (not_lt.2 (hρ.trans (NNReal.coe_nonneg _)))]
      simp
    · obtain ⟨m, hm0, hmLt2, hm⟩ := GenericRadiusSelection.stability_of_bounds (fun l => (β (b l - b i) : ℝ)) hρ
      obtain ⟨ρ', h1, h2, h3⟩ := GenericRadiusSelection.exists_between_not_mem_finite (hfin i) hmLt2
      have hRhoPos26 : 0 < ρ' := hm0.trans_lt h1
      have hgs : auxiliaryImage (valuationReal β) X b 2 η (b i) ρ' < 1 := lt_of_not_ge fun h => h3 ⟨hRhoPos26, h⟩
      have key := (hDiscr k K X s b hb β η hη (b i) ρ' hRhoPos26).2
      have hFilterEq4 : (Finset.univ.filter fun l => (β (b l - b i) : ℝ) < ρ') =
          Finset.univ.filter fun l => (β (b l - b i) : ℝ) < ρ :=
        Finset.filter_congr fun l _ => hm ρ' h1 h2.le l
      rw [hFilterEq4] at key
      exact_mod_cast key.trans_lt hgs

end ArithmeticCore.BogomolovMiyaokaYauTheory.Val
