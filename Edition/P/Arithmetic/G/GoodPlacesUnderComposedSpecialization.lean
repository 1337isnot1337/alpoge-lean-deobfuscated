/- Reading edition
Uses point coordinates, expansion data and integrality of selected constants to establish
the good place condition for a composed specialization.
-/

import P.Arithmetic.P.PlaceValuesOnCoordinateClosure

noncomputable section

open MvPolynomial ArithmeticCore.V ArithmeticCore.V.SchemeSetting2 NumberField
open ArithmeticCore.ImportedLogarithmicSpecialAck.FinitePlaceCertificateBound ArithmeticCore.ImportedLogarithmicSpecialAck.IntegralRatioFiniteness

namespace ArithmeticCore.PluriformRegularity

theorem finite_place_condition_of_composition : FinitePlaceConditionOfComposition := by
  classical
  intro L K _ _ _ X Δ F N _ _ _ _ s π y T w hc hC hπ hwSpec hT
  obtain ⟨hCBase, a, ha, hCSpec11⟩ := hC
  intro j b l hl hx hr he hlt
  dsimp only [WeightedEquationSystem.toImported] at hl hr he hlt ⊢
  obtain ⟨O, hO⟩ := ImportedLogarithmicSpecialAck.exists_compatible_valuationSubring F N π w.1 (fun a c => w.add_le a c)
  have hsub : ∀ a ∈ O, a ∈ π.A := fun a ha => mem_domain_of_mem_valuation_subring hπ w.1 O hO ha
  have hMemOfLe : ∀ a ∈ π.A, w (π.val a) ≤ 1 → a ∈ O := fun a ha h => (hO a ha).1.2 h
  have hLeOfMem : ∀ a ∈ O, w (π.val a) ≤ 1 := fun a ha => (hO a (hsub a ha)).1.1 ha
  have hLtOfLt : ∀ a, O.valuation a < 1 → w (π.val a) < 1 := fun a ha =>
    (hO a (hsub a ((O.valuation_le_one_iff a).1 ha.le))).2.1 ha
  have hyb : y b ≠ 0 := hc.ne_zero_of_ne_zero hCBase.1 b fun i => (mem_comp_iff.1 (hx i).1).1
  have hRatioMem : ∀ i, y i / y b ∈ O := fun i => by
    obtain ⟨hm, hxSpec⟩ := hx i
    rw [← (hc.coord_ratio_mem_and_val i b hyb).2]
    exact hMemOfLe _ (mem_comp_iff.1 hm).2 (by rwa [comp_val] at hxSpec)
  have hE : ∀ l', aeval X.x (Δ.eqn j l') / X.x b ^ Δ.deg j ∈ s.A ∧
      s.val (aeval X.x (Δ.eqn j l') / X.x b ^ Δ.deg j) = a j l' / y b ^ Δ.deg j := fun l' =>
    hc.homogeneous_div_pow_val (Δ.homogeneous j l') b hyb (hwSpec j l') (ha j l')
  obtain ⟨hInner, hOuter⟩ := mem_comp_iff.1 he
  rw [comp_val] at hlt ⊢
  have hvu : O.valuation (s.val (aeval X.x (Δ.eqn j l) / X.x b ^ Δ.deg j)) < 1 := (hO _ hOuter).2.2 hlt
  have hValLtOne : ∀ l', O.valuation (a j l' / y b ^ Δ.deg j) < 1 := by
    intro l'
    obtain ⟨hrm, hrw⟩ := hr l'
    obtain ⟨hr1, hrMem⟩ := mem_comp_iff.1 hrm
    have hValBound := hMemOfLe _ hrMem (by rwa [comp_val] at hrw)
    have heq : aeval X.x (Δ.eqn j l') / X.x b ^ Δ.deg j =
        aeval X.x (Δ.eqn j l') / aeval X.x (Δ.eqn j l) * (aeval X.x (Δ.eqn j l) / X.x b ^ Δ.deg j) := by
      rw [div_mul_div_cancel₀ hl]
    rw [← (hE l').2, heq, mem_and_val_mul s hr1 hInner, map_mul]
    exact (mul_le_of_le_one_left' ((O.valuation_le_one_iff _).2 hValBound)).trans_lt hvu
  rcases hCSpec11 O (fun c hcMem => hMemOfLe c (hT c hcMem).1 (hT c hcMem).2) j b hyb hRatioMem with
    ⟨l', hl'⟩ | ⟨x', hxPrimeScale, hXBound7⟩
  · exact absurd hl' (not_le.2 (hValLtOne l'))
  have hlProp := hXBound7 l
  rw [← (hE l).2] at hlProp
  set u := s.val (aeval X.x (Δ.eqn j l) / X.x b ^ Δ.deg j) with hUDef7
  have hLevelPos := Δ.levelPos
  have hPowLt : O.valuation x' ^ Δ.level < 1 := pow_lt_one₀ zero_le hxPrimeScale hLevelPos.ne'
  rcases Nat.eq_zero_or_pos (Δ.weight j) with hw0 | hwPos
  · rw [hw0, pow_zero] at hlProp
    exact absurd hlProp (not_le.2 hPowLt)
  have hxMem : x' ∈ O := (O.valuation_le_one_iff x').1 hxPrimeScale.le
  have hxSub := hsub x' hxMem
  have hwx' := place_le_inv_norm_of_lt_one w (hLtOfLt x' hxPrimeScale)
  have key : w (π.val u) ^ Δ.weight j ≤ w (π.val x') ^ Δ.level := by
    by_cases hx0 : x' = 0
    · have hValZero : O.valuation u = 0 := by
        rw [hx0, map_zero, zero_pow hLevelPos.ne'] at hlProp
        exact (pow_eq_zero_iff hwPos.ne').1 (le_antisymm hlProp zero_le)
      rw [(Valuation.zero_iff _).1 hValZero, val_zero4, map_zero, zero_pow hwPos.ne']
      exact pow_nonneg (apply_nonneg w _) _
    have hPowNe : x' ^ Δ.level ≠ 0 := pow_ne_zero _ hx0
    have hDivMem : u ^ Δ.weight j / x' ^ Δ.level ∈ O := by
      rw [← O.valuation_le_one_iff, map_div₀, map_pow, map_pow]
      exact div_le_one_of_le₀ hlProp zero_le
    have hq := hsub _ hDivMem
    calc w (π.val u) ^ Δ.weight j = w (π.val (u ^ Δ.weight j)) := by rw [val_pow_of_mem4 π hOuter, map_pow]
      _ = w (π.val (u ^ Δ.weight j / x' ^ Δ.level)) * w (π.val x') ^ Δ.level := by
          conv_lhs => rw [← div_mul_cancel₀ (u ^ Δ.weight j) hPowNe]
          rw [mem_and_val_mul π hq (pow_mem hxSub _), val_pow_of_mem4 π hxSub, map_mul, map_pow]
      _ ≤ 1 * w (π.val x') ^ Δ.level :=
          mul_le_mul_of_nonneg_right (hLeOfMem _ hDivMem) (pow_nonneg (apply_nonneg w _) _)
      _ = _ := one_mul _
  have hN : (0 : ℝ) < Ideal.absNorm w.maximalIdeal.asIdeal := lt_trans zero_lt_one (one_lt_abs_norm_maximal_ideal3 w)
  calc w (π.val u) ^ Δ.weight j * (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ) ^ Δ.level ≤
        ((Ideal.absNorm w.maximalIdeal.asIdeal : ℝ)⁻¹) ^ Δ.level *
          (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ) ^ Δ.level :=
        mul_le_mul_of_nonneg_right (key.trans (pow_le_pow_left₀ (apply_nonneg w _) hwx' _)) (by positivity)
    _ = 1 := by rw [← mul_pow, inv_mul_cancel₀ hN.ne', one_pow]

end ArithmeticCore.PluriformRegularity
