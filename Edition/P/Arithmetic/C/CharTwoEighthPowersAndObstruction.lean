/- Reading edition
Shows equal eighth powers coincide in characteristic two, bounds coordinates by the first
pair maximum, and combines decay, polynomial and growth statements into the obstruction
result.
-/

import P.Arithmetic.L.LogDerivativeShiftStatements
import P.Arithmetic.R.ResidueFieldDirectionValuations

noncomputable section
namespace ArithmeticCore.GaussNorm
open Classical ArithmeticCore.ValuationComplexes ArithmeticCore.PadicCubicGrowth

theorem eq_of_pow_eight_eq_char_two {κ : Type} [Field κ] (two : (2 : κ) = 0) {x y : κ} (e : x ^ 8 = y ^ 8) : x = y :=
  sub_eq_zero.1 (pow_eq_zero_iff (by norm_num : 8 ≠ 0) |>.1 (by c2 two, e))
theorem val_le_first_pair_max {F : Type} [Field F] {w : Valuation F Γ} {c : Fin 4 → F} (h : ¬ ExistsOcticWithUniqueSingularRoot.e721402 w c < 1) (i : Fin 4) :
    w (c i) ≤ max (w (c 0)) (w (c 1)) := by
  refine le_of_not_gt fun b => h ?_
  have b' := b.trans_le (coord_valuation_le_max w c i)
  exact (div_lt_one₀ (zero_le'.trans_lt b')).2 b'

theorem obstruction_of_decay_poly_growth (p1 : Statement2.NoSmallSelectedBlock) (p2 : Statement2.BalancedCaseBound) (hg : Statement2.Good) : Statement2.shiftEighthRootLocated := by
  rintro K F _ _ _ _ _ _ D S a ζ X hK6 exceptionRateNNReal h2 hζ hs - hN hd hO hk hEstimate13 t0 hTLeL s0 sd ⟨w, hw, he⟩
  haveI : CharZero F := (RingHom.charZero_iff (algebraMap K F).injective).1 inferInstance
  have hMapZetaPow : algebraMap K F ζ ^ 8 = -1 := by rw [← map_pow, hζ, map_neg, map_one]
  have sampleDegrees := hs.ne 3
  have hDeltaLe4 : ∀ v : Valuation F Γ, 0 < v (a 3) := fun v => zero_lt_iff.2 (v.ne_zero_iff.2 sampleDegrees)
  have card_basis_le_generator_count : ∀ {c : K}, ‖c‖ ≤ 1 → S.projectedUnitValuation (algebraMap K F c) ≤ 1 := fun {c} h => by
    simpa using (hN c 1).2 (by simpa using h)
  have hBaseSmall : ∀ {c : K}, S.projectedUnitValuation (algebraMap K F c) < 1 ↔ ‖c‖ < 1 := fun {c} => by
    rw [← not_le, ← not_le, not_iff_not]; simpa using hN 1 c
  have t1 : S.projectedUnitValuation (a 1 / a 3) = 1 := he.eq_one_iff_eq_one.2 (gauss_valuation_parameter_eq_one hw)
  have eventually_low_gap_top : ∀ c : K, ¬ S.projectedUnitValuation (a 1 / a 3 - algebraMap K F c) < 1 := fun c b => by
    have := hw.2 (Polynomial.X - Polynomial.C c)
    rw [map_sub, Polynomial.aeval_X, Polynomial.aeval_C] at this
    refine (he.lt_one_iff_lt_one.1 b).not_ge ?_
    rw [this]
    refine le_trans ?_ (Finset.le_sup (b := 1) (by simp))
    simp
  obtain ⟨d, hdNonneg⟩ : ∃ d, S.w d (a 1 / a 3) < 1 := by
    by_contra b
    obtain ⟨c, hc⟩ := S.regular (a 1 / a 3)⁻¹ fun d => by
      rw [map_inv₀]; exact inv_le_one_of_one_le₀ (le_of_not_gt fun z => b ⟨d, z⟩)
    have c1 : S.projectedUnitValuation (algebraMap K F c) = 1 := by
      rw [Valuation.map_sub_swap] at hc
      rw [S.projectedUnitValuation.map_eq_of_sub_lt (by rwa [map_inv₀, t1, inv_one]), map_inv₀, t1, inv_one]
    have c0 : algebraMap K F c ≠ 0 := fun z => by simp [z] at c1
    have prodB := div_ne_zero (hs.ne 1) sampleDegrees
    refine eventually_low_gap_top c⁻¹ ?_
    rw [map_inv₀, show a 1 / a 3 - (algebraMap K F c)⁻¹ =
      -(((a 1 / a 3)⁻¹ - algebraMap K F c) * (a 1 / a 3) * (algebraMap K F c)⁻¹) by
        generalize a 1 / a 3 = t at prodB; field_simp; ring,
      Valuation.map_neg, map_mul, map_mul, t1, map_inv₀ S.projectedUnitValuation, c1, inv_one, mul_one, mul_one]
    exact hc
  obtain ⟨u0, hLeMul3⟩ : S.w d (a 0) = S.w d (a 3) ∧ S.w d (a 2) = S.w d (a 3) := by
    have hNormHeight2 := (p1 K F D _ _ a _ X (dir_lt_one_of_base_lt_one S d base_two_lt_one) hMapZetaPow hs (hO d)).1
    have wz : S.w d (algebraMap K F ζ) = 1 := (pow_eq_one_iff_of_nonneg zero_le' (by norm_num : 8 ≠ 0)).1 (by
      rw [← map_pow, hMapZetaPow, Valuation.map_neg, map_one])
    rw [map_div₀, div_lt_one₀ (hDeltaLe4 _)] at hdNonneg
    have b1 : S.w d (a 3) ≤ max (S.w d (a 0)) (S.w d (a 1)) := val_le_first_pair_max (hNormHeight2 (0, false)) 3
    have b2 : S.w d (a 0) ≤ max (S.w d (a 1)) (S.w d (a 3)) := val_le_first_pair_max (hNormHeight2 (1, true)) 2
    have first_index_card_le_two_pow_T : S.w d (a 2) ≤ max (S.w d (a 1)) (S.w d (a 3)) := val_le_first_pair_max (hNormHeight2 (1, true)) 3
    have first_construction_cost_le_size : S.w d (algebraMap K F ζ * a 3) ≤ max (S.w d (a 2)) (S.w d (algebraMap K F ζ * a 1)) :=
      val_le_first_pair_max (hNormHeight2 (2, true)) 3
    rw [map_mul, map_mul, wz, one_mul, one_mul] at first_construction_cost_le_size
    rw [max_eq_right hdNonneg.le] at b2 first_index_card_le_two_pow_T
    exact ⟨le_antisymm b2 ((le_max_iff.1 b1).resolve_right hdNonneg.not_ge),
      le_antisymm first_index_card_le_two_pow_T ((le_max_iff.1 first_construction_cost_le_size).resolve_right hdNonneg.not_ge)⟩
  have exists_approx_zero : ∀ i, S.projectedUnitValuation (a i) = S.projectedUnitValuation (a 3) := fun i => by
    fin_cases i
    · exact le_antisymm (base_indicator_le_of_direction_le2 S d u0.le) (base_indicator_le_of_direction_le2 S d u0.ge)
    · rwa [map_div₀, div_eq_one_iff_eq (hDeltaLe4 _).ne'] at t1
    · exact le_antisymm (base_indicator_le_of_direction_le2 S d hLeMul3.le) (base_indicator_le_of_direction_le2 S d hLeMul3.ge)
    · rfl
  have top : ∀ v : Valuation F Γ, (∀ i, v (a i) = v (a 3)) → ∀ i, v (a i) = n746359 v a := fun v h i => by
    obtain ⟨j, hj⟩ := exists_coord_valuation_eq_max v a
    rw [← hj, h, h j]
  have all := top _ exists_approx_zero
  have one : ∀ i, S.projectedUnitValuation (a i / a 3) = 1 := fun i => by rw [map_div₀, exists_approx_zero, div_self (hDeltaLe4 _).ne']
  have nd : ∀ i j, ‖exceptionRateNNReal j - exceptionRateNNReal i‖ ≤ max ‖exceptionRateNNReal j‖ ‖exceptionRateNNReal i‖ := fun i j => by
    rw [sub_eq_add_neg, ← norm_neg (exceptionRateNNReal i)]; exact IsUltrametricDist.norm_add_le_max _ _
  obtain ⟨hMapConstNe, hundred_le_lam⟩ : algebraMap K F hK6 ≠ 0 ∧ ¬ (‖exceptionRateNNReal 1‖ < 1 ∧ ‖exceptionRateNNReal 2‖ < 1) := by
    obtain ⟨e, heBound2⟩ := hg K F D S (Finset.univ.image a) (by simpa using hs.ne) hd
    have cmp : ∀ {g : F}, secondaryOrder (S.w e g) = 0 → S.w e g = S.projectedUnitValuation g := fun {g} h => by
      rcases eq_or_ne g 0 with rfl | hStepAux5
      · simp
      · have b1 := (S.w e).ne_zero_iff.2 hStepAux5
        have b2 := S.projectedUnitValuation.ne_zero_iff.2 hStepAux5
        exact le_antisymm ((le_iff_dim_lt_or_eq_and_order_ge2 b1 b2).2 (Or.inr ⟨S.size _ _, by rw [h, S.real2]⟩))
          ((le_iff_dim_lt_or_eq_and_order_ge2 b2 b1).2 (Or.inr ⟨(S.size _ _).symm, by rw [h, S.real2]⟩))
    have al := top (S.w e) fun i => by rw [cmp (heBound2 _ (by simp)), cmp (heBound2 (a 3) (by simp)), exists_approx_zero]
    have b1 := (p2 K F D _ _ a _ X (dir_lt_one_of_base_lt_one S e base_two_lt_one) hMapZetaPow hs (hO e) al).2.1
    rw [← hk, ← cmp (S.const e hK6), pow_left_inj₀ zero_le' zero_le' two_ne_zero, f670928,
      div_eq_iff (pow_ne_zero 2 (al 3 ▸ (hDeltaLe4 _).ne'))] at b1
    obtain ⟨⟨i, j⟩, -, b2⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      fun q : Fin 4 × Fin 4 => S.w e (derivativeBracket D a q.1 q.2)
    have hMapConstNe : algebraMap K F hK6 ≠ 0 := fun z => by
      have := Finset.le_sup (f := fun q : Fin 4 × Fin 4 => S.w e (derivativeBracket D a q.1 q.2)) (Finset.mem_univ (0, 1))
      rw [b1, z, map_zero, zero_mul] at this
      exact hs.exists_nondegenerate_index 0 1 (by decide) ((S.w e).zero_iff.1 (le_antisymm this zero_le'))
    refine ⟨hMapConstNe, fun ⟨c1, finiteness_branch_of_auxiliary_results⟩ => ?_⟩
    have scaleChain : ∀ i, ‖exceptionRateNNReal i‖ < 1 := fun i => by
      fin_cases i
      · exact (congrArg norm t0).trans_lt ((IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt c1 finiteness_branch_of_auxiliary_results))
      · exact c1
      · exact finiteness_branch_of_auxiliary_results
      · exact (congrArg norm hEstimate13).trans_lt (by simp)
    have first_index_card_le_two_pow_T := (S.w e).map_add_lt (sd e i j (al i) (al j))
      (dir_lt_one_of_base_lt_one S e (hBaseSmall.2 ((nd i j).trans_lt (max_lt (scaleChain j) (scaleChain i)))))
    rw [sub_add_cancel, la, map_div₀, map_div₀, map_mul, al i, al j, ← pow_two, ← b2, b1,
      mul_div_cancel_right₀ _ (pow_ne_zero 2 (al 3 ▸ (hDeltaLe4 _).ne')), div_self ((S.w e).ne_zero_iff.2 hMapConstNe)] at first_index_card_le_two_pow_T
    exact first_index_card_le_two_pow_T.false
  have pow_le_pow_of_le4 : ∀ i j, S.projectedUnitValuation (la D a i j / algebraMap K F hK6) ≤ 1 := fun i j => by
    have := S.projectedUnitValuation.map_add_le (s0 i j (all i) (all j)).le (card_basis_le_generator_count ((nd i j).trans (max_le (hTLeL j) (hTLeL i))))
    rwa [sub_add_cancel] at this
  let ρ := IsLocalRing.residue S.projectedUnitValuation.valuationSubring
  have hz : ∀ y : S.projectedUnitValuation.valuationSubring, ρ y = 0 ↔ S.projectedUnitValuation y < 1 := fun y => by
    rw [IsLocalRing.residue_eq_zero_iff, Valuation.mem_maximalIdeal_iff]
  have two : (2 : IsLocalRing.ResidueField S.projectedUnitValuation.valuationSubring) = 0 := (map_ofNat ρ 2).symm.trans ((hz 2).2 base_two_lt_one)
  let Y : Fin 4 → S.projectedUnitValuation.valuationSubring := fun i => ⟨a i / a 3, (one i).le⟩
  let L : Fin 4 → S.projectedUnitValuation.valuationSubring := fun i => ⟨la D a 3 i / algebraMap K F hK6, pow_le_pow_of_le4 3 i⟩
  let Θ : Fin 4 → S.projectedUnitValuation.valuationSubring := fun i => ⟨algebraMap K F (exceptionRateNNReal i), card_basis_le_generator_count (hTLeL i)⟩
  have r1 : ∀ i, ρ (L i) = ρ (Θ i) := fun i => by
    have := s0 3 i (all 3) (all i)
    rw [hEstimate13, sub_zero] at this
    exact sub_eq_zero.1 ((map_sub ρ _ _).symm.trans ((hz _).2 this))
  have r2 := congrArg ρ (show Θ 0 = Θ 1 + Θ 2 from Subtype.ext ((congrArg (algebraMap K F) t0).trans
    (map_add (algebraMap K F) _ _)))
  have hImageEq2 := congrArg ρ (show Y 0 ^ 8 + 1 = Y 1 ^ 8 + Y 2 ^ 8 from Subtype.ext (by
    show (a 0 / a 3) ^ 8 + 1 = (a 1 / a 3) ^ 8 + (a 2 / a 3) ^ 8
    field_simp
    exact hs.eq))
  have evalFour := congrArg ρ (show Y 0 ^ 8 * L 0 = Y 1 ^ 8 * L 1 + Y 2 ^ 8 * L 2 from Subtype.ext (by
    show (a 0 / a 3) ^ 8 * (la D a 3 0 / _) = (a 1 / a 3) ^ 8 * (la D a 3 1 / _) + (a 2 / a 3) ^ 8 * (la D a 3 2 / _)
    have h := congrArg D hs.eq
    have := hs.ne 0; have := hs.ne 1; have := hs.ne 2
    simp only [map_add, Derivation.leibniz_pow, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat, Nat.add_one_sub_one] at h
    simp only [la, derivativeBracket]
    field_simp
    linear_combination (a 3 / 8) * h - D (a 3) * hs.eq))
  simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_zero, map_ofNat] at r2 hImageEq2 evalFour
  rw [r1, r1, r1, r2] at evalFour
  have hRAux2 : ρ (Θ 1) * (ρ (Y 0) - ρ (Y 1)) ^ 8 = ρ (Θ 2) * (1 + ρ (Y 1)) ^ 8 := by c2 two, evalFour + ρ (Θ 2) * hImageEq2
  have hGrowth4 : ρ (Y 2) - 1 = ρ (Y 0) - ρ (Y 1) := eq_of_pow_eight_eq_char_two two (by c2 two, hImageEq2)
  have hCoordEq2 : ρ (Θ 1) ≠ 0 := fun z => by
    rw [z, zero_mul] at hRAux2
    rcases mul_eq_zero.1 hRAux2.symm with b | b
    · exact hundred_le_lam ⟨hBaseSmall.1 ((hz _).1 z), hBaseSmall.1 ((hz _).1 b)⟩
    · refine eventually_low_gap_top 1 ?_
      rw [map_one]
      exact (hz (Y 1 - 1)).1 (by
        rw [map_sub, map_one]; c2 two, (pow_eq_zero_iff (by norm_num : 8 ≠ 0) |>.1 b))
  have n1 : ‖exceptionRateNNReal 1‖ = 1 := le_antisymm (hTLeL 1) (le_of_not_gt fun b => hCoordEq2 ((hz _).2 (hBaseSmall.2 b)))
  have hWidthBound : S.projectedUnitValuation (algebraMap K F (exceptionRateNNReal 1)) = 1 := le_antisymm (card_basis_le_generator_count n1.le) (le_of_not_gt fun b => (hBaseSmall.1 b).ne n1)
  have hAux2 : exceptionRateNNReal 1 ≠ 0 := fun z => by simp [z] at n1
  have hFirst : algebraMap K F (exceptionRateNNReal 1) ≠ 0 := (map_ne_zero _).2 hAux2
  refine ⟨n1, all, fun i j => ?_, ?_, fun v hWitness => ?_⟩
  · have := hs.ne i; have := hs.ne j
    rw [show derivativeBracket D a i j / a 3 ^ 2 = la D a i j / algebraMap K F hK6 * (a i / a 3) * (a j / a 3) * algebraMap K F hK6 by
      rw [la]; field_simp, map_mul, map_mul, map_mul, one, one, mul_one, mul_one, map_mul, map_mul, hWidthBound, mul_one]
    exact mul_le_of_le_one_left' (pow_le_pow_of_le4 i j)
  · have b := s0 2 0 (all 2) (all 0)
    have := hs.ne 0; have := hs.ne 2
    rw [t0, add_sub_cancel_right] at b
    rw [show derivativeBracket D a 2 0 / (a 3 ^ 2 * algebraMap K F (hK6 * exceptionRateNNReal 1)) - a 0 / a 3 * (a 2 / a 3) =
      (la D a 2 0 / algebraMap K F hK6 - algebraMap K F (exceptionRateNNReal 1)) * (a 0 / a 3) * (a 2 / a 3) / algebraMap K F (exceptionRateNNReal 1) by
        rw [la, map_mul]; field_simp, map_div₀, map_mul, map_mul, one, one, hWidthBound, mul_one, mul_one, div_one]
    exact b
  · have v1 : ‖v‖ ≤ 1 := (pow_le_one_iff_of_nonneg (norm_nonneg _) (by norm_num : 8 ≠ 0)).1 (by
      rw [← norm_pow, hWitness, norm_div, n1, div_one]; exact hTLeL 2)
    let V : S.projectedUnitValuation.valuationSubring := ⟨algebraMap K F v, card_basis_le_generator_count v1⟩
    have hThetaEstimate2 := congrArg ρ (show V ^ 8 * Θ 1 = Θ 2 from Subtype.ext (by
      show algebraMap K F v ^ 8 * algebraMap K F (exceptionRateNNReal 1) = algebraMap K F (exceptionRateNNReal 2)
      rw [← map_pow, ← map_mul, hWitness, div_mul_cancel₀ _ hAux2]))
    rw [map_mul, map_pow] at hThetaEstimate2
    have hAuxBound9 : ρ (Y 0) - ρ (Y 1) = ρ V * (1 + ρ (Y 1)) :=
      eq_of_pow_eight_eq_char_two two (mul_left_cancel₀ hCoordEq2 (by rw [hRAux2, ← hThetaEstimate2]; ring))
    have no : ∀ i, S.w d (a i) = S.w d (a 3) → ρ (Y i) - ρ (Y 1) ≠ 0 := fun i h z => by
      have b : S.projectedUnitValuation (a i / a 3 - a 1 / a 3) < 1 := (hz (Y i - Y 1)).1 ((map_sub ρ _ _).trans z)
      have := (S.w d).map_add_lt (dir_lt_one_of_base_lt_one S d b) hdNonneg
      rw [sub_add_cancel, map_div₀, h, div_self (hDeltaLe4 _).ne'] at this
      exact this.false
    refine ⟨le_antisymm v1 (le_of_not_gt fun b => no 0 u0 (by rw [hAuxBound9, (hz V).2 (hBaseSmall.2 b), zero_mul])),
      le_antisymm ?_ (le_of_not_gt fun b => no 2 hLeMul3 ?_), (hz (Y 2 - 1 - V * (1 + Y 1))).1 ?_,
      (hz (Y 0 - Y 1 - V * (1 + Y 1))).1 ?_⟩
    · rw [sub_eq_add_neg]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le v1 (by simp))
    · have b' := hBaseSmall.2 b
      rw [map_sub, map_one] at b'
      have := (hz (V - 1)).2 b'
      rw [map_sub, map_one] at this
      c2 two, hGrowth4 + hAuxBound9 + (1 + ρ (Y 1)) * this
    · simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_zero, map_ofNat]
      linear_combination hGrowth4 + hAuxBound9
    · simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_zero, map_ofNat]
      linear_combination hAuxBound9

end ArithmeticCore.GaussNorm
