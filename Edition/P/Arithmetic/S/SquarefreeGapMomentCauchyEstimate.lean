/- Reading edition
Combines uniform estimates for finitely many weighted gap frequencies with bounds on both
normalized tails to obtain a Cauchy estimate for squarefree gap moments.
-/

module
public import P.Arithmetic.S.SquarefreeGapMomentStatements

@[expose] public section

namespace ArithmeticCore.ExplicitTowerInstances.ExplicitInequalities2

namespace GapMomentCauchyFromHyps

private theorem gap_rpow_le_cutoff_pow {A : ℝ} {a g G : ℕ} (hAa : A ≤ a) (hg : 1 ≤ g) (hgLeG2 : g ≤ G) :
    (g : ℝ) ^ A ≤ (G : ℝ) ^ a := by
  have hg' : (1 : ℝ) ≤ g := by exact_mod_cast hg
  calc (g : ℝ) ^ A ≤ (g : ℝ) ^ (a : ℝ) := Real.rpow_le_rpow_of_exponent_le hg' hAa
    _ = (g : ℝ) ^ a := Real.rpow_natCast _ _
    _ ≤ (G : ℝ) ^ a := pow_le_pow_left₀ (by positivity) (by exact_mod_cast hgLeG2) _

private theorem weighted_frequency_sum_diff_le {A : ℝ} {a j G : ℕ} (hAa : A ≤ a) (u v : ℕ → ℝ)
    (huv : ∀ g ∈ Finset.Icc 1 G,
      |u g - v g| ≤ 1 / (((2 * (j + 1) * G ^ (a + 1) : ℕ) : ℝ) + 1)) :
    |(∑ g ∈ Finset.Icc 1 G, (g : ℝ) ^ A * u g) - ∑ g ∈ Finset.Icc 1 G, (g : ℝ) ^ A * v g| ≤
      1 / (2 * ((j : ℝ) + 1)) := by
  set D : ℝ := ((2 * (j + 1) * G ^ (a + 1) : ℕ) : ℝ) + 1 with hD
  have hDPos : 0 < D := by positivity
  rw [← Finset.sum_sub_distrib]
  calc |∑ g ∈ Finset.Icc 1 G, ((g : ℝ) ^ A * u g - (g : ℝ) ^ A * v g)|
      ≤ ∑ g ∈ Finset.Icc 1 G, |(g : ℝ) ^ A * u g - (g : ℝ) ^ A * v g| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _g ∈ Finset.Icc 1 G, (G : ℝ) ^ a * (1 / D) := by
        refine Finset.sum_le_sum fun g hg => ?_
        obtain ⟨hg1, hgLeG2⟩ := Finset.mem_Icc.1 hg
        rw [← mul_sub, abs_mul, abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)]
        exact mul_le_mul (gap_rpow_le_cutoff_pow hAa hg1 hgLeG2) (huv g hg) (abs_nonneg _)
          (by positivity)
    _ = (G : ℝ) ^ (a + 1) / D := by
        rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, pow_succ]
        push_cast
        ring
    _ ≤ 1 / (2 * ((j : ℝ) + 1)) := by
        rw [div_le_div_iff₀ hDPos (by positivity), hD]
        push_cast
        nlinarith [pow_nonneg (Nat.cast_nonneg (α := ℝ) G) (a + 1)]

private theorem normalized_tail_le_quarter {T K : ℝ} {a j x N G : ℕ} (hx : 1 ≤ x)
    (hT : T ≤ (x : ℝ) ^ (a + 1) + K * N / G) (hN : 8 * (j + 1) * x ^ (a + 1) ≤ N)
    (hK : 8 * ((j : ℝ) + 1) * K ≤ G) (hG : 1 ≤ G) :
    T / N ≤ 1 / (4 * ((j : ℝ) + 1)) := by
  have hx' : (1 : ℝ) ≤ (x : ℝ) ^ (a + 1) := one_le_pow₀ (by exact_mod_cast hx)
  have hN' : 8 * ((j : ℝ) + 1) * (x : ℝ) ^ (a + 1) ≤ N := by exact_mod_cast hN
  have hGPos : (0 : ℝ) < G := by exact_mod_cast hG
  have hNPos : (0 : ℝ) < N := by nlinarith
  have hKN : K * N / G * (8 * ((j : ℝ) + 1)) ≤ N := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hGPos]
    nlinarith
  rw [div_le_div_iff₀ hNPos (by positivity)]
  nlinarith

private theorem head_tail_diff_le {H H' T T' J : ℝ} (hIndexJ : 0 < J) (hH : |H - H'| ≤ 1 / (2 * J))
    (hT : 0 ≤ T) (hTUpper2 : T ≤ 1 / (4 * J)) (hT' : 0 ≤ T') (hInvTLe2 : T' ≤ 1 / (4 * J)) :
    |(H + T) - (H' + T')| ≤ 1 / J := by
  have hsplit : (H + T) - (H' + T') = (H - H') + (T - T') := by ring
  have hTDiff : |T - T'| ≤ 1 / (4 * J) := abs_sub_le_iff.2 ⟨by linarith, by linarith⟩
  have hsum : 1 / (2 * J) + 1 / (4 * J) ≤ 1 / J := by
    rw [div_add_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity) hIndexJ]
    nlinarith
  rw [hsplit]
  exact (abs_add_le _ _).trans (by linarith)

end GapMomentCauchyFromHyps

open GapMomentCauchyFromHyps in
theorem gap_moment_cauchy_of_split_bounds : GapMomentCauchyFromHyps := by
  intro c hsplit htail hpat a A hA hAa j N N' hN hN'
  set G := gapCutoff a j with hGDef9
  set x := gapBaseConstant c (a + 2) with hxDef
  have hG : 1 ≤ G := by simp [hGDef9, gapCutoff]
  have hx : 1 ≤ x := by simp [hxDef, gapBaseConstant]
  have hstart : ∀ g ≤ G, gapErrorTerm g (2 * (j + 1) * G ^ (a + 1)) ≤ gapMomentConstant c a j := by
    intro g hg
    rw [gapMomentConstant]
    refine le_trans ?_ (Nat.le_add_left _ _)
    exact Finset.single_le_sum (f := fun g => gapErrorTerm g (2 * (j + 1) * G ^ (a + 1)))
      (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 (Nat.lt_succ_of_le hg))
  have hBoundLe : ∀ M, gapMomentConstant c a j ≤ M → 8 * (j + 1) * x ^ (a + 1) ≤ M := fun M hM =>
    le_trans (by rw [gapMomentConstant]; exact Nat.le_add_right _ _) hM
  have hK : 8 * ((j : ℝ) + 1) * (2 ^ (a + 3) * (2 * (gapMomentFactor (a + 2) : ℝ))) ≤ G := by
    rw [hGDef9, gapCutoff]
    push_cast
    nlinarith
  have hhead : ∀ M : ℕ, (∑ g ∈ Finset.Icc 1 G, (g : ℝ) ^ A *
      ({m : ℕ | 1 ≤ m ∧ m ≤ M ∧ Squarefree m ∧ nextSquarefreeGap m = g}.ncard : ℝ)) / M =
      ∑ g ∈ Finset.Icc 1 G, (g : ℝ) ^ A *
        (({m : ℕ | 1 ≤ m ∧ m ≤ M ∧ Squarefree m ∧ nextSquarefreeGap m = g}.ncard : ℝ) / M) := by
    intro M
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun _ _ => mul_div_assoc _ _ _
  have hMomentBound : ∀ M, gapMomentConstant c a j ≤ M →
      0 ≤ (∑ m ∈ Finset.Icc 1 M with Squarefree m ∧ G < nextSquarefreeGap m, (nextSquarefreeGap m : ℝ) ^ A) / M ∧
      (∑ m ∈ Finset.Icc 1 M with Squarefree m ∧ G < nextSquarefreeGap m, (nextSquarefreeGap m : ℝ) ^ A) / M ≤
        1 / (4 * ((j : ℝ) + 1)) := fun M hM =>
    ⟨div_nonneg (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (Nat.cast_nonneg _) _)
      (Nat.cast_nonneg _), normalized_tail_le_quarter hx (htail a A hA hAa G M hG) (hBoundLe M hM) hK hG⟩
  rw [hsplit A G N, hsplit A G N', hhead N, hhead N']
  refine head_tail_diff_le (by positivity) (weighted_frequency_sum_diff_le hAa _ _ fun g hg => ?_)
    (hMomentBound N hN).1 (hMomentBound N hN).2 (hMomentBound N' hN').1 (hMomentBound N' hN').2
  obtain ⟨hg1, hgLeG2⟩ := Finset.mem_Icc.1 hg
  exact hpat g hg1 _ N N' ((hstart g hgLeG2).trans hN) ((hstart g hgLeG2).trans hN')

end ArithmeticCore.ExplicitTowerInstances.ExplicitInequalities2
