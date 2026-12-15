/- Reading edition
Combines finite-place discriminant bounds, the low-height exceptional equivalence, and the
small tangent-frame bound to prove the single-tangent place-logarithm sum reduction for
nonzero tuples in bounded-degree number fields.
-/

import P.Arithmetic.T.TangentBoundsPipelineStatements
import P.Arithmetic.S.SingleTangentBoundAuxLemmas
import P.Arithmetic.K.KernelExpansionSmallnessProof
import P.Vojta.G.GrowthIterationAndJumpClosure

noncomputable section

namespace ArithmeticCore.TangentBounds

open StatementData NumberField Height MvPolynomial Module ArithmeticCore.V ArithmeticCore.V.Vojta ArithmeticCore.V.AbcCriteria.Compatibility
open Fintype (card)

open TangentBounds in
theorem single_tangent_bound_reduction : SingleTangentBoundReduction := by
  intro hA G G' hGG' hLP hDerivationAux g ι F _ _ _ x hι hd hx
  have hG := hGG'.1
  have hFinrankPos : 0 < finrank ℚ F := Module.finrank_pos
  have hg1 : 1 ≤ g := hFinrankPos.trans_le hd
  obtain ⟨s, hsG, u, hT, hSp, -, hSpecRest⟩ := hDerivationAux g ι F x hι hd hx
  obtain ⟨Λ, hΛ⟩ : ∃ Λ : ℝ, (∑ l, ht (x l)) / ((g : ℝ) + 1) = Λ := ⟨_, rfl⟩
  rw [hΛ] at hSpecRest
  obtain ⟨n, hn, hV0⟩ := exists_small_nat_power_sum_ne_zero u g hι
  obtain ⟨V, hV⟩ : ∃ V : ι → F, ∀ l, V l = ∑ a : Fin s, (n : F) ^ (a : ℕ) * u a l := ⟨_, fun _ => rfl⟩
  refine ⟨V, fun p hp hp0 => ?_, fun l => ?_, fun aI haIMem => ?_⟩
  ·
    have h := fun a => hT a p hp hp0
    unfold weightTarget at h ⊢
    simp only [hV, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun a _ => ?_
    rw [show ∑ l, (n : F) ^ (a : ℕ) * u a l * aeval x (pderiv l p) =
        (n : F) ^ (a : ℕ) * ∑ l, u a l * aeval x (pderiv l p) by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring, h a, mul_zero]
  ·
    by_cases hc : ∃ a, u a l ≠ 0
    · exact Or.inl (by rw [hV]; exact hV0 l hc)
    · right
      rcases hSp 1 hg1 (fun _ => l) with hE | hNonzero60
      · have h1 : G g ≤ G^[1] g := by rw [Function.iterate_one]
        have h2 := Lift.le hGG' (hG.growth_le_step h1) (by norm_num)
        exact ((hLP (G g) F (x l)).2 hE).trans (by exact_mod_cast h2)
      · exfalso
        obtain ⟨a, ha⟩ := Function.ne_iff.1 (hNonzero60.ne_zero 0)
        exact hc ⟨a, by simpa using ha⟩
  obtain ⟨hMapPow, width, hFProp3, hFRest⟩ := hA F
  have hFinrankNeZero : (finrank ℚ F : ℝ) ≠ 0 := by positivity
  have hLambdaNonneg : 0 ≤ Λ := by
    rw [← hΛ]
    refine div_nonneg (Finset.sum_nonneg fun l _ => ?_) (by positivity)
    unfold ht
    positivity
  have hD : 0 ≤ Real.log |(discr F : ℝ)| :=
    Real.log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero F))
  set B : ℝ := ((s : ℝ) + 1) * ((g : ℝ) * s + 1) ^ s with hB
  have hB1 : 1 ≤ B := one_le_mul_of_one_le_of_one_le (by linarith [(Nat.cast_nonneg s : (0 : ℝ) ≤ s)])
    (one_le_pow₀ (by nlinarith [(Nat.cast_nonneg s : (0 : ℝ) ≤ s), (Nat.cast_nonneg g : (0 : ℝ) ≤ g)]))
  have hnB : ∀ a : Fin s, (n : ℝ) ^ (a : ℕ) ≤ ((g : ℝ) * s + 1) ^ s := fun a => by
    have hn' : (n : ℝ) ≤ (g : ℝ) * s + 1 := by exact_mod_cast (by omega : n ≤ g * s + 1)
    calc (n : ℝ) ^ (a : ℕ) ≤ ((g : ℝ) * s + 1) ^ (a : ℕ) := pow_le_pow_left₀ (Nat.cast_nonneg _) hn' _
      _ ≤ ((g : ℝ) * s + 1) ^ s := pow_le_pow_right₀ (by nlinarith [(Nat.cast_nonneg s : (0 : ℝ) ≤ s),
          (Nat.cast_nonneg g : (0 : ℝ) ≤ g)]) a.2.le
  have hinf : ∀ v : InfinitePlace F, Real.log (v (V (aI v) / x (aI v))) ≤ Real.log B + Λ := fun v => by
    refine log_le_log_add_of_le_mul_exp (by positivity) hB1 hLambdaNonneg ?_
    have e : V (aI v) / x (aI v) = ∑ a : Fin s, (n : F) ^ (a : ℕ) * (u a (aI v) / x (aI v)) := by
      rw [hV, Finset.sum_div]
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [e]
    calc v (∑ a : Fin s, (n : F) ^ (a : ℕ) * (u a (aI v) / x (aI v)))
        ≤ ∑ a : Fin s, v ((n : F) ^ (a : ℕ) * (u a (aI v) / x (aI v))) := v.1.sum_le _ _
      _ ≤ ∑ _a : Fin s, ((g : ℝ) * s + 1) ^ s * Real.exp Λ := Finset.sum_le_sum fun a _ => by
          rw [map_mul, map_pow, InfinitePlace.map_natCast]
          exact mul_le_mul (hnB a) (hSpecRest.1 v a (aI v)) (by positivity) (by positivity)
      _ = s * (((g : ℝ) * s + 1) ^ s * Real.exp Λ) := by simp
      _ ≤ B * Real.exp Λ := by
          rw [hB, mul_assoc]
          exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  simp only [placeLogSum]
  refine le_trans (add_le_add (Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (hinf v) (Nat.cast_nonneg _))
    (finsum_le_of_finset_sum_le hD hFRest fun w => ?_)) ?_
  ·
    obtain ⟨hPlaceNorm, hwr, hqBound, hlt⟩ := hFProp3 w
    haveI := Fact.mk (hMapPow w).2
    have hwq : w (((hMapPow w : ℕ) : ℚ) : F) < 1 := by
      rw [hwr, padicNorm.padicNorm_p_of_prime]
      push_cast
      exact pow_lt_one₀ (by positivity) (inv_lt_one_of_one_lt₀ (by exact_mod_cast (hMapPow w).2.one_lt)) hPlaceNorm.ne'
    rw [Rat.cast_natCast] at hwq
    obtain ⟨ρ, hRhoMem, hRho⟩ := hSpecRest.2 (hMapPow w)
    obtain ⟨c, hc1, hNormInvTwoLe, hc3⟩ := hRho w hwq (haIMem w)
    have hN1 : (1 : ℝ) ≤ Ideal.absNorm w.maximalIdeal.asIdeal := by
      exact_mod_cast Nat.one_le_iff_ne_zero.2 fun h => w.maximalIdeal.ne_bot (Ideal.absNorm_eq_zero_iff.1 h)
    have hAbsNormLe : (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ) ≤ ((hMapPow w : ℕ) : ℝ) ^ width w := by exact_mod_cast hqBound
    have hPowLeOne : ∀ a : Fin s, w ((n : F) ^ (a : ℕ)) ≤ 1 := fun a => by
      rw [map_pow]
      refine pow_le_one₀ (by positivity) ?_
      have := SmallOfKernelExpansion.finite_place_le_one_of_padic_norm_le_one hwr (x := (n : ℚ)) (by exact_mod_cast padicNorm.of_nat (p := (hMapPow w : ℕ)) n)
      rwa [Rat.cast_natCast] at this
    have hRhoLe : ∀ a, w ((ρ a : ℚ) : F) ≤ ((hMapPow w : ℕ) : ℝ) ^ width w := fun a => by
      rw [hwr]
      exact pow_le_pow_left₀ (by exact_mod_cast padicNorm.nonneg _) (by exact_mod_cast hRhoMem a) _
    have e : V (haIMem w) / x (haIMem w) = ∑ a : Fin s, (n : F) ^ (a : ℕ) * (u a (haIMem w) / x (haIMem w) - c * ρ a) +
        c * ∑ a : Fin s, (n : F) ^ (a : ℕ) * (ρ a : F) := by
      rw [hV, Finset.sum_div, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ => by ring
    have hy : w (V (haIMem w) / x (haIMem w)) ≤ max 1 (w c * ((hMapPow w : ℕ) : ℝ) ^ width w) := by
      rw [e]
      refine (w.add_le _ _).trans (max_le_max ?_ ?_)
      · refine SmallOfKernelExpansion.val_sum_le_log_card w _ _ zero_le_one fun a _ => ?_
        rw [map_mul]
        exact mul_le_one₀ (hPowLeOne a) (by positivity) (hc3 a)
      · rw [map_mul]
        refine mul_le_mul_of_nonneg_left (SmallOfKernelExpansion.val_sum_le_log_card w _ _ (by positivity) fun a _ => ?_) (by positivity)
        rw [map_mul]
        calc w ((n : F) ^ (a : ℕ)) * w ((ρ a : ℚ) : F) ≤ 1 * ((hMapPow w : ℕ) : ℝ) ^ width w :=
              mul_le_mul (hPowLeOne a) (hRhoLe a) (by positivity) zero_le_one
          _ = _ := one_mul _
    try beta_reduce
    rw [← Real.log_pow]
    exact log_sub_ite_le_log_sub_log _ (by positivity) hy (by positivity) hc1 hN1 hAbsNormLe fun hp =>
      hlt c (hNormInvTwoLe (by by_contra h'; exact hp ⟨(), h'⟩))
  ·
    have hGBound : g * ((s + 1) * (g * s + 1) ^ s) ≤ G' g := by
      have s1 : s ≤ G^[1] g := by rw [Function.iterate_one]; exact hsG
      have g1 : g ≤ G^[1] g := hG.le_growth_iterate 1 g
      have hGSLe : g * s ≤ G^[1 + 1] g := hG.val_prod_le_add g1 s1
      have hOneLeIter : 1 ≤ G^[1 + 1] g := le_trans hg1 (hG.le_growth_iterate _ g)
      have hGSSuccLe : g * s + 1 ≤ G^[1 + 1 + 1] g := hG.val_add_le hGSLe hOneLeIter
      have s2 : s ≤ G^[1 + 1] g := hG.up s1 (by norm_num)
      have hSSuccLe : s + 1 ≤ G^[1 + 1 + 1] g := hG.val_add_le s2 hOneLeIter
      have hSLe : s ≤ G^[1 + 1 + 1] g := hG.up s1 (by norm_num)
      have hPowLe : (g * s + 1) ^ s ≤ G^[1 + 1 + 1 + 1] g := hG.twice_pow_le hGSSuccLe hSLe
      have hSSuccLeIter : s + 1 ≤ G^[1 + 1 + 1 + 1] g := hG.up hSSuccLe (by norm_num)
      have pr : (s + 1) * (g * s + 1) ^ s ≤ G^[1 + 1 + 1 + 1 + 1] g := hG.val_prod_le_add hSSuccLeIter hPowLe
      have hGLeIter : g ≤ G^[1 + 1 + 1 + 1 + 1] g := hG.le_growth_iterate _ g
      exact Lift.le hGG' (hG.val_prod_le_add hGLeIter pr) (by norm_num)
    have hbound : (g : ℝ) * B ≤ G' g := by rw [hB]; exact_mod_cast hGBound
    have hSumMult : ∑ v : InfinitePlace F, (v.mult : ℝ) * (Real.log B + Λ) = finrank ℚ F * (Real.log B + Λ) := by
      rw [← Finset.sum_mul]
      congr 1
      exact_mod_cast InfinitePlace.sum_mult_eq
    have hLambdaEq : (finrank ℚ F : ℝ) * Λ = (∑ l, logHeight₁ (x l)) / ((g : ℝ) + 1) := by
      rw [← hΛ, ← mul_div_assoc, Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl fun l _ => by unfold ht; field_simp
    have hLogLe : Real.log B ≤ B := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
    have hFinrankLe : (finrank ℚ F : ℝ) ≤ g := by exact_mod_cast hd
    have hFinrankLogLe : (finrank ℚ F : ℝ) * Real.log B ≤ g * B :=
      mul_le_mul hFinrankLe hLogLe (Real.log_nonneg hB1) (Nat.cast_nonneg _)
    rw [hSumMult, mul_add, hLambdaEq]
    linarith

end ArithmeticCore.TangentBounds
