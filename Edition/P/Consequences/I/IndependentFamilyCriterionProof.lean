/- Reading edition
Combines the rank Cauchy–Schwarz bound with upper estimates for disjoint second derivative
sums to show sufficiently large diagonal values force a large linearly independent family.
-/

module
public import P.Consequences.I.IndependentSumStepStatements

@[expose] public section

namespace ArithmeticResults.EllipticTorsionTheory.SecondDerivSumIndependence

open StatementData Real Module Matrix Complex
open scoped Classical

namespace IndependentFamilyCriterion

theorem omega1_ne_zero (Λ : PeriodPair) : Λ.ω₁ ≠ 0 := by
  simpa using Λ.indep.ne_zero 0

theorem disjoint_second_deriv_sums_le (hPeriodAux : SecondDerivSumUpperBound) {p : ℕ} [Fact p.Prime] {Λ : PeriodPair}
    {ι : Type} [Fintype ι] (T : ι → Finset (Fin 2 → ZMod p)) (hReductionBound : IsReducedPeriodPair Λ)
    (h0 : ∀ j, 0 ∉ T j) (hdisj : ∀ j k, j ≠ k → Disjoint (T j) (T k)) :
    ∑ j, ‖torsionSecondDerivativeSum Λ (T j)‖ ≤ 180 * p ^ 4 / ‖Λ.ω₁‖ ^ 4 := by
  have hU : (0 : Fin 2 → ZMod p) ∉ Finset.univ.biUnion T := by
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, not_exists]
    exact h0
  have hNondeg : (↑(Finset.univ : Finset ι) : Set ι).PairwiseDisjoint T :=
    fun j _ k _ hjk => hdisj j k hjk
  calc ∑ j, ‖torsionSecondDerivativeSum Λ (T j)‖
      ≤ ∑ j, ∑ a ∈ T j, ‖6 * Λ.weierstrassP (torsionLift Λ a) ^ 2 - Λ.g₂ / 2‖ :=
        Finset.sum_le_sum fun j _ => norm_sum_le _ _
    _ = ∑ a ∈ Finset.univ.biUnion T, ‖6 * Λ.weierstrassP (torsionLift Λ a) ^ 2 - Λ.g₂ / 2‖ :=
        (Finset.sum_biUnion hNondeg).symm
    _ ≤ 180 * p ^ 4 / ‖Λ.ω₁‖ ^ 4 := hPeriodAux p Λ _ hReductionBound hU

theorem sum_sq_le_sq_of_sum_le {ι : Type} [Fintype ι] (f : ι → ℝ) (B : ℝ) (hf : ∀ j, 0 ≤ f j)
    (hB : ∑ j, f j ≤ B) : ∑ j, f j ^ 2 ≤ B ^ 2 := by
  have hB0 : 0 ≤ B := (Finset.sum_nonneg fun j _ => hf j).trans hB
  calc ∑ j, f j ^ 2 ≤ ∑ j, B * f j := by
        refine Finset.sum_le_sum fun j _ => ?_
        have : f j ≤ B := (Finset.single_le_sum (fun k _ => hf k) (Finset.mem_univ j)).trans hB
        nlinarith [hf j]
    _ = B * ∑ j, f j := by rw [Finset.mul_sum]
    _ ≤ B * B := mul_le_mul_of_nonneg_left hB hB0
    _ = B ^ 2 := by ring

theorem rank_inequality_arith {c s n d B P : ℝ} (hc : 0 ≤ c) (hn : 0 ≤ n)
    (hB : 0 < B) (hP : 0 < P) (hrank : c ^ 2 * d ≤ s * (c * B ^ 2)) (hPowLe : P * B ^ 2 ≤ 10 ^ 4 * c * n * d) :
    P ≤ 10 ^ 4 * s * n := by
  have hTwoLe : 0 < B ^ 2 := by positivity
  rcases hc.eq_or_lt with h | h
  · subst h
    have : P * B ^ 2 ≤ 0 := by simpa using hPowLe
    nlinarith [mul_pos hP hTwoLe]
  · have hcd : c * d ≤ s * B ^ 2 := by
      have : c * (c * d) ≤ c * (s * B ^ 2) := by nlinarith
      exact le_of_mul_le_mul_left this h
    have : P * B ^ 2 ≤ (10 ^ 4 * s * n) * B ^ 2 := by
      calc P * B ^ 2 ≤ 10 ^ 4 * c * n * d := hPowLe
        _ = 10 ^ 4 * n * (c * d) := by ring
        _ ≤ 10 ^ 4 * n * (s * B ^ 2) := by gcongr
        _ = (10 ^ 4 * s * n) * B ^ 2 := by ring
    exact le_of_mul_le_mul_right this hTwoLe

end IndependentFamilyCriterion

open IndependentFamilyCriterion in
theorem independent_family_criterion_holds : IndependentFamilyCriterionStep := by
  intro hIndependence hPeriodAux p _ Λ A ι _ S x δ hReductionBound h0 hAdd2 hmul hdisj hdiag hPowLe
  set B : ℝ := 180 * p ^ 4 / ‖Λ.ω₁‖ ^ 4
  obtain ⟨s, hli, hStepError⟩ :=
    hIndependence ι (Matrix (Fin 2) (Fin 2) (ZMod p)) (fun i m => torsionSecondDerivativeSum Λ (S i m)) x
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hB : 0 < B := by
    have : 0 < ‖Λ.ω₁‖ := norm_pos_iff.mpr (omega1_ne_zero Λ)
    positivity
  have hAction4 : ∀ i, ∑ j, ‖torsionSecondDerivativeSum Λ (S i (x j))‖ ^ 2 ≤ B ^ 2 := fun i =>
    sum_sq_le_sq_of_sum_le _ _ (fun _ => norm_nonneg _)
      (disjoint_second_deriv_sums_le hPeriodAux (fun j => S i (x j)) hReductionBound (fun j => h0 i _) (hdisj i))
  have htrace : ∑ i, torsionSecondDerivativeSum Λ (S i (x i)) = (Fintype.card ι : ℂ) * δ := by
    simp [hdiag]
  have hrank : ((Fintype.card ι : ℝ)) ^ 2 * ‖δ‖ ^ 2 ≤ s.card * (Fintype.card ι * B ^ 2) := by
    have h1 : ‖∑ i, torsionSecondDerivativeSum Λ (S i (x i))‖ ^ 2 = (Fintype.card ι : ℝ) ^ 2 * ‖δ‖ ^ 2 := by
      rw [htrace, norm_mul, Complex.norm_natCast, mul_pow]
    have h2 : ∑ i, ∑ j, ‖torsionSecondDerivativeSum Λ (S i (x j))‖ ^ 2 ≤ Fintype.card ι * B ^ 2 := by
      calc ∑ i, ∑ j, ‖torsionSecondDerivativeSum Λ (S i (x j))‖ ^ 2 ≤ ∑ _i : ι, B ^ 2 :=
            Finset.sum_le_sum fun i _ => hAction4 i
        _ = Fintype.card ι * B ^ 2 := by simp
    rw [← h1]
    exact hStepError.trans (mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _))
  have hCount : (p : ℝ) ^ 4 ≤ 10 ^ 4 * s.card * A.ncard :=
    rank_inequality_arith (Nat.cast_nonneg _) (Nat.cast_nonneg _) hB
      (by positivity) hrank hPowLe
  refine ⟨s.card, fun k => S (s.equivFin.symm k), by exact_mod_cast hCount, fun k m => h0 _ m,
    fun k m a ha => hAdd2 _ m a ha, fun k m g hg hu => hmul _ m g hg hu, ?_⟩
  exact hli.comp _ s.equivFin.symm.injective

end ArithmeticResults.EllipticTorsionTheory.SecondDerivSumIndependence
