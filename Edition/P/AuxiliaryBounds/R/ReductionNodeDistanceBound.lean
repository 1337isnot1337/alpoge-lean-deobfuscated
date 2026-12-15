/- Reading edition
Shows that, for most primes under the weighting, reductions of expansion evaluations at
nodes Q and −v stay within distance one of the corresponding reduced data.
-/

module
public import P.AuxiliaryBounds.P.PrimeWeightingMostPrimesApi
public import P.Auxiliary.E.EventualDegreeBoundProperty

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace ZeroEstimates
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone

theorem for_most_primes_generic_fiber_bounds (w : Setup2) (ω : PrimeWeights2) {k : ℕ} (E : ArithmeticModel.IntegralSupportData w.A k) (Q : ℕ) {M : ℝ}
    (hNodeQ : w.d.nodeErrorBound 2000 E ((Q : ℤ), 1) ≤ M)
    (hNodeV : ∀ v : Fin k, w.d.nodeErrorBound 2000 E (-((v : ℕ) : ℤ), 1) ≤ M) :
    ω.ForMostGoodPrimes (((k : ℝ) + 1) * (4 * ((E.degree2 : ℝ) + 1) * M / ω.Λ)) fun P =>
      ∀ E' : LocalModels.Data2 (w.A.res P).M k, E.IsReduction P E' →
        dist (w.A.restrictValue P ((E.h w.A.mass).eval2 (intPairToRat ((Q : ℤ), 1))))
            ((E'.h (w.A.res P).mass).eval2 (((Q : ℤ) : algClosureZMod P), ((1 : ℤ) : algClosureZMod P))) ≤ 1 ∧
        ∀ v : Fin k, dist (w.A.restrictValue P ((E.h w.A.mass).eval2 (intPairToRat (-((v : ℕ) : ℤ), 1))))
            ((E'.h (w.A.res P).mass).eval2 (((-((v : ℕ) : ℤ) : ℤ) : algClosureZMod P), ((1 : ℤ) : algClosureZMod P))) ≤ 1 := by
  classical
  have hTotalRadiusNonneg : (0 : ℝ) ≤ (E.degree2 : ℝ) := Nat.cast_nonneg _
  set K : ℝ := 1 / (4 * ((E.degree2 : ℝ) + 1)) with hKEq
  have hKPos : 0 < K := by rw [hKEq]; positivity
  let pt : Option (Fin k) → ℤ × ℤ := fun o => match o with
    | none => ((Q : ℤ), 1)
    | some v => (-((v : ℕ) : ℤ), 1)
  have hM : ∀ o, w.d.nodeErrorBound 2000 E (pt o) ≤ M := by
    intro o
    cases o with
    | none => exact hNodeQ
    | some v => exact hNodeV v
  have key : ∀ o : Option (Fin k), ω.ForMostGoodPrimes (4 * ((E.degree2 : ℝ) + 1) * M / ω.Λ) fun P =>
      ∀ E' : LocalModels.Data2 (w.A.res P).M k, E.IsReduction P E' →
        dist (w.A.restrictValue P ((E.h w.A.mass).eval2 (intPairToRat (pt o))))
          ((E'.h (w.A.res P).mass).eval2 (((pt o).1 : algClosureZMod P), ((pt o).2 : algClosureZMod P))) ≤ 1 := by
    intro o
    have hcop : IsCoprime (pt o).1 (pt o).2 := by
      cases o <;> exact isCoprime_one_right
    obtain ⟨-, -, err, hErrBound, hErrSmall, hdist⟩ := w.additionLawsExistIff.node E (pt o) hcop
    have hB : ∑ P ∈ ω.S, err P * Real.log P ≤ M := (hErrSmall ω.S).trans (hM o)
    have hm := PrimeWeights2.forMost_lt_of_weighted_log_sum ω err hErrBound hKPos hB
    refine PrimeWeights2.ForMostGoodPrimes.mono ω hm (le_of_eq ?_) ?_
    · rw [hKEq]
      have hΛ : ω.Λ ≠ 0 := ne_of_gt ω.lambda_pos2
      have h4 : (4 * ((E.degree2 : ℝ) + 1)) ≠ 0 := by positivity
      field_simp
    · intro P _ hP E' hRenamed
      have h2 := hdist P E' hRenamed
      have hlt : 4 * (E.degree2 : ℝ) * err P < 1 := by
        have h1 : 4 * (E.degree2 : ℝ) * err P ≤ 4 * (E.degree2 : ℝ) * K :=
          mul_le_mul_of_nonneg_left hP.le (by positivity)
        have h3 : 4 * (E.degree2 : ℝ) * K < 1 := by
          rw [hKEq]
          have hpos : (0 : ℝ) < 4 * ((E.degree2 : ℝ) + 1) := by positivity
          rw [mul_one_div, div_lt_one hpos]
          linarith
        linarith
      have hd := dist_nonneg (x := w.A.restrictValue P ((E.h w.A.mass).eval2 (intPairToRat (pt o))))
        (y := (E'.h (w.A.res P).mass).eval2 (((pt o).1 : algClosureZMod P), ((pt o).2 : algClosureZMod P)))
      nlinarith
  have hUnivCond := PrimeWeights2.forMostGoodPrimes_finset_conj ω (Finset.univ : Finset (Option (Fin k)))
    (fun _ => 4 * ((E.degree2 : ℝ) + 1) * M / ω.Λ) _ (fun o _ => key o)
  refine PrimeWeights2.ForMostGoodPrimes.mono ω hUnivCond (le_of_eq ?_) ?_
  · simp [Finset.sum_const, Finset.card_univ, Fintype.card_option]
  · intro P _ hP E' hRenamed
    refine ⟨?_, fun v => ?_⟩
    · simpa [pt] using hP none (Finset.mem_univ _) E' hRenamed
    · simpa [pt] using hP (some v) (Finset.mem_univ _) E' hRenamed

end ZeroEstimates
