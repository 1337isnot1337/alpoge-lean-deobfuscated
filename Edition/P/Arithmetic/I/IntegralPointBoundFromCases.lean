/- Reading edition
Combines the rational, elliptic and higher genus case bounds with a cover decomposition to
prove the integral point bound for dimension at most one varieties.
-/

module
public import P.Arithmetic.I.IntegralPointCountingReductions

@[expose] public section

noncomputable section
namespace ArithmeticCore.IntegralPointCounting2.CoverCaseAnalysis

theorem integral_point_bound_from_cases (hR : RationalCaseBound) (hE : EllipticCaseBound) (hH : HigherGenusCaseBound) :
    IntegralPointBoundFromCover := by
  intro M K₀ K₁ U hM hK₀ hK₁ hU n m hm X hX I T hIProp hdim hT
  obtain ⟨P, hPCard, hP⟩ := hM n m hm X hX I T hIProp hdim hT
  have hOneLeRoot : 1 ≤ X ^ (1 / (n + 1) : ℝ) := Real.one_le_rpow hX (by positivity)
  have hRootNonneg : 0 ≤ X ^ (1 / (n + 1) : ℝ) := zero_le_one.trans hOneLeRoot
  have ha : (0 : ℝ) ≤ M n := by positivity
  have hb : (0 : ℝ) ≤ M n * (M n * K₀ (2 * (n + 1) * M n)) := by positivity
  have he : (0 : ℝ) ≤ M n * K₁ ((n + 1) * M n) := by positivity
  have hu : (0 : ℝ) ≤ M n * U (M n) := by positivity
  have hCardBound : ∀ j, ((P j).card : ℝ) ≤ ((M n : ℝ) + M n * (M n * K₀ (2 * (n + 1) * M n)) +
      M n * K₁ ((n + 1) * M n) + M n * U (M n)) * X ^ (1 / (n + 1) : ℝ) := by
    intro j
    have h1 := mul_le_mul_of_nonneg_left hOneLeRoot ha
    have h2 := mul_le_mul_of_nonneg_left hOneLeRoot hu
    have h3 := mul_nonneg hb hRootNonneg
    have h4 := mul_nonneg he hRootNonneg
    have h5 := mul_nonneg hu hRootNonneg
    have hNonneg := mul_nonneg ha hRootNonneg
    rcases hP j with h | h | h | h
    · have hc : ((P j).card : ℝ) ≤ M n := by exact_mod_cast h
      nlinarith
    · have hc := hR K₀ m (M n) n X (P j) hK₀ hX h
      nlinarith
    · have hc := hE K₁ m (M n) n X (P j) hK₁ hX h
      nlinarith
    · have hc : ((P j).card : ℝ) ≤ M n * U (M n) := by exact_mod_cast hH U m (M n) (P j) hU h
      nlinarith
  have hcard : (T.card : ℝ) ≤ ∑ j, ((P j).card : ℝ) := by
    exact_mod_cast (Finset.card_le_card hPCard).trans Finset.card_biUnion_le
  calc (T.card : ℝ) ≤ ∑ j, ((P j).card : ℝ) := hcard
    _ ≤ ∑ _j : Fin (M n), ((M n : ℝ) + M n * (M n * K₀ (2 * (n + 1) * M n)) +
        M n * K₁ ((n + 1) * M n) + M n * U (M n)) * X ^ (1 / (n + 1) : ℝ) :=
      Finset.sum_le_sum fun j _ => hCardBound j
    _ = (coverCaseBound M K₀ K₁ U n : ℝ) * X ^ (1 / (n + 1) : ℝ) := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, coverCaseBound]
      push_cast
      ring

end ArithmeticCore.IntegralPointCounting2.CoverCaseAnalysis
