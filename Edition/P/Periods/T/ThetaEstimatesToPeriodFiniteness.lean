/- Reading edition
P.M82562 · Which height inequalities give computable finiteness of period lattices?

The last theorem (source lines 26–29) proves EffectivePeriodLatticeData and
EffectivePeriodLatticeFiniteness from either one of two hypotheses. Neither is proved here.
  (a) CenteredGaussianCombinations. In spite of its name this says that EliminationBound e C
      (P.M78463) holds for some functions e and C. It concerns a point over a number field where
      certain integer polynomials vanish. They are homogeneous in blocks of variables, with
      bounded degree and coefficients. The Jacobian in the dependent coordinates is invertible.
      Normalize the tangent vectors so their free coordinates form the identity matrix. Either
      the free coordinates satisfy a further nonzero polynomial relation bounded by e, or the tangent minors from
      column choices respecting the blocks satisfy a height inequality with the constants C.
  (b) thetaHeightDiscriminantBound (P.M63948). For every g and every ε > 0 there is M₀ > 0 such
      that for every positive multiple M of M₀ and every degree d there is a real number c with
        2 logHeight y ≤ (g + ε) log |disc L| + c
      whenever y gives the theta constants of level M of a symmetric g × g matrix with positive
      definite imaginary part, up to one common factor, in a number field L of degree d.

1. Both lead to one statement (lines 11–24): there are functions M and C with
   UniformThetaHeightBound M C (P.M11919) such that twiceFactorialPeriodBound g divides M g for
   all g. For (a) this is P.M38581.
   For (b) take ε = 1 and the M₀ for g. The level is 8 · twiceFactorialPeriodBound g · M₀.
   The two ways to write theta constants in (b) and in P.M11919 differ by roots of unity, so the
   heights agree (line 20). Since logHeight y ≥ 0 and log |disc L| ≥ 0, the inequality gives
     logHeight y ≤ (g + 1 + ⌈c⌉₊) (1 + log |disc L|),
   where ⌈c⌉₊ is the least natural number that is at least c.
2. P.M11919, with P.M80776 and P.M86088 for its two other hypotheses, gives the lattice data
   (line 28). P.M14342 turns them into finiteness (line 29).

In (a) the functions e and C are not assumed to be computable, and in (b) the numbers M₀ and c
are only chosen. So nothing says that the functions M and C of step 1 are computable. The
conclusions still have functions of n that are computable, for each fixed b that bounds the
dimension and the degree of the field. The reason is step 4 of P.M11919: for fixed b only
finitely many values of M and C occur. P.M39229 is uniform in the dimension and the degree, and
there computable M and C are needed.

P.M92148 uses the first theorem for the finiteness of isomorphism classes of abelian varieties of
fixed dimension and bounded data.
-/

import P.Periods.P.PeriodDataImpliesEffectiveFiniteness
import P.AdditionalResults.E.EffectivePeriodLatticeRealization
import P.Periods.E.EffectiveThetaHeightComparison
import P.Periods.C.ComputableDivisibleThetaLevels
import P.Periods.T.ThetaDiscriminantBoundConsequences

namespace PeriodLatticeRealization

open Height Module

theorem exists_divisible_theta_estimates (h : HeightFunctions.CenteredGaussianCombinations ∨ ArithmeticCore.AbelianHeights2.thetaHeightDiscriminantBound) :
    ∃ M C, UniformThetaHeightBound M C ∧ ∀ g, twiceFactorialPeriodBound g ∣ M g := by
  rcases h with ⟨e, _, h⟩ | h
  · exact ⟨_, _, theta_bounds_of_weighted_tangent h, rigidity_level_dvd_scaled_level e⟩
  choose M hM h using fun g => h g 1 one_pos
  have ne (g) : 8 * twiceFactorialPeriodBound g * M g ≠ 0 := mul_ne_zero (by unfold twiceFactorialPeriodBound; positivity) (hM g).ne'
  choose C hC using fun g => h g _ (ne g).bot_lt (dvd_mul_left _ _)
  refine ⟨_, fun g d => g + 1 + ⌈C g d⌉₊, fun g => ⟨ne g, (dvd_mul_right _ _).mul_right _, fun L _ _ z => ?_⟩,
    fun g => (dvd_mul_left _ _).mul_right _⟩
  obtain ⟨y, hy, e⟩ := z.exists_theta_constants_same_height (ne g)
  have := e ▸ (hC g _ _ z.siegelProof L _ y rfl hy).trans (add_le_add_right (Nat.le_ceil _) _)
  have l : 0 ≤ Real.log |(NumberField.discr L : ℝ)| := (Real.log_intCast_nonneg _).trans_eq (Real.log_abs _).symm
  push_cast
  nlinarith [logHeight_nonneg z.y, mul_nonneg ⌈C g (finrank ℚ L)⌉₊.cast_nonneg l, g.cast_nonneg (α := ℝ)]

theorem effective_period_data_and_finiteness (h : HeightFunctions.CenteredGaussianCombinations ∨ ArithmeticCore.AbelianHeights2.thetaHeightDiscriminantBound) : EffectivePeriodLatticeData ∧ EffectivePeriodLatticeFiniteness :=
  have ⟨_, _, h, level⟩ := exists_divisible_theta_estimates h
  have k := period_bounds_of_theta_estimates effective_period_lattice_realization effective_theta_height_transfer h level
  ⟨k, effective_finiteness_of_period_data k⟩

end PeriodLatticeRealization
