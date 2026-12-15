/- Reading edition
Proves that if every element of a local extension is a simple root modulo the maximal
ideal of a polynomial over the base, then the residue field extension is separable.
-/

module
public import P.AbelianHeights.V.ValuationSmoothnessStatements

noncomputable section

namespace ArithmeticCore.AbelianHeights2.Neron2.chartOfGaussValuation

open IsLocalRing

public theorem residue_separable_of_simple_roots : ResidueSeparableOfSimpleRoots := by
  intro V O _ _ _ _ _ _ h
  refine ⟨fun y => ?_⟩
  obtain ⟨x, rfl⟩ := IsLocalRing.residue_surjective y
  obtain ⟨q, hQMonic, hQRoot⟩ := h x
  have hAevalMap : ∀ p : Polynomial V, Polynomial.aeval (residue O x) (p.map (algebraMap V (ResidueField V))) =
      residue O (Polynomial.aeval x p) := fun p => by
    rw [Polynomial.aeval_map_algebraMap]
    exact Polynomial.aeval_algebraMap_apply (B := ResidueField O) x p
  have hResRoot : Polynomial.aeval (residue O x) (q.map (algebraMap V (ResidueField V))) = 0 := by
    rw [hAevalMap, IsLocalRing.residue_eq_zero_iff]; exact hQMonic
  have hDerivNeZero : Polynomial.aeval (residue O x)
      (Polynomial.derivative (q.map (algebraMap V (ResidueField V)))) ≠ 0 := by
    rw [Polynomial.derivative_map, hAevalMap, IsLocalRing.residue_ne_zero_iff_isUnit]; exact hQRoot
  have hMapNeZero : q.map (algebraMap V (ResidueField V)) ≠ 0 := by
    intro h0; rw [h0, Polynomial.derivative_zero, map_zero] at hDerivNeZero; exact hDerivNeZero rfl
  have hint : IsIntegral (ResidueField V) (residue O x) :=
    IsAlgebraic.isIntegral (⟨_, hMapNeZero, hResRoot⟩ : IsAlgebraic (ResidueField V) (residue O x))
  obtain ⟨r, hr⟩ := minpoly.dvd (ResidueField V) (residue O x) hResRoot
  refine (Polynomial.separable_iff_derivative_ne_zero (minpoly.irreducible hint)).2 fun h0 => hDerivNeZero ?_
  rw [hr, Polynomial.derivative_mul, h0, zero_mul, zero_add, map_mul, minpoly.aeval, zero_mul]

end ArithmeticCore.AbelianHeights2.Neron2.chartOfGaussValuation
