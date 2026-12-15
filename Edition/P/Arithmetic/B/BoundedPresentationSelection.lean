/- Reading edition
Proves that for any lower threshold one can enlarge the size parameter so that the
boundedness and rank conditions persist and a bounded common denominator presentation of
the forms exists.
-/

module
public import P.Arithmetic.C.CommonDenominatorPresentation
public import P.Arithmetic.F.FiniteBoundedIntegerPolynomials
public import P.Arithmetic.B.BoundednessMonotonicity

@[expose] public section

noncomputable section
namespace ArithmeticCore.EffectiveHeights.HeightBoundSpecialization

open StatementData MvPolynomial ArithmeticCore.V ArithmeticCore.V.Vojta

theorem exists_bounded_presentation (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (m k : ℕ) {N : ℕ}
    (f : Fin N → P.K) (g₀ g₁ : ℕ) (hb : FormsBounded2 g₁ P T m k f) (hfr : HasBoundedGaussianWitness g₁ P m k f) :
    ∃ (g : ℕ) (q : MvPolynomial (Fin (P.M + 1)) ℤ) (p : Fin N → MvPolynomial (Fin (P.M + 1)) ℤ),
      g₀ ≤ g ∧ FormsBounded2 g P T m k f ∧ HasBoundedGaussianWitness g P m k f ∧ (∀ i, Bounded2 g (p i)) ∧
        aeval P.x q ≠ 0 ∧ ∀ i, aeval P.x q * f i = aeval P.x (p i) := by
  obtain ⟨q, p, hq, hp⟩ := exists_common_denominator10 P f
  choose s hs using fun i => exists_bounded2 (p i)
  have hle : ∀ i, s i ≤ ∑ j, s j := fun i =>
    Finset.single_le_sum (fun j _ => Nat.zero_le (s j)) (Finset.mem_univ i)
  refine ⟨g₀ + g₁ + ∑ j, s j, q, p, by omega, forms_bounded_mono2 (by omega) hb,
    has_bounded_gaussian_witness_mono2 (by omega) hfr, fun i => bounded_mono156 ((hle i).trans (Nat.le_add_left _ _)) (hs i),
    hq, hp⟩

end ArithmeticCore.EffectiveHeights.HeightBoundSpecialization
