/- Reading edition
Uses regularity, algebraic independence and nonexceptionality assumptions to show that a
bounded polynomial nonzero at a general point remains nonzero after specialisation.
-/

module
public import P.Consequences.C.CoordinateEliminationBounds
import P.Vojta.P.PolynomialCoefficientNormEstimates

@[expose] public section

namespace ArithmeticResults.GeneratedCotangent2.Vojta

open MvPolynomial ArithmeticCore.V.Vojta

theorem aeval_ne_zero_of_specialises {G : ℕ → ℕ} (hnorm : Size2.SpecialisationVanishingBound G) (hRegular5 : Size2.Unramified2 G)
    (hgen : Field.JacobianStatement) {ι F K : Type} [Fintype ι] [Field F] [Field K] [CharZero K]
    {T : Finset ι} {ρ : ι → MvPolynomial ι ℤ} {x : ι → F} {m : ℕ}
    (hx : IsRegularSystemAt T ρ x) (hρ : ∀ i ∉ T, Bounded2 m (ρ i)) (hcard : Fintype.card ι ≤ m)
    (w : ι → K) (hw : Specialises2 w x) (hRho2 : ∀ i ∉ T, aeval w (ρ i) = 0)
    (hind : AlgebraicIndependent ℚ fun t : T => w t)
    (hBelowFind : ¬ Exceptional2 (G (max m (G m))) fun t : T => x t) (h : MvPolynomial ι ℤ)
    (hh : Bounded2 m h) (hNonzero : aeval w h ≠ 0) : aeval x h ≠ 0 := by
  intro hZeroTerm
  apply hBelowFind
  have hRegular19 : IsRegularSystemAt T ρ w := hgen ι K F T ρ w x hw hRho2 hx
  have halg : ∀ l, AlgOfSize2 (G m) (fun t : T => w t) (w l) :=
    hRegular5 m ι K T ρ w hcard hρ hRegular19
  let E : IndependentParameterField := { K := K, τ := {t // t ∈ T}, y := fun t => w t, indep := hind }
  obtain ⟨H, hHNonneg, hErrorBound, hHx⟩ := hnorm E (max m (G m)) ι w Subtype.val h rfl
    (fun l => AlgOfSize2.mono (le_max_right _ _) (halg l)) (Bounded2.mono (le_max_left _ _) hh) hNonzero
  exact ⟨H, hHNonneg, hErrorBound, hHx F x hw hZeroTerm⟩

end ArithmeticResults.GeneratedCotangent2.Vojta
