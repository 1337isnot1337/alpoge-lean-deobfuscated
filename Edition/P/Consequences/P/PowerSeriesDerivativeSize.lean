/- Reading edition
Bounds the numerator size of coordinate derivatives and shows that differentiating a
series with a bounded numerator increases the denominator exponent by two.
-/

module
public import P.Consequences.P.PowerSeriesNumeratorSize
public import P.Consequences.P.PolynomialPowerSeriesChainRule

@[expose] public section

noncomputable section
namespace ArithmeticResults.GeneratedCotangent2.FormalSize
open MvPolynomial ArithmeticCore.V.Vojta

variable {ι T F : Type} [Fintype ι] [Field F] {w : ι → MvPowerSeries T F} {J : MvPolynomial ι ℤ}
  {derivPolys : T → ι → MvPolynomial ι ℤ}

omit [Fintype ι] in
theorem sized_coordinate_pderiv {derivBound5 : ℕ} (hD : ∀ t l, Bounded2 derivBound5 (derivPolys t l))
    (hDerivEq32 : ∀ t l, aeval w J * MvPowerSeries.pderiv t (w l) = aeval w (derivPolys t l)) (t : T) (l : ι) :
    Sized2 w J 1 derivBound5 (MvPowerSeries.pderiv t (w l)) :=
  ⟨derivPolys t l, hD t l, by rw [pow_one, mul_comm]; exact hDerivEq32 t l⟩

theorem Sized2.pderiv2 {m N b jacBound derivBound5 : ℕ} (hcard : Fintype.card ι ≤ m) (hIndexJ : Bounded2 jacBound J)
    (hD : ∀ t l, Bounded2 derivBound5 (derivPolys t l))
    (hDerivEq32 : ∀ t l, aeval w J * MvPowerSeries.pderiv t (w l) = aeval w (derivPolys t l))
    {f : MvPowerSeries T F} (h : Sized2 w J N b f) (t : T) :
    Sized2 w J (N + 2) (N + 2 * b + 2 * jacBound + derivBound5 + m + 1) (MvPowerSeries.pderiv t f) := by
  obtain ⟨A, hA, hfA⟩ := h
  set D := MvPowerSeries.pderiv (R := F) t
  set j := aeval w J
  have hchain : ∀ P : MvPolynomial ι ℤ,
      j * D (aeval w P) = aeval w (∑ l, MvPolynomial.pderiv l P * derivPolys t l) := by
    intro P
    rw [LocalHeightEstimates.pderiv_aeval, Finset.mul_sum, map_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [map_mul, ← hDerivEq32 t l]
    ring
  have hMulPow : ((N : MvPowerSeries T F) * j ^ (N - 1)) * j = N * j ^ N := by
    rcases N with _ | N
    · simp
    · simp [pow_succ, mul_assoc]
  have hquot : D f * j ^ (N + 2) = j * (j * D (aeval w A)) - N * aeval w A * (j * D j) := by
    have hD := congrArg D hfA
    rw [Derivation.leibniz, Derivation.leibniz_pow, smul_eq_mul, smul_eq_mul, nsmul_eq_mul,
      smul_eq_mul] at hD
    rw [← hD, ← hfA]
    linear_combination (-(f * j * D j)) * hMulPow
  refine ⟨J * ∑ l, MvPolynomial.pderiv l A * derivPolys t l -
    C (N : ℤ) * A * ∑ l, MvPolynomial.pderiv l J * derivPolys t l, ?_, ?_⟩
  · have hsum : ∀ {g : ℕ} (P : MvPolynomial ι ℤ), Bounded2 g P →
        Bounded2 (2 * g + derivBound5 + m) (∑ l, MvPolynomial.pderiv l P * derivPolys t l) := fun P hP =>
      Bounded2.mono (by rw [Finset.card_univ]; omega)
        (Bounded2.sum2 Finset.univ _ fun l _ =>
          Bounded2.mul (Bounded2.pderiv2 l hP) (hD t l))
    have hN : Bounded2 N (C (N : ℤ) : MvPolynomial ι ℤ) :=
      bounded_C _ (by simpa using Nat.lt_two_pow_self.le)
    exact Bounded2.sub2
      (Bounded2.mono (by omega) (Bounded2.mul hIndexJ (hsum A hA)))
      (Bounded2.mono (by omega)
        (Bounded2.mul (Bounded2.mul hN hA) (hsum J hIndexJ)))
  · rw [hquot, map_sub, map_mul, map_mul, map_mul, ← hchain, ← hchain, aeval_C]
    simp [j]

end ArithmeticResults.GeneratedCotangent2.FormalSize
