/- Reading edition
Proves that every polynomial over the target ring becomes, after multiplying by a power of
the inverted integer, the specialisation of an integer polynomial.
-/

module
public import P.AbelianHeights.E.ExplicitPresentationStatements

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2.WittVectors2

open MvPolynomial

variable {c ι B : Type} [CommRing B]

private theorem specialise_rename_inr (w : ι → B) (P : MvPolynomial ι ℤ) :
    specializeRight3 c w (rename Sum.inr P) = C (aeval w P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [specializeRight3]
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => rw [map_mul, map_mul, hp, rename_X, map_mul]; simp [specializeRight3]

private theorem specialize_right_X_inl (w : ι → B) (a : c) :
    specializeRight3 c w (X (Sum.inl a)) = X a := by
  simp [specializeRight3]

theorem homogenization_exists_holds : PolynomialDenominatorClearing := by
  intro c ι B _ N w hw F
  induction F using MvPolynomial.induction_on with
  | C b =>
    obtain ⟨k, P, hP⟩ := hw b
    refine ⟨k, rename Sum.inr P, ?_⟩
    rw [specialise_rename_inr, ← hP, map_mul, map_pow, map_natCast]
  | add F G hF hG =>
    obtain ⟨k, P, hP⟩ := hF
    obtain ⟨l, Q, hQ⟩ := hG
    refine ⟨k + l, N ^ l * P + N ^ k * Q, ?_⟩
    rw [map_add, map_mul, map_mul, map_pow, map_pow, map_natCast, ← hP, ← hQ]
    ring
  | mul_X F a hF =>
    obtain ⟨k, P, hP⟩ := hF
    refine ⟨k, P * X (Sum.inl a), ?_⟩
    rw [map_mul, specialize_right_X_inl, ← hP, mul_assoc]

end ArithmeticCore.AbelianHeights2.WittVectors2
