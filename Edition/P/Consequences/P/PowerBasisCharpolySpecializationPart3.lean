/- Reading edition
Specializes a universal characteristic polynomial identity for power basis multiplication
matrices to any commutative ring by evaluating the indeterminates and mapping the
correction polynomial.
-/

module
public import P.Consequences.Q.QSeriesSectionsAndFrickeScalingPart2

@[expose] public section
namespace ArithmeticResults



private theorem cyclicShift_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (l : ℕ)
    (t : R) : (twistedShiftMatrix l t).map f = twistedShiftMatrix l (f t) := by
  ext s i
  simp only [twistedShiftMatrix, Matrix.map_apply, Matrix.of_apply]
  split_ifs <;> simp

private theorem powerBasisMulMatrix_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (l : ℕ)
    (t : R) (g : Fin l → R) : (twistedCirculantMatrix l t g).map f = twistedCirculantMatrix l (f t) (f ∘ g) := by
  change f.mapMatrix (twistedCirculantMatrix l t g) = _
  simp only [twistedCirculantMatrix, map_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [← cyclicShift_map f l t, ← RingHom.mapMatrix_apply, ← map_pow]
  ext s i
  simp [Matrix.smul_apply]

theorem power_basis_charpoly_of_universal {R : Type*} [CommRing R] {l : ℕ}
    {Q : Polynomial (MvPolynomial (Option (Fin l)) ℤ)}
    (hQ : (twistedCirculantMatrix l (MvPolynomial.X none) fun r => MvPolynomial.X (some r)).charpoly =
        Polynomial.X ^ l - Polynomial.C (∑ r : Fin l,
          MvPolynomial.X none ^ (r : ℕ) * MvPolynomial.X (some r) ^ l) +
        (l : Polynomial (MvPolynomial (Option (Fin l)) ℤ)) * Q) (t : R) (g : Fin l → R) :
    (twistedCirculantMatrix l t g).charpoly =
      Polynomial.X ^ l - Polynomial.C (∑ r : Fin l, t ^ (r : ℕ) * g r ^ l) +
        (l : Polynomial R) *
          Q.map (MvPolynomial.eval₂Hom (Int.castRingHom R) fun i => Option.elim i t g) := by
  set φ := MvPolynomial.eval₂Hom (Int.castRingHom R) fun i : Option (Fin l) => Option.elim i t g
  have hM : (twistedCirculantMatrix l (MvPolynomial.X none) fun r => MvPolynomial.X (some r)).map φ =
      twistedCirculantMatrix l t g := by
    rw [powerBasisMulMatrix_map]
    congr 1 <;> simp [φ, Function.comp_def]
  rw [← hM, Matrix.charpoly_map, hQ]
  simp only [map_sum, map_mul, map_pow, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_pow,
    Polynomial.map_X, Polynomial.map_mul, Polynomial.map_natCast, add_left_inj, sub_right_inj]
  rw [← Polynomial.coe_mapRingHom, map_sum]
  exact Finset.sum_congr rfl fun x _ => by simp [φ]

end ArithmeticResults
