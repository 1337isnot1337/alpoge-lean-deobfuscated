/- Reading edition
Computes the weight shift of a Witt coordinate derivation and its scaled iterates to
establish weighted homogeneity of the truncated Taylor operator.
-/

import P.ExplicitBounds.W.WeightedHomogeneityCalculus
import P.ExplicitBounds.W.WittCurveCoordinatesAndHomogenization

noncomputable section
namespace ArithBounds.Curves2

variable {K : Type} [Field K]

theorem witt_derivation_apply (p : ℕ) (u : CurveWittPolynomial K) :
    correctedWittSDerivation p K u = MvPolynomial.pderiv ((1 : Fin 3), (0 : Fin 2)) u -
      MvPolynomial.X ((1 : Fin 3), (0 : Fin 2)) ^ (p - 1) * MvPolynomial.pderiv ((1 : Fin 3),
        (1 : Fin 2)) u := by
  simp [correctedWittSDerivation]

private theorem witt_derivation_weighted_homogeneous {p : ℕ} (hp : 1 ≤ p) (a : ℕ) {u : CurveWittPolynomial K}
    {n : ℤ} (hu : u.IsWeightedHomogeneous (fun v => (curveWittWeights a p v : ℤ)) n) :
    (correctedWittSDerivation p K u).IsWeightedHomogeneous (fun v => (curveWittWeights a p v : ℤ)) (n - a) := by
  have e0 : (curveWittWeights a p ((1 : Fin 3), (0 : Fin 2)) : ℤ) = a := by
    simp [curveWittWeights, curveWeights]
  have e1 : (curveWittWeights a p ((1 : Fin 3), (1 : Fin 2)) : ℤ) = p * a := by
    simp [curveWittWeights, curveWeights]
  have h0 := isWeightedHomogeneous_pderiv hu ((1 : Fin 3), (0 : Fin 2))
  have h1 := ((MvPolynomial.isWeightedHomogeneous_X K _ ((1 : Fin 3), (0 : Fin 2))).pow
    (p - 1)).mul (isWeightedHomogeneous_pderiv hu ((1 : Fin 3), (1 : Fin 2)))
  rw [e0] at h0 h1
  rw [e1] at h1
  rw [witt_derivation_apply]
  refine isWeightedHomogeneous_sub h0 ?_
  convert h1 using 1
  rw [nsmul_eq_mul, Nat.cast_sub hp]
  ring

private theorem scaled_derivative_weighted_homogeneous {p : ℕ} (hp : 1 ≤ p) (a : ℕ)
    {g u : CurveWittPolynomial K} {eg e : ℤ}
    (hg : g.IsWeightedHomogeneous (fun v => (curveWittWeights a p v : ℤ)) eg)
    (hu : u.IsWeightedHomogeneous (fun v => (curveWittWeights a p v : ℤ)) e) (j : ℕ) :
    (scaledDerivativeIterate (correctedWittSDerivation p K) g u (j + 1)).IsWeightedHomogeneous
      (fun v => (curveWittWeights a p v : ℤ)) (e + j * eg - (j + 1) * a) := by
  induction j with
  | zero => simpa [scaledDerivativeIterate] using witt_derivation_weighted_homogeneous hp a hu
  | succ j ih =>
    have h1 := hg.mul (witt_derivation_weighted_homogeneous hp a ih)
    have h2 := (MvPolynomial.isWeightedHomogeneous_C _ ((2 * j + 1 : ℕ) : K)).mul
      ((witt_derivation_weighted_homogeneous hp a hg).mul ih)
    rw [map_natCast] at h2
    refine isWeightedHomogeneous_sub ?_ ?_
    · convert h1 using 1
      push_cast
      ring
    · convert h2 using 1
      push_cast
      ring

theorem truncated_taylor_weighted_homogeneous {p : ℕ} (hp : 1 ≤ p) (a : ℕ) {g w0 u : CurveWittPolynomial K}
    {eg e : ℤ}
    (hg : g.IsWeightedHomogeneous (fun v => (curveWittWeights a p v : ℤ)) eg)
    (hw : w0.IsWeightedHomogeneous (fun v => (curveWittWeights a p v : ℤ)) (eg + a))
    (hu : u.IsWeightedHomogeneous (fun v => (curveWittWeights a p v : ℤ)) e) :
    (scaledTaylorSum p (correctedWittSDerivation p K) g w0 u).IsWeightedHomogeneous (fun v => (curveWittWeights a p v : ℤ))
      (e + 2 * p * eg) := by
  refine MvPolynomial.IsWeightedHomogeneous.add ?_ (isWeightedHomogeneous_sum _ _ ?_)
  · convert (hg.pow (2 * p)).mul hu using 1
    ring
  · intro j hj
    obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by grind⟩
    have hk : 2 * (k + 1) ≤ 2 * p + 1 := by grind
    have h := ((((isWeightedHomogeneous_neg hw).pow (k + 1)).mul
      (MvPolynomial.isWeightedHomogeneous_C _ (((k + 1).factorial : K)⁻¹))).mul
      (hg.pow (2 * p + 1 - 2 * (k + 1)))).mul (scaled_derivative_weighted_homogeneous hp a hg hu k)
    rw [MvPolynomial.algebraMap_eq]
    convert h using 1
    simp only [nsmul_eq_mul, Nat.cast_sub hk]
    push_cast
    ring

end ArithBounds.Curves2
