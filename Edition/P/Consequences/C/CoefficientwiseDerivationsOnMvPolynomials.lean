/- Reading edition
Applies a map to every coefficient of a multivariate polynomial, shows this commutes with
ring maps, and builds a derivation on the polynomial ring from a derivation of the
coefficients.
-/

module
public import P.Consequences.D.DifferentialKernelExpansionStatements

@[expose] public section

noncomputable section
namespace ArithmeticResults.Curves2

namespace WeightedDerivativeProperties

variable {E M : Type} [CommRing E]

def mapCoefficients4 (D : E → E) (p : MvPolynomial M E) : MvPolynomial M E :=
  ∑ β ∈ p.support, MvPolynomial.monomial β (D (p.coeff β))

theorem coeff_map_coefficients2 (D : E → E) (hD : D 0 = 0) (p : MvPolynomial M E) (β : M →₀ ℕ) :
    (mapCoefficients4 D p).coeff β = D (p.coeff β) := by
  classical
  unfold mapCoefficients4
  rw [MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [MvPolynomial.notMem_support_iff.mp h, hD]

theorem map_applyCoeffFunctional {E' : Type} [CommRing E'] (D : E → E) (D' : E' → E') (φ : E →+* E') (hD : D 0 = 0)
    (hD' : D' 0 = 0) (h : ∀ g, D' (φ g) = φ (D g)) (p : MvPolynomial M E) :
    MvPolynomial.map φ (mapCoefficients4 D p) = mapCoefficients4 D' (MvPolynomial.map φ p) := by
  ext β
  rw [MvPolynomial.coeff_map, coeff_map_coefficients2 _ hD, coeff_map_coefficients2 _ hD', MvPolynomial.coeff_map, h]

theorem map_combinedCoeffDerivation [Fintype M] {E' : Type} [CommRing E'] (D : M → E → E) (D' : M → E' → E')
    (φ : E →+* E') (hD : ∀ i, D i 0 = 0) (hD' : ∀ i, D' i 0 = 0) (h : ∀ i g, D' i (φ g) = φ (D i g))
    (p : MvPolynomial M E) :
    MvPolynomial.map φ (weightedCoeffDerivative D p) = weightedCoeffDerivative D' (MvPolynomial.map φ p) := by
  change MvPolynomial.map φ (∑ i, MvPolynomial.X i * mapCoefficients4 (D i) p) =
    ∑ i, MvPolynomial.X i * mapCoefficients4 (D' i) (MvPolynomial.map φ p)
  simp only [map_sum, map_mul, MvPolynomial.map_X, map_applyCoeffFunctional _ _ φ (hD _) (hD' _) (h _)]

variable [Algebra ℚ E]

def coeffDerivation3 (D : Derivation ℚ E E) :
    Derivation ℚ (MvPolynomial M E) (MvPolynomial M E) :=
  Derivation.mk'
    { toFun := mapCoefficients4 D
      map_add' := fun p q => by
        ext β
        simp [coeff_map_coefficients2]
      map_smul' := fun r p => by
        ext β
        simp [coeff_map_coefficients2] }
    (fun p q => by
      classical
      ext β
      change (mapCoefficients4 D (p * q)).coeff β = (p * mapCoefficients4 D q + q * mapCoefficients4 D p).coeff β
      rw [coeff_map_coefficients2 _ (map_zero D), MvPolynomial.coeff_mul, map_sum, ← MvPolynomial.lcoeff_apply,
        map_add, MvPolynomial.lcoeff_apply, MvPolynomial.lcoeff_apply, mul_comm q, MvPolynomial.coeff_mul,
        MvPolynomial.coeff_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Derivation.leibniz, coeff_map_coefficients2 _ (map_zero D), coeff_map_coefficients2 _ (map_zero D), smul_eq_mul,
        smul_eq_mul]
      ring)

end WeightedDerivativeProperties

open WeightedDerivativeProperties in
theorem coeff_derivation_extension_properties : WeightedDerivativeProperties := by
  intro E M _ _ _ D
  refine ⟨⟨∑ i, (MvPolynomial.X i : MvPolynomial M E) • coeffDerivation3 (D i), fun p => ?_⟩, ?_⟩
  · rw [← Derivation.coeFnAddMonoidHom_apply, map_sum, Finset.sum_apply]
    simp only [Derivation.coeFnAddMonoidHom_apply, Derivation.smul_apply, smul_eq_mul]
    rfl
  · intro E' _ _ D' φ h f m
    have key : ∀ n, MvPolynomial.map φ ((fun g => weightedCoeffDerivative (fun i => D i) g + f * g)^[n] 1) =
        (fun g => weightedCoeffDerivative (fun i => D' i) g + MvPolynomial.map φ f * g)^[n] 1 := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih, map_add, map_mul,
          map_combinedCoeffDerivation _ _ φ (fun i => map_zero (D i)) (fun i => map_zero (D' i)) h]
    simp only [frobeniusRootMatrix, PowerSeries.coeff_mk, map_rat_smul, key]

end ArithmeticResults.Curves2
