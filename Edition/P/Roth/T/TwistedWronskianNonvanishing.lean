/- Reading edition
Uses that the p-th iterate acts as a scaled derivative to prove linear independence
of the first iterates of a nonzero polynomial. It then proves nonvanishing of the
twisted Wronskian determinant when Q is nonzero, its degree is below p, and the
scaling exponent lies between zero and p. Warning: `hIterDeriv3` carries two
meanings. In the final theorem it is the degree bound, not the scaled derivative
identity.
-/

module
public import P.Roth.B.BoundedAnnihilatorProofSpecifications
public import P.CoordinateModels.S.SaturationAndDerivationIterates

@[expose] public section

noncomputable section
namespace ArithmeticCore.Roth2.MonicPolynomialData
open AuxiliaryTheory.CoordinateModels.WittPolynomials.OneVariableSplitting

section AdditiveOperators
variable {A : Type*} [CommRing A] {T : Polynomial A →+ Polynomial A}

theorem iterate_mul_eq_scaled_derivative_iterate {p : ℕ} {c : A}
    (hIterDeriv3 : ∀ f, T^[p] f = Polynomial.C c * Polynomial.derivative f) (n : ℕ) (f : Polynomial A) :
    T^[p * n] f = Polynomial.C (c ^ n) * Polynomial.derivative^[n] f := by
  induction n generalizing f with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ, Function.iterate_add_apply, hIterDeriv3, ih, Polynomial.iterate_derivative_C_mul,
      Function.iterate_succ_apply, pow_succ, Polynomial.C_mul, mul_assoc]

variable [IsDomain A] {p : ℕ} [Fact p.Prime] [CharP A p]

theorem iterates_linearIndependent (h : IsPolynomialDerivation T) {c : A} (hc : c ≠ 0)
    (hIterDeriv3 : ∀ f, T^[p] f = Polynomial.C c * Polynomial.derivative f) {f : Polynomial A} (hf : f ≠ 0)
    (hp : f.natDegree < p) : LinearIndependent A fun i : Fin (f.natDegree + 1) => T^[i] f := by
  by_contra hNotLinearIndependent
  obtain ⟨m, hm, hSaturationMem⟩ := exists_mem_saturation_of_not_linearIndependent (fun i => T^[i] f) hNotLinearIndependent
  refine absurd (card_le_of_mem_saturation (v := fun i : Fin m => T^[i] f) (linearIndependent_derivatives hf hp) fun i => ?_)
    (not_le.2 hm)
  refine mem_saturation_of_smul (pow_ne_zero (i : ℕ) hc) ?_
  rw [Polynomial.smul_eq_C_mul, ← iterate_mul_eq_scaled_derivative_iterate hIterDeriv3]
  exact iterate_mem_saturation T h.smul hSaturationMem _

theorem iterate_coeff_matrix_det_ne_zero (h : IsPolynomialDerivation T) {c : A} (hc : c ≠ 0)
    (hIterDeriv3 : ∀ f, T^[p] f = Polynomial.C c * Polynomial.derivative f) {f : Polynomial A} (hf : f ≠ 0)
    (hp : f.natDegree < p) :
    (Matrix.of fun i k : Fin (f.natDegree + 1) => (T^[i] f).coeff k).det ≠ 0 := by
  intro h0
  obtain ⟨g, hg, hgVecMulZero⟩ := Matrix.exists_vecMul_eq_zero_iff.2 h0
  refine hg (funext (Fintype.linearIndependent_iff.1
    (iterates_linearIndependent h hc hIterDeriv3 hf hp) g ?_))
  rw [sum_smul_eq_sum_monomial fun i => h.natDegree_iterate_le f i, hgVecMulZero]
  simp

end AdditiveOperators

section PrimeFixed
variable (p : ℕ) [Fact p.Prime]

theorem twisted_derivative_C2 (b : ℕ) (q : BivariatePolynomial p) : twistedDerivative p b (Polynomial.C q) = Polynomial.C (MvPolynomial.pderiv 0 q) := by
  simp [twistedDerivative, Polynomial.sum_C_index]

theorem twisted_derivative_X2 (b : ℕ) :
    twistedDerivative p b Polynomial.X = Polynomial.C (-(MvPolynomial.C (b : ResidueFieldClosure p) * MvPolynomial.X 1 ^ p * MvPolynomial.X 0 ^ (p - 1))) := by
  simp [twistedDerivative, Polynomial.sum_X_index]

def twistedDerivativeAddHom (hTwistedDerivativeLaws : TwistedDerivativeLaws) (b : ℕ) : AuxiliaryPolynomial2 p →+ AuxiliaryPolynomial2 p :=
  AddMonoidHom.mk' (twistedDerivative p b) fun f g => (hTwistedDerivativeLaws p 0 b 0 f g).2.2.2

theorem twisted_derivative_isSplitGadget (hTwistedDerivativeLaws : TwistedDerivativeLaws) (b : ℕ) : IsPolynomialDerivation (twistedDerivativeAddHom p hTwistedDerivativeLaws b) where
  mul f g := by
    change twistedDerivative p b (f * g) = f * twistedDerivative p b g + g * twistedDerivative p b f
    rw [(hTwistedDerivativeLaws p 0 b 0 f g).2.2.1]
    ring
  const q := ⟨_, twisted_derivative_C2 p b q⟩
  var := ⟨_, twisted_derivative_X2 p b⟩

end PrimeFixed

theorem twisted_wronskian_det_ne_zero (hPremise2 : TwistedDerivativePrimeIterate) (hTwistedDerivativeLaws : TwistedDerivativeLaws) : TwistedDeterminantNonvanishing := by
  intro p _ b T Q hBPos hBLtP hQ hT hIterDeriv3
  subst hT
  haveI : CharP (ResidueFieldClosure p) p := charP_of_injective_algebraMap (algebraMap (ZMod p) (ResidueFieldClosure p)).injective p
  haveI : CharP (BivariatePolynomial p) p := charP_of_injective_algebraMap (algebraMap (ResidueFieldClosure p) (BivariatePolynomial p)).injective p
  have hb : (b : ResidueFieldClosure p) ≠ 0 := by
    rw [Ne, CharP.cast_eq_zero_iff (ResidueFieldClosure p) p]
    exact fun h => absurd (Nat.le_of_dvd hBPos h) (not_le.2 hBLtP)
  have hc : (MvPolynomial.C (b : ResidueFieldClosure p) * MvPolynomial.X 1 ^ p : BivariatePolynomial p) ≠ 0 :=
    mul_ne_zero (by rwa [Ne, MvPolynomial.C_eq_zero]) (pow_ne_zero _ (MvPolynomial.X_ne_zero _))
  exact iterate_coeff_matrix_det_ne_zero (twisted_derivative_isSplitGadget p hTwistedDerivativeLaws b) hc (hPremise2 p b) hQ hIterDeriv3

end ArithmeticCore.Roth2.MonicPolynomialData
