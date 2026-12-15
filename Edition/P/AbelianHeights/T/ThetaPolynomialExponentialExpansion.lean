/- Reading edition
Expands polynomials in theta constants and theta functions as exponential series in
quadratic and linear exponents, and states coefficient uniqueness, rationality and Galois
twisting properties that assemble into field-of-definition results for the theta relation
ideal.
-/

module
public import P.AbelianHeights.T.ThetaAutomorphismReductionStatements

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open MvPolynomial

variable {g M : ℕ}

abbrev MonomialSlot (m : (ThetaCharacteristic g M ⊕ ThetaCharacteristic g M) →₀ ℕ) : Type :=
  Σ x : ThetaCharacteristic g M ⊕ ThetaCharacteristic g M, Fin (m x)

def slotCharacteristic {m : (ThetaCharacteristic g M ⊕ ThetaCharacteristic g M) →₀ ℕ}
    (s : MonomialSlot m) : ThetaCharacteristic g M :=
  Sum.elim id id s.1

def slotShiftedVector {m : (ThetaCharacteristic g M ⊕ ThetaCharacteristic g M) →₀ ℕ}
    (n : MonomialSlot m → Fin g → ℤ) (s : MonomialSlot m) : Fin g → ℚ :=
  fun j => (n s j : ℚ) + (((slotCharacteristic s).1 j : ℕ) : ℚ) / M

def quadraticExponent {m : (ThetaCharacteristic g M ⊕ ThetaCharacteristic g M) →₀ ℕ}
    (n : MonomialSlot m → Fin g → ℤ) : Matrix (Fin g) (Fin g) ℚ :=
  ∑ s, Matrix.of fun j k => slotShiftedVector n s j * slotShiftedVector n s k

def linearExponent {m : (ThetaCharacteristic g M ⊕ ThetaCharacteristic g M) →₀ ℕ}
    (n : MonomialSlot m → Fin g → ℤ) : Fin g → ℚ :=
  ∑ s, if s.1.isRight then slotShiftedVector n s else 0

def characteristicPhase3 {m : (ThetaCharacteristic g M ⊕ ThetaCharacteristic g M) →₀ ℕ}
    (n : MonomialSlot m → Fin g → ℤ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I *
    ((∑ s, ∑ j, slotShiftedVector n s j * (((slotCharacteristic s).2 j : ℕ) : ℚ) / M : ℚ) : ℂ))

def monomialFourierCoeff (m : (ThetaCharacteristic g M ⊕ ThetaCharacteristic g M) →₀ ℕ)
    (A : Matrix (Fin g) (Fin g) ℚ) (v : Fin g → ℚ) : ℂ :=
  ∑' n : {n : MonomialSlot m → Fin g → ℤ // quadraticExponent n = A ∧ linearExponent n = v},
    characteristicPhase3 n.1

def polyFourierCoeff (P : MvPolynomial (ThetaCharacteristic g M ⊕ ThetaCharacteristic g M) ℂ)
    (A : Matrix (Fin g) (Fin g) ℚ) (v : Fin g → ℚ) : ℂ :=
  ∑ m ∈ P.support, P.coeff m * monomialFourierCoeff m A v

def expCharacter (A : Matrix (Fin g) (Fin g) ℚ) (v : Fin g → ℚ)
    (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ) : ℂ :=
  Complex.exp (Real.pi * Complex.I * ∑ j, ∑ k, (A j k : ℂ) * τ j k +
    2 * Real.pi * Complex.I * ∑ j, (v j : ℂ) * z j)

def thetaEvalVector (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ) :
    ThetaCharacteristic g M ⊕ ThetaCharacteristic g M → ℂ :=
  Sum.elim (thetaConstant M τ) fun c => thetaSeries M τ z c

def constantDegree (m : (ThetaCharacteristic g M ⊕ ThetaCharacteristic g M) →₀ ℕ) : ℕ :=
  ∑ c, m (Sum.inl c)

def functionDegree2 (m : (ThetaCharacteristic g M ⊕ ThetaCharacteristic g M) →₀ ℕ) : ℕ :=
  ∑ c, m (Sum.inr c)

def bihomogeneousPart (d e : ℕ) (P : MvPolynomial (ThetaCharacteristic g M ⊕ ThetaCharacteristic g M) ℂ) :
    MvPolynomial (ThetaCharacteristic g M ⊕ ThetaCharacteristic g M) ℂ :=
  ∑ m ∈ P.support.filter (fun m => constantDegree m = d ∧ functionDegree2 m = e),
    monomial m (P.coeff m)

def ideal_mem_iff_parts_vanish (g M : ℕ) : Prop :=
  ∀ P : MvPolynomial (ThetaCharacteristic g M ⊕ ThetaCharacteristic g M) ℂ,
    P ∈ thetaImageVanishingIdeal g M ↔ ∀ (d e : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ),
      sourceSiegel τ → eval (thetaEvalVector M τ z) (bihomogeneousPart d e P) = 0

def exponent_fibers_finite (g M : ℕ) : Prop :=
  0 < M → ∀ (m : (ThetaCharacteristic g M ⊕ ThetaCharacteristic g M) →₀ ℕ) (A : Matrix (Fin g) (Fin g) ℚ),
    Set.Finite {n : MonomialSlot m → Fin g → ℤ | quadraticExponent n = A}

def monomial_hasSum_expansion (g M : ℕ) : Prop :=
  0 < M → ∀ (m : (ThetaCharacteristic g M ⊕ ThetaCharacteristic g M) →₀ ℕ) (τ : Matrix (Fin g) (Fin g) ℂ)
    (z : Fin g → ℂ), sourceSiegel τ →
    Summable (fun n : MonomialSlot m → Fin g → ℤ =>
        ‖characteristicPhase3 n * expCharacter (quadraticExponent n) (linearExponent n) τ z‖) ∧
      HasSum (fun n : MonomialSlot m → Fin g → ℤ =>
          characteristicPhase3 n * expCharacter (quadraticExponent n) (linearExponent n) τ z)
        (eval (thetaEvalVector M τ z) (monomial m 1))

def poly_hasSum_expansion (g M : ℕ) : Prop :=
  0 < M → ∀ (P : MvPolynomial (ThetaCharacteristic g M ⊕ ThetaCharacteristic g M) ℂ)
    (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ), sourceSiegel τ →
    Summable (fun shiftPair3 : Matrix (Fin g) (Fin g) ℚ × (Fin g → ℚ) =>
        ‖polyFourierCoeff P shiftPair3.1 shiftPair3.2 * expCharacter shiftPair3.1 shiftPair3.2 τ z‖) ∧
      HasSum (fun shiftPair3 : Matrix (Fin g) (Fin g) ℚ × (Fin g → ℚ) =>
          polyFourierCoeff P shiftPair3.1 shiftPair3.2 * expCharacter shiftPair3.1 shiftPair3.2 τ z)
        (eval (thetaEvalVector M τ z) P)

def poly_expansion_of_monomial : Prop :=
  ∀ g M : ℕ, exponent_fibers_finite g M → monomial_hasSum_expansion g M → poly_hasSum_expansion g M

def fourier_coeffs_unique : Prop :=
  ∀ (ι : Type) [Fintype ι] (c : (ι → ℤ) → ℂ), Summable (fun n => ‖c n‖) →
    (∀ t : ι → ℝ, HasSum (fun n => c n *
      Complex.exp (2 * Real.pi * Complex.I * ((∑ i, (n i : ℝ) * t i : ℝ) : ℂ))) 0) → c = 0

def exp_series_coeffs_unique (g : ℕ) : Prop :=
  ∀ (D : ℕ) (c : Matrix (Fin g) (Fin g) ℚ × (Fin g → ℚ) → ℂ), 0 < D →
    (∀ shiftPair3, c shiftPair3 ≠ 0 → shiftPair3.1.IsSymm ∧ (∀ j k, ((D : ℚ) * shiftPair3.1 j k).den = 1) ∧
      ∀ j, ((D : ℚ) * shiftPair3.2 j).den = 1) →
    (∀ (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ), sourceSiegel τ →
      Summable (fun shiftPair3 => ‖c shiftPair3 * expCharacter shiftPair3.1 shiftPair3.2 τ z‖) ∧
        HasSum (fun shiftPair3 => c shiftPair3 * expCharacter shiftPair3.1 shiftPair3.2 τ z) 0) →
    c = 0

def exp_unique_of_fourier_unique : Prop :=
  fourier_coeffs_unique → ∀ g : ℕ, exp_series_coeffs_unique g

def kernel_span_over_subfield : Prop :=
  ∀ (K : Subfield ℂ) (S ι : Type) [Fintype S] (a : ι → S → ℂ), (∀ j s, a j s ∈ K) →
    ∀ p : S → ℂ, (∀ j, ∑ s, p s * a j s = 0) →
      p ∈ Submodule.span ℂ {q : S → ℂ | (∀ s, q s ∈ K) ∧ ∀ j, ∑ s, q s * a j s = 0}

def coeff_cyclotomic_and_integral (g M : ℕ) : Prop :=
  exponent_fibers_finite g M → 0 < M →
    ∀ (m : (ThetaCharacteristic g M ⊕ ThetaCharacteristic g M) →₀ ℕ) (A : Matrix (Fin g) (Fin g) ℚ)
      (v : Fin g → ℚ), monomialFourierCoeff m A v ∈ levelSquaredCyclotomicField M ∧
      (monomialFourierCoeff m A v ≠ 0 → A.IsSymm ∧ (∀ j k, (((M ^ 2 : ℕ) : ℚ) * A j k).den = 1) ∧
        ∀ j, (((M ^ 2 : ℕ) : ℚ) * v j).den = 1)

def galois_twist_monomialCoeff (g M : ℕ) (hM : 0 < M) : Prop :=
  exponent_fibers_finite g M →
  ∀ (φ : ℂ ≃+* ℂ) (k : ℕ), Nat.Coprime k M → φ (rootOfUnityLevelSq M 1) = rootOfUnityLevelSq M k →
    ∀ σ : ThetaCharacteristic g M ≃ ThetaCharacteristic g M, (∀ c, σ c = scaleCharacteristic hM k c) →
    ∀ (m : (ThetaCharacteristic g M ⊕ ThetaCharacteristic g M) →₀ ℕ) (A : Matrix (Fin g) (Fin g) ℚ)
      (v : Fin g → ℚ),
      φ (monomialFourierCoeff m A v) =
        (∏ x ∈ m.support, Sum.elim (galoisTwistPhase M k) (galoisTwistPhase M k) x ^ m x) *
          monomialFourierCoeff (m.mapDomain (Sum.map σ σ)) A v

def galois_twist_polyCoeff (g M : ℕ) (hM : 0 < M) : Prop :=
  ∀ (φ : ℂ ≃+* ℂ) (k : ℕ), Nat.Coprime k M → φ (rootOfUnityLevelSq M 1) = rootOfUnityLevelSq M k →
    ∀ σ : ThetaCharacteristic g M ≃ ThetaCharacteristic g M, (∀ c, σ c = scaleCharacteristic hM k c) →
    ∀ (P : MvPolynomial (ThetaCharacteristic g M ⊕ ThetaCharacteristic g M) ℂ)
      (A : Matrix (Fin g) (Fin g) ℚ) (v : Fin g → ℚ),
      polyFourierCoeff (twistedThetaSubstitution σ (galoisTwistPhase M k) (P.map (φ : ℂ →+* ℂ))) A v =
        φ (polyFourierCoeff P A v)

def galois_poly_of_monomial : Prop :=
  ∀ (g M : ℕ) (hM : 0 < M), exponent_fibers_finite g M → galois_twist_monomialCoeff g M hM →
    galois_twist_polyCoeff g M hM

def bihomogeneous_twist_comm (g M : ℕ) : Prop :=
  ∀ (φ : ℂ ≃+* ℂ) (σ : ThetaCharacteristic g M ≃ ThetaCharacteristic g M) (ε : ThetaCharacteristic g M → ℂ)
    (P : MvPolynomial (ThetaCharacteristic g M ⊕ ThetaCharacteristic g M) ℂ) (d e : ℕ),
    bihomogeneousPart d e (twistedThetaSubstitution σ ε (P.map (φ : ℂ →+* ℂ))) =
      twistedThetaSubstitution σ ε ((bihomogeneousPart d e P).map (φ : ℂ →+* ℂ))

def ideal_galois_stable_assembly : Prop :=
  ∀ (g M : ℕ) (hM : 0 < M), ideal_mem_iff_parts_vanish g M → exponent_fibers_finite g M →
    poly_hasSum_expansion g M → exp_series_coeffs_unique g → coeff_cyclotomic_and_integral g M →
    galois_twist_polyCoeff g M hM → bihomogeneous_twist_comm g M → ThetaIdealTwistInvariance g M hM

def ideal_over_subfield_assembly : Prop :=
  ∀ g M : ℕ, ideal_mem_iff_parts_vanish g M → exponent_fibers_finite g M →
    poly_hasSum_expansion g M → exp_series_coeffs_unique g → coeff_cyclotomic_and_integral g M →
    kernel_span_over_subfield → ThetaIdealCyclotomicSpan g M

end ArithmeticCore.AbelianHeights2
