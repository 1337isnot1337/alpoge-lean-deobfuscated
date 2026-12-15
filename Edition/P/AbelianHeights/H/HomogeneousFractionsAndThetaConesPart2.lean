/- Reading edition
Defines homogeneous fractions, localized cone coordinate rings and fiber ideals, then
packages theta cone realizations and their eventual existence at levels divisible by four.
-/

module
public import P.AbelianHeights.T.ThetaConeRegularityStatementPart2
public import P.AbelianHeights.E.EvenThetaProductRadicalMembership
public import P.AbelianHeights.D.DifferentialDatumMorphismsAndMinors

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open MvPolynomial

variable {g : ℕ}

def FunctionField3 (g : ℕ) : Type := FractionRing (SiegelChartAlgebra g)

instance FunctionField3.instField7 : Field (FunctionField3 g) := inferInstanceAs (Field (FractionRing (SiegelChartAlgebra g)))

instance FunctionField3.instBaseAlgebra : Algebra (SiegelChartAlgebra g) (FunctionField3 g) :=
  inferInstanceAs (Algebra (SiegelChartAlgebra g) (FractionRing (SiegelChartAlgebra g)))

instance FunctionField3.instIsFractionRing : IsFractionRing (SiegelChartAlgebra g) (FunctionField3 g) :=
  inferInstanceAs (IsFractionRing (SiegelChartAlgebra g) (FractionRing (SiegelChartAlgebra g)))

instance FunctionField3.instComplexAlgebra : Algebra ℂ (FunctionField3 g) :=
  ((algebraMap (SiegelChartAlgebra g) (FunctionField3 g)).comp (algebraMap ℂ (SiegelChartAlgebra g))).toAlgebra

instance FunctionField3.instComplexScalarTower : IsScalarTower ℂ (SiegelChartAlgebra g) (FunctionField3 g) :=
  IsScalarTower.of_algebraMap_eq fun _ => rfl

instance FunctionField3.instRatAlgebra : Algebra ℚ (FunctionField3 g) :=
  ((algebraMap (SiegelChartAlgebra g) (FunctionField3 g)).comp (algebraMap ℚ (SiegelChartAlgebra g))).toAlgebra

instance FunctionField3.instRatScalarTower : IsScalarTower ℚ (SiegelChartAlgebra g) (FunctionField3 g) :=
  IsScalarTower.of_algebraMap_eq fun _ => rfl

def IsHomogeneousFraction (d : ℕ) (x : FunctionField3 g) : Prop :=
  ∃ (e : ℕ) (P Q : SiegelChartAlgebra g), Q ≠ 0 ∧ isHomogeneousInScale (d + e) P ∧ isHomogeneousInScale e Q ∧
    x * algebraMap (SiegelChartAlgebra g) (FunctionField3 g) Q = algebraMap (SiegelChartAlgebra g) (FunctionField3 g) P

namespace Cone

variable (𝒞 : Cone)

abbrev CoordinateRing3 : Type := MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ ⧸ 𝒞.I

abbrev coordinateClass (G : MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ) : 𝒞.CoordinateRing3 := Ideal.Quotient.mk 𝒞.I G

abbrev LocalizedCoordinateRing3 (u : MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ) : Type := Localization.Away (𝒞.coordinateClass u)

def fiberIdeal {k : Type} [Field k] (u : MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ) (ω : k) :
    Ideal (MvPolynomial (𝒞.θ ⊕ 𝒞.η) k) :=
  𝒞.I.map (MvPolynomial.map (Int.castRingHom k)) ⊔
    Ideal.span {MvPolynomial.map (Int.castRingHom k) u - MvPolynomial.C ω}

abbrev thetaPoint {M : ℕ} (thetaEquiv : 𝒞.θ ≃ ThetaCharacteristic g M) (value : 𝒞.η → Matrix (Fin g) (Fin g) ℂ → ℂ)
    (τ : Matrix (Fin g) (Fin g) ℂ) : 𝒞.θ ⊕ 𝒞.η → ℂ :=
  𝒞.thetaConePoint thetaEquiv (fun y => value y τ) τ

end Cone

structure ThetaConeRealization (g M : ℕ) where
  cone : Cone
  thetaEquiv : cone.θ ≃ ThetaCharacteristic g M
  frameEquiv : cone.Φ ≃ Frame g M
  value : cone.η → Matrix (Fin g) (Fin g) ℂ → ℂ
  c : ℕ
  hCPos9 : 0 < c
  k₁_eq : cone.k₁ = thetaFrameExponent g
  vanishing3 : ∀ τ : Matrix (Fin g) (Fin g) ℂ, sourceSiegel τ →
    (∀ G ∈ cone.I, aeval (cone.thetaPoint thetaEquiv value τ) G = 0) ∧
    (∃ α, aeval (cone.thetaPoint thetaEquiv value τ) (cone.Δ α) ≠ 0) ∧
    (∃ f, aeval (cone.thetaPoint thetaEquiv value τ) (cone.W f) ≠ 0) ∧
    ∀ f, aeval (cone.thetaPoint thetaEquiv value τ) (cone.W f) = c * thetaFrameDeterminant M τ (frameEquiv f)
  ρ : MvPolynomial (cone.θ ⊕ cone.η) ℤ →+* FunctionField3 g
  hRhoDef4 : RingHom.ker ρ = cone.I
  hRhoX2 : ∀ a, ρ (X (Sum.inl a)) = algebraMap (SiegelChartAlgebra g) (FunctionField3 g) (thetaGenerator M (thetaEquiv a))
  hWEvaluation : ∀ f, ρ (cone.W f) = c * algebraMap (SiegelChartAlgebra g) (FunctionField3 g) (frameJacobianForm M (frameEquiv f))
  D : (Fin g → ThetaCharacteristic g M) → MvPolynomial (cone.θ ⊕ cone.η) ℤ
  hDSize : ∀ E, (D E).IsWeightedHomogeneous cone.lossWeight (g + 2)
  hD4 : ∀ E, ρ (D E) = c * algebraMap (SiegelChartAlgebra g) (FunctionField3 g) (scaledGradientDet M E)
  root : MvPolynomial (cone.θ ⊕ cone.η) ℤ
  hRootWeightZero : root.IsWeightedHomogeneous cone.lossWeight 0
  hRhoRoot : ρ root = algebraMap ℂ (FunctionField3 g) (thetaRootOfUnity M)
  r : ℕ
  ch : Fin r → MvPolynomial (cone.θ ⊕ cone.η) ℤ
  hChHomogeneous : ∀ k, (ch k).IsWeightedHomogeneous cone.lossWeight (4 ^ g)
  hChExpansion : ∀ k, ∃ n : (ThetaCharacteristic g 2 → ThetaCharacteristic g M) → ℤ,
    (∀ σ, n σ ≠ 0 → IsParityLift σ) ∧
      ρ (ch k) = ∑ σ, (n σ : FunctionField3 g) *
        algebraMap (SiegelChartAlgebra g) (FunctionField3 g) (selectedThetaProduct M σ).1
  hChNonzero : ∀ k, ch k ∉ cone.I
  hPolynomialLift : ∀ F ∈ thetaJacobianAlgebra g M, ∃ (n : ℕ) (G : MvPolynomial (cone.θ ⊕ cone.η) ℤ),
    0 < n ∧ ρ G = n * algebraMap (SiegelChartAlgebra g) (FunctionField3 g) F
  reduceExists : ∀ (G : MvPolynomial (cone.θ ⊕ cone.η) ℤ) k, ∃ (m : ℕ) (F : SiegelChartAlgebra g),
    F ∈ thetaJacobianAlgebra g M ∧ ρ G * ρ (ch k) ^ m = algebraMap (SiegelChartAlgebra g) (FunctionField3 g) F
  hHomogeneousLift : ∀ (G : MvPolynomial (cone.θ ⊕ cone.η) ℤ) d,
    G.IsWeightedHomogeneous cone.lossWeight d → IsHomogeneousFraction d (ρ G)
  N₀ : ℕ
  hNPos17 : 0 < N₀
  smooth : ∀ N : ℕ, N₀ ∣ N → ∀ k, Algebra.Smooth ℤ (cone.LocalizedCoordinateRing3 (C (N : ℤ) * ch k))
  spanTop : ∀ N : ℕ, N₀ ∣ N → ∀ k, Ideal.span (Set.range fun f =>
    algebraMap cone.CoordinateRing3 (cone.LocalizedCoordinateRing3 (C (N : ℤ) * ch k)) (cone.coordinateClass (cone.W f))) = ⊤
  spanDivisors : ∀ N : ℕ, N₀ ∣ N → ∀ k, Ideal.span (Set.range fun E =>
    algebraMap cone.CoordinateRing3 (cone.LocalizedCoordinateRing3 (C (N : ℤ) * ch k)) (cone.coordinateClass (D E))) = ⊤
  polynomialJacobianCoords : ∀ N : ℕ, N₀ ∣ N → ∀ k f, cone.W f ∉ cone.I →
    SlotRelation.JacobianCoordinates ℤ (fun s => algebraMap cone.CoordinateRing3 (cone.LocalizedCoordinateRing3 (C (N : ℤ) * ch k))
      (cone.coordinateClass (X (Sum.inl (thetaEquiv.symm (frameEquiv f s))))))
      (algebraMap cone.CoordinateRing3 (cone.LocalizedCoordinateRing3 (C (N : ℤ) * ch k)) (cone.coordinateClass (cone.W f)))
  Φ : Polynomial ℤ
  hPhiMonic : Φ.Monic
  hReduction13 : Polynomial.aeval root Φ ∈ cone.I
  hPhiSeparable : ∀ p : ℕ, p.Prime → ¬p ∣ N₀ → (Φ.map (Int.castRingHom (ZMod p))).Separable
  k₁ : Fin r
  k₂ : Fin r
  fibre : ∀ p : ℕ, p.Prime → ¬p ∣ N₀ → ∀ (k : Type) [Field k] [CharP k p] (ω : k),
    Polynomial.aeval ω Φ = 0 →
    (cone.fiberIdeal root ω).IsPrime ∧
    (∀ k', ch k' ∉ cone.I → MvPolynomial.map (Int.castRingHom k) (ch k') ∉ cone.fiberIdeal root ω) ∧
    (∀ f, cone.W f ∉ cone.I → MvPolynomial.map (Int.castRingHom k) (cone.W f) ∉ cone.fiberIdeal root ω) ∧
    (∀ E, D E ∉ cone.I → MvPolynomial.map (Int.castRingHom k) (D E) ∉ cone.fiberIdeal root ω) ∧
    RingTheory.Sequence.IsRegular (MvPolynomial (cone.θ ⊕ cone.η) k ⧸ cone.fiberIdeal root ω)
      [Ideal.Quotient.mk (cone.fiberIdeal root ω) (MvPolynomial.map (Int.castRingHom k) (ch k₁)),
        Ideal.Quotient.mk (cone.fiberIdeal root ω) (MvPolynomial.map (Int.castRingHom k) (ch k₂))]
  hDeltaDivisors : ∀ α, ∃ k f E, cone.W f ∉ cone.I ∧ D E ∉ cone.I ∧ ch k * D E * cone.W f ∣ cone.Δ α
  radicalMem : ∀ k f E,
    C (N₀ : ℤ) * ch k * D E * cone.W f ∈ (cone.I ⊔ Ideal.span (Set.range cone.Δ)).radical

def EventualThetaConeRealization : Prop :=
  ∀ g : ℕ, 2 ≤ g → ∃ M₀ : ℕ, ∀ M : ℕ, 0 < M → M₀ ≤ M → 4 ∣ M → Nonempty (ThetaConeRealization g M)

theorem ThetaConeRealization.is_lattice_theta {M : ℕ} (T : ThetaConeRealization g M) : T.cone.HasThetaFrameRealization g M :=
  ⟨T.k₁_eq, T.thetaEquiv, T.frameEquiv, T.value, T.c, by exact_mod_cast T.hCPos9.ne', T.vanishing3⟩

end ArithmeticCore.AbelianHeights2
