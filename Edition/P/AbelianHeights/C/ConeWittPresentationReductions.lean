/- Reading edition
Defines reduced presentations of a cone ideal over a field and the Witt-vector statements
linking derivation lifts, homogeneous encodings, and nonvanishing families, then records
the implications reducing regular centers to these inputs.
-/

module
public import P.AbelianHeights.C.ConeAtlasAndWittRepresentationCriteria

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial SlotRelation

structure Cone.ReducedPresentation (𝒞 : Cone) {k : Type} [Field k]
    (J : Ideal (MvPolynomial (𝒞.θ ⊕ 𝒞.η) k)) {𝒮 : ProductCompatibility k} (𝒜 : LiftingAtlas 𝒮) where
  toBase : MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ →+* 𝒮.Base
  projection2 : MvPolynomial (𝒞.θ ⊕ 𝒞.η) k →ₐ[k] 𝒮.Red
  quotientSurjective : Function.Surjective toBase
  projectionSurjective : Function.Surjective projection2
  kerProjection : RingHom.ker toBase = 𝒞.I
  mapBot2 : RingHom.ker projection2 = 𝒞.I.map (map (Int.castRingHom k)) ⊔ J
  redToBase : ∀ G, 𝒮.red (toBase G) = projection2 (map (Int.castRingHom k) G)
  exists_homogeneous_chart_numerator : ∀ d, ∀ c ∈ 𝒮.grade d, ∃ G, G.IsWeightedHomogeneous 𝒞.lossWeight d ∧ projection2 G = c
  index : 𝒮.Frame ↪ 𝒞.Φ
  final_consequence : 𝒮.Frame → 𝒮.Coord → 𝒞.θ
  frame_eq : ∀ f i, 𝒮.frame f i = toBase (X (.inl (final_consequence f i)))
  jacobianEq : ∀ f, 𝒮.jacobian f = toBase (𝒞.W (index f))
  mapSpec : ∀ φ, φ ∉ Set.range index → projection2 (map (Int.castRingHom k) (𝒞.W φ)) = 0
  covers : ∀ (A : Type) [CommRing A] (x : 𝒮.Red →+* A) (α : 𝒞.A),
    IsUnit (x (𝒮.red (toBase (𝒞.Δ α)))) → 𝒜.AdmissibleCondition x
  regular : ∀ (x : 𝒮.Red →ₐ[k] k) (α : 𝒞.A), x (𝒮.red (toBase (𝒞.Δ α))) ≠ 0 →
    𝒜.Regular2 (x : 𝒮.Red →+* k) ∧ ∃ f, x (𝒮.red (𝒮.jacobian f)) ≠ 0

def Cone.AtlasPresentation.toReducedPresentation2 {𝒞 : Cone} {k : Type} [Field k] {𝒮 : ProductCompatibility k} {𝒜 : LiftingAtlas 𝒮}
    (ρ : 𝒞.AtlasPresentation 𝒜) : 𝒞.ReducedPresentation ⊥ 𝒜 :=
  { ρ with mapBot2 := by rw [sup_bot_eq, ρ.mapBot2] }

def Cone.rootIdeal (𝒞 : Cone) (root : MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ) {k : Type} [Field k] (ω : k) :
    Ideal (MvPolynomial (𝒞.θ ⊕ 𝒞.η) k) :=
  Ideal.span {map (Int.castRingHom k) root - C ω}

def Cone.hasSeparableRootPresentations (𝒞 : Cone) (g e b : ℕ) : Prop :=
  ∃ (root : MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ) (q : Polynomial ℤ) (p₀ : ℕ),
    root.IsWeightedHomogeneous 𝒞.lossWeight 0 ∧ q.Monic ∧ Polynomial.aeval root q ∈ 𝒞.I ∧
    ∀ (p : ℕ) [Fact p.Prime], p₀ < p → (q.map (Int.castRingHom (PrimeCoordinates.PrimeFieldClosure p))).Separable ∧
      ∀ ω : PrimeCoordinates.PrimeFieldClosure p, Polynomial.aeval ω q = 0 →
        ∃ (𝒮 : ProductCompatibility (PrimeCoordinates.PrimeFieldClosure p)) (𝒜 : LiftingAtlas 𝒮),
          Nonempty (𝒞.ReducedPresentation (𝒞.rootIdeal root ω) 𝒜) ∧ 𝒮.dim = g ∧
            𝒮.lossWeight p = (p * e + b : ℕ)

def Cone.hasWittNonvanishingFamily (𝒞 : Cone) (p : ℕ) [Fact p.Prime] {k : Type} [Field k]
    (J : Ideal (MvPolynomial (𝒞.θ ⊕ 𝒞.η) k)) (g w c : ℕ) : Prop :=
  ∀ (D : Type) [Finite D] (x : D → CoordinateFamily p (𝒞.θ ⊕ 𝒞.η) k), (∀ j, 𝒞.IsPoint2 (x j)) →
    (∀ j, ∀ G ∈ J, aeval (fun l => (x j l).coeff 0) G = 0) →
      ∃ P : 𝒞.Φ → CoordPolynomial k 𝒞.depth,
        (∀ f, (P f).IsWeightedHomogeneous (fun v => 𝒞.lossWeight v.1.1 * p ^ v.1.2) w ∧
          (P f).totalDegree ≤ w + c ∧ weightedTotalDegree (fun v => v.1.2) (P f) ≤ g) ∧
        (∀ j, ∃ f, ev k _ (x j) (P f) ≠ 0) ∧
        ∀ (A : Type) [CommRing A] [Algebra k A] (y : CoordinateFamily p (𝒞.θ ⊕ 𝒞.η) A), 𝒞.IsPoint2 y →
          (∀ G ∈ J, aeval (fun l => (y l).coeff 0) G = 0) →
          (∀ f f', (aeval y (𝒞.W f')).coeff 0 ^ (p * g) * ev k _ y (P f) =
            (aeval y (𝒞.W f)).coeff 0 ^ (p * g) * ev k _ y (P f')) ∧
          ∀ f (t : WittVector p A), t.coeff 0 = 1 →
            ev k _ (fun l => t ^ 𝒞.lossWeight l * y l) (P f) = ev k _ y (P f)

namespace SlotRelation

def regularCentersOfPresentations : Prop :=
  ∀ (𝒞 : Cone) (g e b : ℕ), 0 < g → 𝒞.hasSeparableRootPresentations g e b → 𝒞.WittLiftProperty g e b

def wittLiftToDerivation : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharP k p] (𝒞 : Cone)
    (J : Ideal (MvPolynomial (𝒞.θ ⊕ 𝒞.η) k)) (𝒮 : ProductCompatibility k) (𝒜 : LiftingAtlas 𝒮)
    (ρ : 𝒞.ReducedPresentation J 𝒜) (A : Type) [CommRing A] [Algebra k A]
    (y : CoordinateFamily p (𝒞.θ ⊕ 𝒞.η) A), (∀ G ∈ 𝒞.I, aeval y G = 0) →
    (∀ G ∈ J, aeval (fun l => (y l).coeff 0) G = 0) →
      ∃ (x : 𝒮.Red →ₐ[k] A) (δ : 𝒮.Base → A), IsPDerivation p ((x : 𝒮.Red →+* A).comp 𝒮.red) 1 δ ∧
        (∀ l, x (ρ.projection2 (X l)) = (y l).coeff 0) ∧
        (∀ G, x (𝒮.red (ρ.toBase G)) = (aeval y G).coeff 0) ∧
        ∀ G, δ (ρ.toBase G) = (aeval y G).coeff 1

def derivationImpliesWittLift : Prop := WittSecondCoeffPDerivation → wittLiftToDerivation

def homogeneousWittEncoding : Prop :=
  ∀ 𝒞 : Cone, ∃ c : ℕ, ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k]
    (J : Ideal (MvPolynomial (𝒞.θ ⊕ 𝒞.η) k)) (𝒮 : ProductCompatibility k) (𝒜 : LiftingAtlas 𝒮)
    (ρ : 𝒞.ReducedPresentation J 𝒜) (f : 𝒮.Frame) (w : ℕ) (P : MvPolynomial 𝒮.Coord 𝒮.Red),
    (∀ I : 𝒮.Coord →₀ ℕ, P.coeff I = 0 ∨
      ∃ d : ℕ, d + p * I.degree = w ∧ P.coeff I ∈ 𝒮.grade d) →
      ∃ Q : CoordPolynomial k 𝒞.depth, Q.IsWeightedHomogeneous (fun v => 𝒞.lossWeight v.1.1 * p ^ v.1.2) w ∧
        Q.totalDegree ≤ w + c ∧ weightedTotalDegree (fun v => v.1.2) Q ≤ P.totalDegree ∧
        ∀ (A : Type) [CommRing A] [Algebra k A] (y : CoordinateFamily p (𝒞.θ ⊕ 𝒞.η) A) (x : 𝒮.Red →ₐ[k] A),
          (∀ l, x (ρ.projection2 (X l)) = (y l).coeff 0) → ev k _ y Q =
            eval₂ (x : 𝒮.Red →+* A) (fun i => (y (.inl (ρ.final_consequence f i))).coeff 1) P

def boundedRepsImplyEncoding : Prop := BoundedHomogeneousRepresentatives2 → homogeneousWittEncoding

def wittNonvanishingFamilyExists : Prop :=
  ∀ 𝒞 : Cone, ∃ c : ℕ, ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharP k p] [Infinite k]
    (J : Ideal (MvPolynomial (𝒞.θ ⊕ 𝒞.η) k)) (𝒮 : ProductCompatibility k) (𝒜 : LiftingAtlas 𝒮) (w : ℕ),
    Nonempty (𝒞.ReducedPresentation J 𝒜) → 0 < 𝒮.dim → 𝒮.lossWeight p = w →
      𝒞.hasWittNonvanishingFamily p J 𝒮.dim w c

def nonvanishingFromInputs : Prop :=
  WittSecondCoeffPDerivation → wittLiftToDerivation → homogeneousWittEncoding → FiniteFamilyNonvanishing → wittNonvanishingFamilyExists

def nonvanishingImpliesRegularCenters : Prop := wittNonvanishingFamilyExists → regularCentersOfPresentations

end SlotRelation

end ArithmeticCore.AbelianHeights2
