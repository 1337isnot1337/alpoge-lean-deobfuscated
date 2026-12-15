/- Reading edition
Defines iterated derivations, integral coordinate predicates, local normal-crossing frame
statements, valuative center and parameter existence, Kähler rank, and affine
canonical-form reduction propositions.
-/

module
public import P.Arithmetic.S.SmoothProperVarietiesAndHeights
public import P.Vojta.A.ArithmeticHeightReductionStatements

@[expose] public section

noncomputable section
namespace ArithmeticCore.Complete2
open AlgebraicGeometry NumberField Module IsLocalRing ArithmeticCore.V.SchemeSetting2 Variety2

def iterDeriv {S R ι : Type} [CommRing S] [CommRing R] [Algebra S R] (δ : ι → Derivation S R R) (L : List ι) (h : R) :
    R := L.foldr (fun i x => δ i x) h

def jacobianDet4 {S R : Type} [CommRing S] [CommRing R] [Algebra S R] {n : ℕ} (δ : Fin n → Derivation S R R) (u : Fin n → R) :
    R := (Matrix.of fun i j => δ j (u i)).det

def Dominates2 {K : Type} [Field K] (O : ValuationSubring K) {A : Type} [CommRing A] [IsLocalRing A] (ρ : A →+* K) :
    Prop := (∀ a, ρ a ∈ O) ∧ ∀ a ∈ maximalIdeal A, O.valuation (ρ a) < 1

def ContainsCoords {K ι : Type} [Field K] (O : ValuationSubring K) (t : ι → K) : Prop :=
  (∀ q : ℚ, (q : K) ∈ O) ∧ ∀ j, t j ∈ O

def ProductDerivValuationBound : Prop := ∀ (R Γ : Type) [CommRing R] [LinearOrderedCommGroupWithZero Γ] (v : Valuation R Γ) (r : ℕ)
  (δ : Fin r → Derivation ℤ R R) (z : Fin r → R) (h : R), (∀ a, v a ≤ 1) → (∀ i, v (z i) ≠ 0 ∧ v (z i) < 1) →
  IsUnit (jacobianDet4 δ z) → Associated h (∏ i, z i) → ∃ L : Fin r → List (Fin r), (∀ m, (L m).length < r) ∧
    v (jacobianDet4 δ fun m => iterDeriv δ (L m) h) ≠ 0 ∧
      ∏ m, v (iterDeriv δ (L m) h) ≤ v h * v (jacobianDet4 δ fun m => iterDeriv δ (L m) h)

def FormallySmoothDerivationExtend : Prop := ∀ (A R : Type) [CommRing A] [CommRing R] [Algebra A R] [Algebra.FormallySmooth A R]
  (d : Derivation ℤ A A), ∃ δ : Derivation ℤ R R, ∀ a, δ (algebraMap A R a) = algebraMap A R (d a)

def ExtendDerivationAdicCompletion : Prop := ∀ (R : Type) [CommRing R] (I : Ideal R) (d : Derivation ℤ R R),
  ∃ δ : Derivation ℤ (AdicCompletion I R) (AdicCompletion I R), ∀ a, δ (algebraMap R _ a) = algebraMap R _ (d a)

def ExtendDominatingValuation : Prop := ∀ (A R K : Type) [CommRing A] [IsLocalRing A] [CommRing R] [IsLocalRing R] [Algebra A R]
  [Module.Flat A R] [IsLocalHom (algebraMap A R)] [Field K] (ρ : A →+* K) (O : ValuationSubring K), Dominates2 O ρ →
    ∃ (L : Type) (_ : Field L) (O' : ValuationSubring L) (ι : K →+* L) (ρ' : R →+* L),
      ρ'.comp (algebraMap A R) = ι.comp ρ ∧ Dominates2 O' ρ' ∧ O'.comap ι = O

def SelectUnitJacobianSubframe : Prop := ∀ (R : Type) [CommRing R] [IsLocalRing R] (n r : ℕ) (δ : Fin n → Derivation ℤ R R)
  (p : Fin n → R) (z : Fin r → R), Ideal.span (Set.range p) = maximalIdeal R → IsUnit (jacobianDet4 δ p) →
    IsCotangentIndependent z → ∃ l : Fin r ↪ Fin n, IsUnit (jacobianDet4 (δ ∘ l) z)

def LocalNormalCrossingFrame : Prop := ∀ (A K : Type) [CommRing A] [IsLocalRing A] [Field K] (ρ : A →+* K) (O : ValuationSubring K)
  (n : ℕ) (d : Fin n → Derivation ℤ A A) (y p : Fin n → A) (h : A), Dominates2 O ρ →
  (∀ i l, d l (y i) = if i = l then 1 else 0) → Ideal.span (Set.range p) = maximalIdeal A → IsUnit (jacobianDet4 d p) →
  ρ h ≠ 0 → IsNormalCrossing h → ∃ u : Fin n → A,
    (∀ i, (∃ l, u i = y l) ∨ ∃ L : List (Fin n), L.length < n ∧ u i = iterDeriv d L h) ∧ ρ (jacobianDet4 d u) ≠ 0 ∧
      ∏ i, O.valuation (ρ (u i)) ≤ O.valuation (ρ h) * O.valuation (ρ (jacobianDet4 d u))

def LocalFrameReduction : Prop := ProductDerivValuationBound → FormallySmoothDerivationExtend → ExtendDerivationAdicCompletion → ExtendDominatingValuation → SelectUnitJacobianSubframe →
  LocalNormalCrossingFrame

def ValuativeCenterExists : Prop := ∀ (k : Type) [Field k] (V : Variety2 k) (O : ValuationSubring V.K),
  (∀ c : k, algebraMap k V.K c ∈ O) → ∃ x : V.X, ∀ f, IsRegularAt2 x f → f ∈ O

def RegularFractionOnAffine : Prop := ∀ (k : Type) [Field k] (V : Variety2 k) (U : V.X.affineOpens) (x : V.X) (f : V.K),
  x ∈ U.1 → IsRegularAt2 x f → ∃ a b : V.K, (∀ y ∈ U.1, IsRegularAt2 y a ∧ IsRegularAt2 y b) ∧ IsUnitAt2 x b ∧ b * f = a

def AffineCoordinatesExist : Prop := ∀ (k : Type) [Field k] (V : Variety2 k) (U : V.X.affineOpens), (∃ x, x ∈ U.1) →
  ∃ (s : ℕ) (t : Fin s → V.K), AffineCoordinates U t

def ClosedCenterDominating : Prop := ∀ (k : Type) [Field k] (V : Variety2 k) (U : V.X.affineOpens) (O : ValuationSubring V.K),
  (∃ x, x ∈ U.1) → (∀ f, (∀ x ∈ U.1, IsRegularAt2 x f) → f ∈ O) → ∃ x ∈ U.1, IsClosed ({x} : Set V.X) ∧
    ∃ O' ≤ O, Dominates2 O' (algebraMap (V.X.presheaf.stalk x) V.K)

def LocalCoordDifferentialBasis : Prop := ∀ (k : Type) [Field k] (V : Variety2 k) (U : V.X.affineOpens) (s : ℕ) (t : Fin s → V.K)
  (x : V.X), AffineCoordinates U t → x ∈ U.1 → ∃ I : Fin V.dim → Fin s,
    LinearIndependent V.K (fun l => KaehlerDifferential.D k V.K (t (I l))) ∧ ∀ f, IsRegularAt2 x f →
      ∃ c : Fin V.dim → V.K, (∀ l, IsRegularAt2 x (c l)) ∧
        KaehlerDifferential.D k V.K f = ∑ l, c l • KaehlerDifferential.D k V.K (t (I l))

def ClosedPointParametersExist : Prop := ∀ (k : Type) [Field k] [NumberField k] (V : Variety2 k) (x : V.X),
  IsClosed ({x} : Set V.X) → ∃ p : Fin V.dim → V.X.presheaf.stalk x, Ideal.span (Set.range p) = maximalIdeal _ ∧
    ∀ f, IsRegularAt2 x f → ∃ c : Fin V.dim → V.K, (∀ l, IsRegularAt2 x (c l)) ∧
      KaehlerDifferential.D k V.K f = ∑ l, c l • KaehlerDifferential.D k V.K (algebraMap _ V.K (p l))

def KaehlerRankEqDim : Prop := ∀ (k : Type) [Field k] (V : Variety2 k), Module.rank V.K Ω[V.K⁄k] = V.dim

def AffineNormalCrossingFrame : Prop := ∀ (k : Type) [Field k] [NumberField k] (V : Variety2 k) (U : V.X.affineOpens) (s : ℕ)
  (t : Fin s → V.K) (K D : V.Divisor2) (ω : ⋀[V.K]^V.dim Ω[V.K⁄k]) (κ h : V.K) (O : ValuationSubring V.K),
  (∃ x, x ∈ U.1) → AffineCoordinates U t → K.IsDivisorOf2 ω → K.IsEquationOn2 U κ → D.IsNormalCrossings2 →
  D.IsEquationOn2 U h → ContainsCoords O t → ∃ (I : Fin V.dim → Fin s) (d : Fin V.dim → Derivation k V.K V.K)
    (u : Fin V.dim → V.K), (∀ i l, d l (t (I i)) = if i = l then 1 else 0) ∧ (∃ c ∈ O, κ⁻¹ • ω = c • wedge2 (t ∘ I)) ∧
      (∀ i, (∃ l, u i = t l) ∨ ∃ L : List (Fin V.dim), L.length < V.dim ∧ u i = iterDeriv d L h) ∧
        1 ≤ O.valuation (h * jacobianDet4 d u / ∏ i, u i)

def AffineCanonicalFormIntegral : Prop := ∀ (k : Type) [Field k] [NumberField k] (V : Variety2 k) (U : V.X.affineOpens) (s : ℕ)
  (t : Fin s → V.K) (K : V.Divisor2) (ω : ⋀[V.K]^V.dim Ω[V.K⁄k]) (κ : V.K) (O : ValuationSubring V.K),
  (∃ x, x ∈ U.1) → AffineCoordinates U t → K.IsDivisorOf2 ω → K.IsEquationOn2 U κ → ContainsCoords O t →
    ∃ I : Fin V.dim → Fin s, ∃ c ∈ O, κ⁻¹ • ω = c • wedge2 (t ∘ I)

def AffineNormalCrossingReduction : Prop := LocalNormalCrossingFrame → ClosedCenterDominating → LocalCoordDifferentialBasis → ClosedPointParametersExist → KaehlerRankEqDim →
  WedgeSumCollapse → AffineNormalCrossingFrame

def AffineCanonicalFormReduction : Prop := ClosedCenterDominating → LocalCoordDifferentialBasis → WedgeSumCollapse → AffineCanonicalFormIntegral

def LocalDiffBasisOfFractions : Prop := RegularFractionOnAffine → LocalCoordDifferentialBasis

end ArithmeticCore.Complete2
