/- Reading edition
Defines rational coordinate changes and polynomial tables encoding monic equations and
traces of generator monomials, together with compatibility conditions and coefficient
maps.
-/

module
public import P.Arithmetic.P.PolynomialTraceThroughPlaneModels

@[expose] public section

noncomputable section

open Polynomial IntermediateField
open scoped Polynomial.Bivariate

namespace ArithmeticCore.FrobeniusProjectiveFiltration

structure PlaneCoordinateData (κ : Type) (R : Type) [CommRing R] where
  G : R[X][Y]
  π : R[X]
  b : R
  ρ : R
  leadingCoeff2 : R
  D : R[X]
  num : κ → R[X][Y]
  wt : κ → ℕ

structure EquationTraceTable (κ : Type) (N : ℕ) (R : Type) [CommRing R] where
  χ : κ → R[X][Y]
  τ : (κ → Fin N) → R[X]

variable {κ : Type} {N : ℕ} {R S : Type} [CommRing R] [CommRing S]

namespace PlaneCoordinateData

variable (L : PlaneCoordinateData κ R)

def filtrationRingMap (f : R →+* S) : PlaneCoordinateData κ S where
  G := L.G.map (mapRingHom f)
  π := L.π.map f
  b := f L.b
  ρ := f L.ρ
  leadingCoeff2 := f L.leadingCoeff2
  D := L.D.map f
  num c := (L.num c).map (mapRingHom f)
  wt := L.wt

def coordPoly3 : R[X] := C L.leadingCoeff2 * (L.π - C L.b)

def coord2 {K : Type} [Field K] [Algebra R K] (x : K) : K := aeval x L.coordPoly3

def value2 {K : Type} [Field K] [Algebra R K] (x y : K) (c : κ) : K :=
  aevalAeval x y (L.num c) / aeval (L.coord2 x) L.D ^ L.wt c

structure GeneratorChangeConditions (n m : ℕ) : Prop where
  hGSpec13 : MonicOfDegree n L.G
  hPiSpec5 : MonicOfDegree m L.π
  unit : L.ρ * L.leadingCoeff2 = 1

end PlaneCoordinateData

namespace EquationTraceTable

variable (t : EquationTraceTable κ N R)

def filtrationRingMap (f : R →+* S) : EquationTraceTable κ N S where
  χ c := (t.χ c).map (mapRingHom f)
  τ γ := (t.τ γ).map f

def constraintCoeffs : Set R := (⋃ c, bivariateCoeffSet (t.χ c)) ∪ ⋃ γ, coeffRange (t.τ γ)

structure TableCompatibility [Fintype κ] (L : PlaneCoordinateData κ R) (n m : ℕ) : Prop where
  monic : ∀ c, MonicOfDegree (n * m) (t.χ c)
  eqn : ∀ c, L.G ∣ ∑ j ∈ Finset.range (n * m + 1), C (((t.χ c).coeff j).comp L.coordPoly3) * L.num c ^ j *
    C (L.D.comp L.coordPoly3) ^ (L.wt c * (n * m - j))
  trace : ∀ γ, t.τ γ * L.D ^ (∑ c, L.wt c * γ c) =
    (iteratedPolynomialTrace n m L.G L.π (∏ c, L.num c ^ (γ c : ℕ))).comp (C L.ρ * X + C L.b)

structure RealizesTraceTable [Fintype κ] {k K : Type} [Field k] [Field K] [Algebra k K] (t : EquationTraceTable κ N k) (T : K)
    (u : κ → K) : Prop where
  eqn : ∀ c, aevalAeval T (u c) (t.χ c) = 0
  trace : ∀ γ : κ → Fin N, Algebra.trace k⟮T⟯ K (∏ c, u c ^ (γ c : ℕ)) = aeval (AdjoinSimple.gen k T) (t.τ γ)

end EquationTraceTable

end ArithmeticCore.FrobeniusProjectiveFiltration
