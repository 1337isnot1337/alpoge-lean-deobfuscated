/- Reading edition
Defines patch data for smooth charts giving logarithmic charts, including chart units,
graded-to-chart maps, form data, compatibility of forms with minors, and gradings matched
to the scaling endomorphism.
-/

module
public import P.AbelianHeights.G.GoodBaseChangeReductionSteps
public import P.AbelianHeights.L.LocalizationStabilityStatements
public import P.AbelianHeights.D.DerivationAndTensorAuxiliaries

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2.LogChartPatching

open MvPolynomial ArithmeticCore.VarietyChartAndMorphismExistence TensorProduct SlotRelation

variable {R K : Type} [CommRing R] [Field K] [Algebra R K] {g : ℕ}

structure PolynomialFrameModel (F : ScaledDerivationSetup R K g) (B : Type) [CommRing B] [Algebra R B] [Algebra B K] where
  base : Fin g → F.Target5
  polynomial2 : ChartDerivationData B F.Target5 g F.coord
  deriv_eq : ∀ j f, polynomial2.deriv j f = F.deriv j f
  coordinatesEq : polynomial2.coordinates2 = F.coordinates2
  volume_eq : polynomial2.volume = F.volume
  minorEq : ∀ E, polynomial2.minor E = algebraMap R B (F.minor E)
  minorUnit : IsUnit (polynomial2.minor base)
  injective : Function.Injective (algebraMap B K)
  smooth : ∀ c, Algebra.Smooth B (chart2 B F.coord c)
  faithful : ∀ c, polynomial2.DerivationsDetectDifferentials c
  blockOfSubmodules : HasHomogeneousRelations B F.coord
  evalZero4 : ∀ (T : Type) [CommRing T] [Algebra B T] (q m : ℕ), F.order ≤ m →
    cechExactAt (baseChangeRelationIdeal B T F.coord) q m
  rank_le : Module.rank B (gradedPiece B F.coord F.order) ≤ (F.rank + 1 : ℕ)
  form : F.CoordDual → gradedPiece B F.coord (F.order + 2) →ₗ[B] B
  mapCompat3 : ∀ l γ, form l ⟨indexedProduct F.coord γ, monomialProduct_mem_gradedPiece _ _ _⟩ =
    algebraMap R B (F.vectorFamily l γ)
  support4 : ∃ s : F.CoordDual → gradedPiece B F.coord (F.order + 2), ∀ t, t = ∑ l, form l t • s l
  independent : ∀ (A : Type) [Field A] (x : B →+* A), (F.badLocus : A) ≠ 0 →
    ∃ β : Fin F.rank → Fin F.order → F.Source2,
      LinearIndependent A fun b (l : (Fin g → F.Target5) × Fin g × F.CoordDual) => x (form l.2.2
        ⟨_, polynomial2.scaled_field_div_mem_graded_piece F.genericCoord_ne_zero l.1 l.2.1 F.origin
          (monomialProduct_mem_gradedPiece _ F.coord (β b))⟩)
  exists_point : ∀ (A : Type) [Field A] (x : B →+* A),
    ∃ e : chart2 B F.coord F.origin →+* A, ∀ b, e (algebraMap _ _ b) = x b
  smoothOverInt : Algebra.FormallySmooth ℤ B
  smoothOverBase : Algebra.FormallySmooth R B
  polynomialJacobianCoords : ∀ f, JacobianCoordinates ℤ (fun i => algebraMap R B (F.frame f i))
    (algebraMap R B (F.jacobian f))

variable (F : ScaledDerivationSetup R K g) (B T : Type) [CommRing B] [Algebra R B] [Algebra B K]
  [CommRing T] [Algebra B T]

abbrev PatchDatum : Type := DifferentialReductionData g F.order (F.order + 2) F.Source2 B (ratioAlgebra B F.coord) T
  (T ⊗[B] ratioAlgebra B F.coord)

abbrev isGoodPatch : Prop := IsRegularCoordinateSystem B T F.genericCoord_ne_zero F.origin F.order

abbrev chartUnit : F.Source2 → (T ⊗[B] ratioAlgebra B F.coord)ˣ :=
  baseChangeRatioUnit B T F.genericCoord_ne_zero F.origin

abbrev gradedToChartBase (m : ℕ) : T ⊗[B] gradedPiece B F.coord m →ₗ[T] T ⊗[B] ratioAlgebra B F.coord :=
  (gradedPieceToTorus B F.coord F.origin m).baseChange T

variable {F B T}

abbrev PatchFormData (𝒟 : PatchDatum F B T) : Type :=
  𝒟.FormData (Fin F.order → F.Source2) ((Fin g → F.Target5) × Fin g × F.CoordDual)

namespace PolynomialFrameModel

variable (π : PolynomialFrameModel F B)

def lossWeight (i : Fin g) : B := firstOrScalar (π.polynomial2.minor π.base) i

def weightedReplacementMinor (E : Fin g → F.Target5) (j i : Fin g) : B :=
  π.polynomial2.minor (Function.update E j (π.base i)) * π.lossWeight i

def IsNormalized (𝒟 : PatchDatum F B T) : Prop :=
  𝒟.base = algebraMap B T ∧ (∀ v, 𝒟.red v = (1 : T) ⊗ₜ[B] v) ∧
    𝒟.baseAlg = chartRing2 B (coordRatioUnit B F.genericCoord_ne_zero F.origin) ∧
    𝒟.chart2 = chartRing2 T (chartUnit F B T) ∧
    (∀ c, 𝒟.pole c = ((chartUnit F B T c)⁻¹ : (T ⊗[B] ratioAlgebra B F.coord)ˣ)) ∧
    𝒟.origin = F.origin ∧ ∀ i (v : ratioAlgebra B F.coord),
      algebraMap B K (π.lossWeight i) * (𝒟.baseDeriv i v : K) = π.polynomial2.field π.base i v

def formsCompatible {𝒟 : PatchDatum F B T} (μ : PatchFormData 𝒟) : Prop :=
  (∀ β, (μ.func β : T ⊗[B] ratioAlgebra B F.coord) = ∏ i, (chartUnit F B T (β i) : T ⊗[B] _)) ∧
    ∀ E j l (ω : 𝒟.forms2) (t : T ⊗[B] gradedPiece B F.coord (F.order + 2)),
      algebraMap B T (π.polynomial2.minor π.base) • gradedToChartBase F B T _ t =
        ∑ i, algebraMap B T (π.weightedReplacementMinor E j i) • (ω : Fin g → T ⊗[B] ratioAlgebra B F.coord) i →
      μ.form (E, j, l) ω = baseChangeForm B T (π.form l) t

end PolynomialFrameModel

def gradingMatchesScale {𝒟 : PatchDatum F B T} (Γ : 𝒟.Grading3) : Prop :=
  (∀ (d : ℤ) b, b ∈ Γ.baseDegree d ↔ F.scale (algebraMap B K b) = 2 ^ d * algebraMap B K b) ∧
    ∀ (d : ℤ) (v : ratioAlgebra B F.coord), v ∈ Γ.degree d ↔ F.scale v = 2 ^ d * (v : K)

variable (F) in
def derivationWeight (i : Fin g) : ℤ :=
  if (i : ℕ) = 0 then F.rank2 + (g - 1 : ℤ) * F.dimension3 else -F.dimension3

end ArithmeticCore.AbelianHeights2.LogChartPatching
