/- Reading edition
Defines a setup of scaled derivations, coordinates and frames over a Noetherian ring with
a graded reduction, and states the existence of a compatible atlas under suitable unit
conditions.
-/

module
public import P.Arithmetic.C.CofactorDerivationsAndChartJacobians
public import P.AbelianHeights.A.AtlasModelsAndWittBoundStatements
public import P.AbelianHeights.T.TwistedCechLiftStatements

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open MvPolynomial ArithmeticCore.VarietyChartAndMorphismExistence TensorProduct

variable {R K : Type} [CommRing R] [Field K] [Algebra R K]

variable (K) in
def adjoinInverse (h : R) : Subalgebra R K := Algebra.adjoin R {(algebraMap R K h)⁻¹}

def indexedProduct {ι : Type} (y : ι → K) {m : ℕ} (β : Fin m → ι) : K := ∏ i, y (β i)

theorem monomialProduct_mem_gradedPiece (B : Type) [CommRing B] [Algebra B K] {ι : Type} (y : ι → K) {m : ℕ}
    (β : Fin m → ι) : indexedProduct y β ∈ gradedPiece B y m := by
  induction m with
  | zero => simp [indexedProduct, gradedPiece, Submodule.one_eq_span]
  | succ m ih =>
    rw [indexedProduct, Fin.prod_univ_castSucc, gradedPiece, pow_succ]
    exact Submodule.mul_mem_mul (ih _) (Submodule.subset_span ⟨_, rfl⟩)

variable (R K) in
structure ScaledDerivationSetup (g : ℕ) where
  Source2 : Type
  Target5 : Type
  Open : Type
  CoordDual : Type
  Frame : Type
  Member : Type
  [instOpenStructure : Fintype Source2]
  [instFrameStructure : LinearOrder Source2]
  [instFrameAction : Fintype Target5]
  [instFintypeOpen : Fintype Open]
  [instAlgebra5 : Fintype CoordDual]
  [instFintypeFrame : Fintype Frame]
  [instFrameAlgebra : Fintype Member]
  [frameData : DecidableEq Member]
  injective : Function.Injective (algebraMap R K)
  scale : K →+* K
  exists_sum : ∀ r : R, ∃ (D : ℕ) (c : ℕ → R),
    (∀ d, scale (algebraMap R K (c d)) = 2 ^ d * algebraMap R K (c d)) ∧ r = ∑ d ∈ Finset.range D, c d
  coord : Source2 → K
  genericCoord_ne_zero : ∀ a, coord a ≠ 0
  scaleCoord : ∀ a, scale (coord a) = coord a
  origin : Source2
  den : Open → R
  den_ne_zero : ∀ k, den k ≠ 0
  scaleDen : ∀ k, ∃ d : ℕ, scale (algebraMap R K (den k)) = 2 ^ d * algebraMap R K (den k)
  deriv : Fin g → Derivation R K K
  coordinates2 : Target5 → Fin g → K
  volume : K
  minor : (Fin g → Target5) → R
  dimension3 : ℕ
  rank2 : ℕ
  scaleDeriv : ∀ j f, scale (deriv j f) = deriv j (scale f)
  scaleCoordinates2 : ∀ e j, scale (coordinates2 e j) = 2 ^ dimension3 * coordinates2 e j
  mapIdentity : scale volume = 2 ^ rank2 * volume
  polynomial2 : ∀ k, ChartDerivationData (adjoinInverse K (den k)) Target5 g coord
  polynomialDerivEq : ∀ k j f, (polynomial2 k).deriv j f = deriv j f
  polynomialCoordinatesEq : ∀ k, (polynomial2 k).coordinates2 = coordinates2
  polynomialVolumeEq : ∀ k, (polynomial2 k).volume = volume
  polynomialMinorEq : ∀ k E, (polynomial2 k).minor E = algebraMap R _ (minor E)
  smooth : ∀ k c, Algebra.Smooth (adjoinInverse K (den k)) (chart2 (adjoinInverse K (den k)) coord c)
  faithful : ∀ k c, (polynomial2 k).DerivationsDetectDifferentials c
  blockOfSubmodules : ∀ k, HasHomogeneousRelations (adjoinInverse K (den k)) coord
  order : ℕ
  evalZero4 : ∀ k (B' : Type) [CommRing B'] [Algebra (adjoinInverse K (den k)) B'] (q m : ℕ), order ≤ m →
    AlgebraicTools.CechCocycleIsCoboundary
      (AlgebraicTools.mulVarTensor (RingHom.ker (aeval (R := adjoinInverse K (den k)) coord)) (Unit →₀ B'))
      (AlgebraicTools.gradedImageTensor (RingHom.ker (aeval (R := adjoinInverse K (den k)) coord)) (Unit →₀ B')) q m
  rank : ℕ
  projective : ∀ k, Module.Projective (adjoinInverse K (den k)) (gradedPiece (adjoinInverse K (den k)) coord order)
  finrank_eq : ∀ k, Module.finrank (adjoinInverse K (den k)) (gradedPiece (adjoinInverse K (den k)) coord order) = rank + 1
  vectorFamily : CoordDual → (Fin (order + 2) → Source2) → R
  orderBound4 : ℕ
  formData : ∀ l γ,
    scale (algebraMap R K (vectorFamily l γ)) = 2 ^ orderBound4 * algebraMap R K (vectorFamily l γ)
  form : ∀ k, CoordDual → gradedPiece (adjoinInverse K (den k)) coord (order + 2) →ₗ[adjoinInverse K (den k)] adjoinInverse K (den k)
  mapCompat3 : ∀ k l γ, form k l ⟨indexedProduct coord γ, monomialProduct_mem_gradedPiece _ _ _⟩ = algebraMap R _ (vectorFamily l γ)
  support4 : ∀ k, ∃ s : CoordDual → gradedPiece (adjoinInverse K (den k)) coord (order + 2), ∀ t, t = ∑ l, form k l t • s l
  badLocus : ℕ
  independent : ∀ k (A : Type) [Field A] (x : adjoinInverse K (den k) →+* A), (badLocus : A) ≠ 0 → ∃ β : Fin rank → Fin order → Source2,
    LinearIndependent A fun b (l : (Fin g → Target5) × Fin g × CoordDual) => x (form k l.2.2
      ⟨_, (polynomial2 k).scaled_field_div_mem_graded_piece genericCoord_ne_zero l.1 l.2.1 origin
        (monomialProduct_mem_gradedPiece _ coord (β b))⟩)
  exists_point : ∀ k (A : Type) [Field A] (x : adjoinInverse K (den k) →+* A),
    ∃ e : chart2 (adjoinInverse K (den k)) coord origin →+* A, ∀ b, e (algebraMap _ _ b) = x b
  frame : Frame → Member → R
  jacobian : Frame → R
  degree6 : ℕ
  scaleFrame : ∀ f i, scale (algebraMap R K (frame f i)) = 2 * algebraMap R K (frame f i)
  scaleJacobian : ∀ f, scale (algebraMap R K (jacobian f)) = 2 ^ degree6 * algebraMap R K (jacobian f)
  smoothOverBase : ∀ k, Algebra.FormallySmooth ℤ (adjoinInverse K (den k))
  polynomialJacobianCoords : ∀ k f, SlotRelation.JacobianCoordinates ℤ (fun i => algebraMap R (adjoinInverse K (den k)) (frame f i))
    (algebraMap R (adjoinInverse K (den k)) (jacobian f))

attribute [instance] ScaledDerivationSetup.instOpenStructure ScaledDerivationSetup.instFrameStructure ScaledDerivationSetup.instFrameAction
  ScaledDerivationSetup.instFintypeOpen ScaledDerivationSetup.instAlgebra5 ScaledDerivationSetup.instFintypeFrame ScaledDerivationSetup.instFrameAlgebra
  ScaledDerivationSetup.frameData

namespace ScaledDerivationSetup

variable {g : ℕ} (F : ScaledDerivationSetup R K g)

structure GradedReduction2 (k : Type) [Field k] where
  Red : Type
  [instSourceRing : CommRing Red]
  [instReductionStructure : IsDomain Red]
  [instTargetRing : Algebra k Red]
  red : R →+* Red
  grade : ℕ → Submodule k Red
  [blockOfSubmodules : GradedAlgebra grade]
  adjoinEqTop : Algebra.adjoin k (Set.range red) = ⊤
  good_of_mem : ∀ (d : ℕ) (r : R), F.scale (algebraMap R K r) = 2 ^ d * algebraMap R K r → red r ∈ grade d
  numSpec : (F.badLocus : k) ≠ 0
  den_ne_zero3 : ∀ i, red (F.den i) ≠ 0
  jacobian_ne_zero : ∀ f, red (F.jacobian f) ≠ 0
  separating : ∀ u v : Red, v ≠ 0 → (∀ i, ∃ n : ℕ, v ∣ red (F.den i) ^ n * u) → v ∣ u
  regular : ∀ (i : F.Open) (L : Type) [Field L] [Algebra Red L] [IsFractionRing Red L]
    [Algebra (adjoinInverse K (F.den i)) L],
    (∀ r, algebraMap (adjoinInverse K (F.den i)) L (algebraMap R _ r) = algebraMap Red L (red r)) → ∀ a c,
      (1 : L) ⊗ₜ[adjoinInverse K (F.den i)] (⟨_, coord_div_coord_mem_chart F.coord a c⟩ : chart2 (adjoinInverse K (F.den i)) F.coord c) ∈
        nonZeroDivisors (L ⊗[adjoinInverse K (F.den i)] chart2 (adjoinInverse K (F.den i)) F.coord c)

attribute [instance] GradedReduction2.instSourceRing GradedReduction2.instReductionStructure GradedReduction2.instTargetRing GradedReduction2.blockOfSubmodules

def toProductCompatibility2 {k : Type} [Field k] (ρ : F.GradedReduction2 k) : SlotRelation.ProductCompatibility k where
  Base := R
  Red := ρ.Red
  GaussianRayAgreement := F.Source2
  Func := Fin F.order → F.Source2
  CoordDual := (Fin g → F.Target5) × Fin g × F.CoordDual
  Frame := F.Frame
  Coord := F.Member
  dim := g
  order := F.order
  depth10 := F.order + 2
  rank := F.rank
  red := ρ.red
  grade := ρ.grade
  frame := F.frame
  jacobian := F.jacobian
  degree6 := F.degree6
  jacobian_mem_grade f := ρ.good_of_mem _ _ (F.scaleJacobian f)
  offset6 := 0
  orderBound4 := F.orderBound4 + F.rank2 + (g - 1 : ℤ) * F.dimension3
  rank2 := -F.rank2

end ScaledDerivationSetup

def atlasExistenceStatement : Prop :=
  ∀ (R K : Type) [CommRing R] [IsNoetherianRing R] [Field K] [CharZero K] [Algebra R K] (g : ℕ), 0 < g →
    ∀ (F : ScaledDerivationSetup R K g) (k : Type) [Field k] (ρ : F.GradedReduction2 k), Nonempty F.Open →
      ∃ 𝒜 : SlotRelation.LiftingAtlas (F.toProductCompatibility2 ρ),
        (∀ (A : Type) [CommRing A] (x : ρ.Red →+* A) i E,
          IsUnit (x (ρ.red (F.den i * F.minor E))) → ρ.red (F.minor E) ≠ 0 → 𝒜.AdmissibleCondition x) ∧
        ∀ (A : Type) [Field A] (x : ρ.Red →+* A) i, x (ρ.red (F.den i)) ≠ 0 → 𝒜.Regular2 x

end ArithmeticCore.AbelianHeights2
