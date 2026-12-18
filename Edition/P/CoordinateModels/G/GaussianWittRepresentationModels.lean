/- Reading edition
Defines Gaussian configuration regions, geometric points, polynomial families of
invertible operators, graded Witt representations, and lifts with controlled dimensions
and degree shifts.
-/

module

public import P.CoordinateModels.G.GradedProjectionsAndIntervalActions
public import P.CoordinateModels.W.WittDualWeightsAndLiftConditions

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.CoordinateModels.AuxiliaryEstimate
open FiniteRankModel SubmoduleModel

abbrev PrimeFieldClosure2 (p : ℕ) [Fact p.Prime] : Type := AlgebraicClosure (ZMod p)

section OrderedLevels
variable {B : Type} [Fintype B]
abbrev SampleSpace (B : Type) : Type := B → ℝ × ℝ
def gaussianProductMeasure (j : B → ℕ) (κ : ℝ) : Measure (SampleSpace B) := Measure.pi fun β =>
  (gaussianReal 0 ((j β + 1) * κ).toNNReal).prod (gaussianReal 0 ((j β + 1) * κ).toNNReal)
def weightedGaussianCoordSum (s t : B → ℝ≥0) (ω : SampleSpace B) : ℝ := ∑ β, (s β * (ω β).1 + t β * (ω β).2)
def coordSum (ω : SampleSpace B) (β : B) : ℝ := (ω β).1 + (ω β).2
def finsetIndicator [DecidableEq B] (T : Finset B) : B → ℝ≥0 := fun β => if β ∈ T then 1 else 0

structure StripData where
  A : ℝ
  N : ℝ
  Δ : ℝ
  R : ℝ
  ε : ℝ
  r : ℝ
  s : ℝ

namespace StripData
variable (P : StripData)
def admissibleRegion : Set (SampleSpace B) := {ω | ∀ β, P.A ≤ coordSum ω β ∧ 0 ≤ (ω β).2}
def exceptionalRegion : Set (SampleSpace B) := P.admissibleRegion ∩ ({ω | ∃ β, P.A + P.Δ ≤ coordSum ω β} ∪ {ω | P.N ≤ ∑ β, (ω β).2})
def sumStrip : Set (SampleSpace B) := {ω | ∀ β, P.A ≤ coordSum ω β ∧ coordSum ω β < P.A + P.Δ}
def boundedStrip : Set (SampleSpace B) := P.sumStrip ∩ {ω | ∀ β, 0 ≤ (ω β).2 ∧ (ω β).2 < P.R}
def y (ω : SampleSpace B) (β : B) : ℝ := P.A + P.Δ - (ω β).1
def secondCoordSlice (G : Set (B → ℝ)) : Set (SampleSpace B) := P.sumStrip ∩ {ω | (fun β => (ω β).2) ∈ G}
def reflectedCoordSlice (G : Set (B → ℝ)) : Set (SampleSpace B) := P.sumStrip ∩ {ω | P.y ω ∈ G}
structure withinBounds (j : B → ℕ) (κ : ℝ) : Prop where
  ε_pos : 0 < P.ε
  scaled_card_mul_epsilon_le_one : 100 * (Fintype.card B + 1) * P.ε ≤ 1
  delta_eq_eps_mul_N : P.Δ = P.ε * P.N
  eight_le_eps_mul_delta : 8 ≤ P.ε * P.Δ
  A_pos : 0 < P.A
  five_mul_N_le_R : 5 * P.N ≤ P.R
  r_pos : 0 < P.r
  secondSlice_measure_approx : ∀ G : Set (B → ℝ), MeasurableSet G → (∀ x ∈ G, ∀ β, 0 ≤ x β ∧ x β ≤ 4 * P.N) →
    |(gaussianProductMeasure j κ).real (P.secondCoordSlice G) - P.r * volume.real G| ≤ 10 * Fintype.card B * P.ε * (P.r * volume.real G)
  reflectedSlice_measure_approx : ∀ G : Set (B → ℝ), MeasurableSet G → (∀ x ∈ G, ∀ β, 0 ≤ x β ∧ x β ≤ 4 * P.N) →
    |(gaussianProductMeasure j κ).real (P.reflectedCoordSlice G) - P.r * volume.real G| ≤ 10 * Fintype.card B * P.ε * (P.r * volume.real G)
  tail : (gaussianProductMeasure j κ).real {ω | ∃ β, P.R ≤ (ω β).2} ≤ P.ε ^ 2 * (P.r * P.Δ ^ Fintype.card B)
  hSNonneg : 0 ≤ P.s
  s_le_margin : ∀ β, P.s ≤ (P.A + P.Δ) / (j β + 1) - 5 * P.N - 15
  small : Real.exp (-P.s ^ 2 / (4 * κ)) * (3 * P.N) ^ Fintype.card B ≤ P.ε ^ 2 * P.Δ ^ Fintype.card B
end StripData

def weightedSimplex (τ : B → ℝ) (c N : ℝ) : Set (B → ℝ) := {x | (∀ β, 0 ≤ x β) ∧ ∑ β, x β < N ∧ ∑ β, τ β * x β ≤ c}
def simplex (B : Type) [Fintype B] (N : ℝ) : Set (B → ℝ) := weightedSimplex 0 0 N
end OrderedLevels

section Geometry
variable {B : Type} [Fintype B] [DecidableEq B] (p : ℕ) [Fact p.Prime]

structure GeometricPoint2 (Ω : FiniteRankModel.{0} (PrimeFieldClosure2 p)) (j : B → ℕ) (κ : ℝ) where
  C : MeasureLattice (SampleSpace B) (Ω.Sub Unit)
  law : C.ν = gaussianProductMeasure j κ
  Y : (B → ℤ) → (B → ℝ≥0) → (B → ℝ≥0) → ℝ → Ω.Sub Unit
  zero_eq_cell : ∀ s t c, Y 0 s t c = C.cell {ω | c ≤ weightedGaussianCoordSum s t ω}
  fix : ∀ z s t c, s ≤ t → Y z s t c = Y 0 s t c
  move : ∀ z, ∃ g : Ω.Sub Unit ≃o Ω.Sub Unit, (∀ S, relativeDimension (g S) = relativeDimension S) ∧ ∀ s t c, g (Y 0 s t c) = Y z s t c
  shifted_step_split_sum_cell : ∀ β c (F : Set (B → ℝ)), MeasurableSet F →
    Y (Pi.single β (p ^ j β)) (Pi.single β 1) 0 c =
      Y (Pi.single β (p ^ j β)) (Pi.single β 1) 0 c ⊓ C.cell (coordSum ⁻¹' F) ⊔
        Y (Pi.single β (p ^ j β)) (Pi.single β 1) 0 c ⊓ C.cell (coordSum ⁻¹' F)ᶜ
  meet : ∀ β (E : Set (SampleSpace B)) (a a' s : ℝ), MeasurableSet E → 0 ≤ s →
    (∀ ω ∈ E, a ≤ (ω β).1 ∧ (ω β).1 + (j β * (ω β).1 + (ω β).2) / (j β + 1) + s ≤ a + a') →
    relativeDimension (C.cell E ⊓ Y (Pi.single β (p ^ j β)) (Pi.single β 1) 0 a') ≤ Real.exp (-s ^ 2 / (4 * κ)) * C.ν.real E

abbrev slotLengths (j : B → ℕ) : B → ℕ := fun β => j β + 1

variable {p} {j : B → ℕ}
abbrev evaluate2 {A : Type} [Ring A] [Algebra (PrimeFieldClosure2 p) A] (T : WittPolynomials.WittMultiIndex
    (slotLengths j) →₀ A) (ε : WittPolynomials.CoordinateFamily p B (PrimeFieldClosure2 p)) : A :=
  WittPolynomials.val T ε

namespace GeometricPoint2
variable {Ω : FiniteRankModel.{0} (PrimeFieldClosure2 p)} {κ : ℝ} (X : GeometricPoint2 p Ω j κ)
def e : Set (SampleSpace B) → Ω.toSubmoduleModel.endomorphismAlgebra := (exists_cell_projections X.C).choose
def firstCoordGridCell (D : ℕ) (k : B → ℤ) : Set (SampleSpace B) := {ω | ∀ β, ⌊(ω β).1 * (p : ℝ) ^ D⌋ = k β}
def M (P : StripData) : Ω.Sub Unit := X.C.cell P.admissibleRegion
def exceptionalCell (P : StripData) : Ω.Sub Unit := X.C.cell P.exceptionalRegion
def baseKernel (P : StripData) : Ω.Sub Unit := X.C.cell (P.admissibleRegion \ P.boundedStrip)
def relativeMass (P : StripData) : ℝ := ValuedLattice.rel (X.M P) (X.exceptionalCell P)
def HasGradedPolynomialBlocks (D : ℕ) (F : WittPolynomials.CoordinateFamily p B (PrimeFieldClosure2 p) →
    Ω.toSubmoduleModel.endomorphismAlgebra) : Prop :=
  ∀ k k' : B → ℤ, ∃ co : WittPolynomials.WittMultiIndex (slotLengths j) →₀ Ω.toSubmoduleModel.endomorphismAlgebra,
    (∀ I ∈ co.support, ∀ β, (WittPolynomials.slotDegree p I β : ℤ) = (k β - k' β) * p ^ j β) ∧
    ∀ ξ, X.e (firstCoordGridCell (p := p) D k') * F ξ * X.e (firstCoordGridCell (p := p) D k) = evaluate2 co ξ
end GeometricPoint2

structure ApproximateWittAction {Ω : FiniteRankModel.{0} (PrimeFieldClosure2 p)} {κ : ℝ} (X : GeometricPoint2 p Ω j κ) (D c : ℕ) where
  U : WittPolynomials.CoordinateFamily p B (PrimeFieldClosure2 p) → Ω.toSubmoduleModel.endomorphismAlgebraˣ
  zero : U 0 = 1
  poly : X.HasGradedPolynomialBlocks D fun ξ => (U ξ).1
  inv3 : X.HasGradedPolynomialBlocks D fun ξ => (U ξ)⁻¹.1
  commute_sum_proj : ∀ ξ (F : Set (B → ℝ)), MeasurableSet F → Commute (U ξ).1 (X.e (coordSum ⁻¹' F))
  preserves_secondCoord_cell : ∀ ξ β (a : ℝ), (X.C.cell {ω | a ≤ (ω β).2}).mapEnd (U ξ).1 = X.C.cell {ω | a ≤ (ω β).2}
  add_defect_cell_shift : ∀ ξ ε β (a : ℝ), (X.C.cell {ω | a ≤ (ω β).1}).mapEnd ((U ε)⁻¹ * (U ξ)⁻¹ * U (ξ + ε)).1 ≤
    X.C.cell {ω | a - c / (p : ℝ) ^ D ≤ (ω β).1}
  pt : ∀ (z : B → ℤ) (T : Finset B) (a : ℝ), (X.Y 0 (finsetIndicator T) 0 a).mapEnd (U (WittPolynomials.integerWittPoint p
      (PrimeFieldClosure2 p) z)).1 ≤
    X.Y z (finsetIndicator T) 0 (a - c / (p : ℝ) ^ D)

structure IntervalDimensionModel (M : FiniteRankModel.{0} (PrimeFieldClosure2 p)) (j : B → ℕ) (c : ℕ) where
  G : ProjectorGrading M (B → ℕ)
  U : WittPolynomials.CoordinateFamily p B (PrimeFieldClosure2 p) → M.toSubmoduleModel.endomorphismAlgebraˣ
  zero : U 0 = 1
  co : WittPolynomials.WittMultiIndex (slotLengths j) →₀ M.toSubmoduleModel.endomorphismAlgebra
  invCo : WittPolynomials.WittMultiIndex (slotLengths j) →₀ M.toSubmoduleModel.endomorphismAlgebra
  U_eq : ∀ ξ, (U ξ).1 = evaluate2 co ξ
  inv_eq : ∀ ξ, (U ξ)⁻¹.1 = evaluate2 invCo ξ
  hom : ∀ I h h', G.π h' * co I * G.π h ≠ 0 ∨ G.π h' * invCo I * G.π h ≠ 0 →
    ∀ β, h' β * p ^ j β = h β * p ^ j β + WittPolynomials.slotDegree p I β
  add_defect_block_zero : ∀ ξ ε h h' β, h β + c < h' β → G.π h' * ((U ε)⁻¹ * (U ξ)⁻¹ * U (ξ + ε)).1 * G.π h = 0

structure GradedWittRepresentation (N : FiniteRankModel.{0} (PrimeFieldClosure2 p)) (j : B → ℕ) where
  G : ProjectorGrading N (B → ℕ)
  T : WittPolynomials.WittMultiIndex (slotLengths j) →₀ N.toSubmoduleModel.endomorphismAlgebra
  rep : WittPolynomials.IsWittRepresentation p (PrimeFieldClosure2 p) T
  shiftDegree : ∀ I d, T I * G.π d = G.π (d + WittPolynomials.slotDegree p I) * T I

structure GradedRepresentationLift {M : FiniteRankModel.{0} (PrimeFieldClosure2 p)} {c : ℕ} (w :
    IntervalDimensionModel M j c) (s : ℕ) (η : ℝ) where
  N : FiniteRankModel.{0} (PrimeFieldClosure2 p)
  a : GradedWittRepresentation N j
  lift : M.Sub Unit → N.Sub Unit
  lift_inf : ∀ S S', lift (S ⊓ S') = lift S ⊓ lift S'
  lift_top : lift ⊤ = ⊤
  lowerBound5 : ∀ S, relativeDimension S ≤ relativeDimension (lift S)
  upperBound5 : ∀ S, relativeDimension (lift S) ≤ (1 + η) * relativeDimension S
  graded_piece_le_lift : ∀ d, a.G.sub2 {d} ≤ lift (w.G.sub2 {h | ∀ β, h β * p ^ j β ≤ d β ∧ d β ≤ h β * p ^ j β + s})
  lift_graded_le : ∀ H : Set (B → ℕ),
    lift (w.G.sub2 H) ≤ a.G.sub2 {d | ∃ h ∈ H, ∀ β, h β * p ^ j β ≤ d β ∧ d β ≤ h β * p ^ j β + s}
  move : ∀ ε d, (a.G.sub2 {d}).mapEnd (evaluate2 a.T ε) ≤
    lift ((w.G.sub2 {h | ∀ β, h β * p ^ j β ≤ d β + c * p ^ j β}).mapEnd (w.U ε).1)

def rescaledCoord (p : ℕ) (j : B → ℕ) (D : ℕ) (d : B → ℕ) (β : B) : ℝ := d β / (p : ℝ) ^ (D + j β)

structure GeometricRepresentationLift {Ω : FiniteRankModel.{0} (PrimeFieldClosure2 p)} {κ : ℝ} (X : GeometricPoint2 p Ω j κ)
    (P : StripData) (D : ℕ) where
  N : FiniteRankModel.{0} (PrimeFieldClosure2 p)
  a : GradedWittRepresentation N j
  lift : Ω.Sub Unit → N.Sub Unit
  mono : Monotone lift
  lift_inf : ∀ S S', X.baseKernel P ≤ S' → lift (S ⊓ S') = lift S ⊓ lift S'
  liftEq : ∀ S, lift (S ⊓ X.M P ⊔ X.baseKernel P) = lift S
  lift_top : lift ⊤ = ⊤
  lowerBound5 : ∀ S, relativeDimension (S ⊓ X.M P) - relativeDimension (S ⊓ X.baseKernel P) ≤ relativeDimension (lift S)
  upperBound5 : ∀ S, relativeDimension (lift S) ≤ relativeDimension (S ⊓ X.M P) - relativeDimension (S ⊓ X.baseKernel P) + P.ε ^ 2 * (P.r * P.Δ ^ Fintype.card B)
  top : ∀ d, a.G.π d ≠ 0 → ∀ β, rescaledCoord p j D d β ≤ P.R + P.Δ + 2
  singleton_le_lift_cell : ∀ d, a.G.sub2 {d} ≤ lift (X.C.cell (P.boundedStrip ∩ {ω | ∀ β,
      |P.y ω β - rescaledCoord p j D d β| ≤ 2}))
  lift_cell_le_sub : ∀ E, MeasurableSet E →
    lift (X.C.cell E) ≤ a.G.sub2 {d | ∃ ω ∈ E ∩ P.boundedStrip, ∀ β, |P.y ω β - rescaledCoord p j D d β| ≤ 2}
  move : ∀ (z : B → ℤ) (T : Finset B) d (c : ℝ), c ≤ ∑ β ∈ T, (P.A + P.Δ - 3 - rescaledCoord p j D d β) →
    (a.G.sub2 {d}).mapEnd (evaluate2 a.T (WittPolynomials.integerWittPoint p (PrimeFieldClosure2 p) z)) ≤
        lift (X.Y z (finsetIndicator T) 0 c)
end Geometry

end AuxiliaryTheory.CoordinateModels.AuxiliaryEstimate
