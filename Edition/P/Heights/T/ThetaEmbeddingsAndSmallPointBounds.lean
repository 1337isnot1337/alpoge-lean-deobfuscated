/- Reading edition
Defines projectively faithful theta embeddings and formulates criteria for linear descent,
bounded period projections, torsion estimates and uniform counts of small points.
-/

import P.Heights.P.ProjectiveClosureAndHeightDescent
import P.Heights.C.CanonicalHeightReductionStatements
import P.Heights.P.PolynomialHeightBoundStatements
import P.AdditionalResults.A.AbelianVarietyUniformBoundStatements
set_option autoImplicit false

noncomputable section
namespace CanonicalHeights2
open CategoryTheory AlgebraicGeometry AbelianVarietyArithmetic ThetaArithmetic.T Transcendence.K Torsion5 Jacobian2 diagonalEqualizer diagonalEqualizer.stepFiber Matrix Module
open Fintype (card)
open ArithmeticCore.AbelianHeights2 (AbelianVariety2)
section
variable {g : ℕ} {I G : Type} [Fintype I] [AddCommGroup G] (e : Q →+* ℂ) (Λ : AddSubgroup (Fin g → ℂ))
  (u : AddSubgroup ((Fin g → ℂ) × G)) (H : Matrix (Fin g) (Fin g) ℂ)
structure FaithfulThetaEmbedding (ϑ : (Fin g → ℂ) → I → ℂ) (y : G → I → Q) : Prop where
  base : Base Λ u
  hTheta30 : AuxIndex2 Λ H ϑ
  ne : ∀ z, ϑ z ≠ 0
  val : ∀ z a, (z, a) ∈ u → ∃ c : ℂ, ϑ z = c • (e ∘ y a)
  inj : ∀ z w (c : ℂ), ϑ z = c • ϑ w → z - w ∈ Λ
  all : ∀ z (c : ℂ) η, ϑ z = c • (e ∘ η) → ∃ a, (z, a) ∈ u
def CompatibleSystem (Γ : Set G) : Prop := ∀ N : Matrix (Fin g) (Fin g) ℂ, (∀ l ∈ Λ, N *ᵥ l ∈ Λ) → ∀ z, ∀ a ∈ Γ, (z, a) ∈ u → ∃ a' ∈ Γ, (N *ᵥ z, a') ∈ u
structure CompatiblePeriodCoordinates (W : Matrix (Fin g) (Fin g) ℂ) (ρ : G →+ PeriodQuotient g) : Prop where
  sg : CellAssignment W
  localShiftPoint : ∀ a, remaining_condition W a ∈ Λ ↔ a ∈ standardLattice2 g
  inducedMap : ∀ a t, (remaining_condition W a, t) ∈ u ↔ ρ t = a
  form : ∀ a b, (hermitianForm H (remaining_condition W a) (remaining_condition W b)).im = 16 * sym a b
def SpansThetaSections (ϑ : (Fin g → ℂ) → I → ℂ) : Prop := ∀ f : (Fin g → ℂ) → ℂ, Differentiable ℂ f →
  (∀ l ∈ Λ, ∀ z, f (z + l) = Complex.exp (Real.pi * (hermitianForm H z l + hermitianForm H l l / 2)) * f z) → ∃ c : I → ℂ, ∀ z, f z = c ⬝ᵥ ϑ z
end
def ForAllFaithfulThetaEmbeddings (P : ∀ {g : ℕ} {I G : Type} [Fintype I] [AddCommGroup G], (Q →+* ℂ) → AddSubgroup (Fin g → ℂ) →
    AddSubgroup ((Fin g → ℂ) × G) → Matrix (Fin g) (Fin g) ℂ → ((Fin g → ℂ) → I → ℂ) → (G → I → Q) → Prop) : Prop :=
  ∀ (g : ℕ) (I G : Type) [Fintype I] [AddCommGroup G] e Λ (u : AddSubgroup ((Fin g → ℂ) × G)) H ϑ (y : G → I → Q),
    FaithfulThetaEmbedding e Λ u H ϑ y → P e Λ u H ϑ y

def CompleteThetaEmbeddingExists : Prop := ForAllThetaData fun e W _ _ => ∀ (T : Type) [AddCommGroup T] x τ ρ, PointsOverEmbedding (T := T) e W x τ ρ →
  ∃ Λ u H ϑ, FaithfulThetaEmbedding e Λ u H ϑ x ∧ CompatiblePeriodCoordinates Λ u H W ρ ∧ SpansThetaSections Λ H ϑ
def ThetaTorsionAndClosedSubgroupBounds : Prop := ForAllFaithfulThetaEmbeddings fun {g _ G} _ _ _ _ _ _ _ y => (∀ R, 2 * g ≤ R → ClosedSubgroupAndTorsionBounds y R) ∧ {a : G | 2 • a = 0}.encard = (4 ^ g : ℕ)
def NegationMatrixFixingTwoTorsion : Prop := ForAllThetaCoordinateModels fun x _ _ => ∃ J : Matrix _ _ Q, (∀ a, NonzeroScalarProportional (x (-a)) (J *ᵥ x a)) ∧ ∀ a, 2 • a = 0 → J *ᵥ x a = x a
def AbelianVarietyOfProjectiveGroup : Prop := ∀ (k : GroundField) [NumberField k] (ι G : Type) [Fintype ι] [AddCommGroup G] (x : G → ι → Q) L, ProjectiveAdditionLaw x L → (∀ i, Support2 k (L i)) →
  (∀ a b, NonzeroScalarProportional (x a) (x b) → a = b) → (∀ y ≠ 0, (∀ P, VanishesToOrder x P → P.eval y = 0) → ∃ a, NonzeroScalarProportional y (x a)) →
  (∀ P P', VanishesToOrder x (P * P') → VanishesToOrder x P ∨ VanishesToOrder x P') → (∀ (γ : Q ≃ₐ[k] Q) a, ∃ a', NonzeroScalarProportional (x a') (γ ∘ x a)) →
    ∃ (A : AbelianVariety2 k) (c : ImportedEmbedding A (card ι)) (θ : GeometricPoint2 A ≃+ G) (σ : Fin (card ι) ≃ ι),
      (∀ y, RepresentsEmbeddingCoordinates c y → ∀ P, NonzeroScalarProportional (y P) (x (θ P) ∘ σ)) ∧ (∀ a, Corresponds k (x a) → ∃ P, θ (up A P) = a) ∧ ∀ S : Set (RationalPoints A),
        (∀ b, b ∈ valClosure x (θ '' (up A '' S))) → ∀ O : A.toOver.left.Opens, Nonempty O → ∃ P ∈ S, IsDefinedOn P O
def DomainThetaEmbeddingExists : Prop := ForAllProjectiveHeightData fun _ _ _ x _ => ∀ e, ∃ (g : ℕ) (Λ : AddSubgroup (Fin g → ℂ)) (u H ϑ : _), FaithfulThetaEmbedding e Λ u H ϑ x
def TensorProductThetaEmbedding : Prop := ForAllFaithfulThetaEmbeddings fun {g _ G} _ _ e Λ u _ _ y => ForAllFaithfulThetaEmbeddings fun {g' _ G'} _ _ e' Λ' u' _ _ y' => e' = e →
  ∃ (Λ₂ : AddSubgroup (Fin (g + g') → ℂ)) (tensorSubgroup : AddSubgroup (_ × (G × G'))) (H₂ : _), Base Λ₂ tensorSubgroup ∧
    (Scheme2 e Λ₂ tensorSubgroup H₂ fun p => toTensor2 (y p.1) (y' p.2)) ∧ ∀ z z', (Fin.append z z' ∈ Λ₂ ↔ z ∈ Λ ∧ z' ∈ Λ') ∧
      ∀ p, (Fin.append z z', p) ∈ tensorSubgroup ↔ (z, p.1) ∈ u ∧ (z', p.2) ∈ u'
def ThetaPullbackAndHeightAdditivity : Prop := (ForAllFaithfulThetaEmbeddings fun {_ _ G} _ _ e Λ u _ _ _ => ForAllFaithfulThetaEmbeddings fun {_ _ G'} _ _ e' Λ' u' H' _ y' => e' = e → ∀ N : Matrix _ _ ℂ,
    (∀ l ∈ Λ, N *ᵥ l ∈ Λ') → ∃ f : G →+ G', (∀ z a, (z, a) ∈ u → (N *ᵥ z, f a) ∈ u') ∧ Scheme2 e Λ u (Nᴴ * H' * N) (y' ∘ f)) ∧
  ForAllLatticeBases fun {_ G} _ e Λ u => ∀ (I I' : Type) [Fintype I] [Fintype I'] H H' (y : G → I → Q) (y' : G → I' → Q), Scheme2 e Λ u H y →
    Scheme2 e Λ u H' y' → (Scheme2 e Λ u (H + H') fun a => toTensor2 (y a) (y' a)) ∧ (H = H' → canonicalHeight3 (ht ∘ y) = canonicalHeight3 (ht ∘ y')) ∧
      ∀ a, canonicalHeight3 (ht ∘ fun a => toTensor2 (y a) (y' a)) a = canonicalHeight3 (ht ∘ y) a + canonicalHeight3 (ht ∘ y') a
def TwistedTorsionPeriodLift : Prop := ForAllFaithfulThetaEmbeddings fun {g _ G} _ _ e Λ u _ _ x => ∀ L (s : Q ≃+* Q) g' (Λ' : AddSubgroup (Fin g' → ℂ)) u' H' thetaPrime (Γ : AddSubgroup G),
  ProjectiveAdditionLaw x L → (FaithfulThetaEmbedding e Λ' u' H' thetaPrime fun a => s ∘ x a) → (∀ b, b ∈ valClosure x Γ) → TrivialTwistedTorsionFiber x s Γ → ∃ N : Matrix (Fin g') (Fin g) ℂ,
    (∀ l ∈ Λ, N *ᵥ l ∈ Λ') ∧ ∀ z, ∀ a ∈ Γ, (z, a) ∈ u → (N *ᵥ z, a) ∈ u'
def FormEqualityOfHeightsOnDenseSubgroup : Prop := ForAllFaithfulThetaEmbeddings fun {_ _ G} _ _ e Λ u H _ x => ∀ W ρ (I' : Type) [Fintype I'] H' (z : G → I' → Q) (Γ : AddSubgroup G),
  CompatiblePeriodCoordinates Λ u H W ρ → Scheme2 e Λ u H' z → (∀ b, b ∈ valClosure x Γ) → CompatibleSystem Λ u Γ → {a ∈ Γ | canonicalHeight3 (ht ∘ x) a = 0}.Finite →
  (∀ a ∈ Γ, canonicalHeight3 (ht ∘ z) a = canonicalHeight3 (ht ∘ x) a) → H' = H
def FiniteRationalZeroHeightSet : Prop := ForAllProjectiveHeightData fun k _ _ x _ => {a | Corresponds k (x a) ∧ canonicalHeight3 (ht ∘ x) a = 0}.Finite
def LinearDescentOfTrivialTorsionFiber : Prop := ForAllProjectiveHeightData fun {ι T _} _ _ _ k _ _ x _ => ∀ e g (Λ : AddSubgroup (Fin g → ℂ)) u H ϑ W ρ (J : Matrix ι ι Q) (Γ : AddSubgroup T) s,
  FaithfulThetaEmbedding e Λ u H ϑ x → CompatiblePeriodCoordinates Λ u H W ρ → SpansThetaSections Λ H ϑ → (∀ a, NonzeroScalarProportional (x (-a)) (J *ᵥ x a)) → (∀ a, 2 • a = 0 → J *ᵥ x a = x a) →
  (∀ a ∈ Γ, Corresponds k (x a)) → (∀ b, b ∈ valClosure x Γ) → CompatibleSystem Λ u Γ → TrivialTwistedTorsionFiber x s Γ → ProjectivelyLinearOnSubgroup x s Γ
def ThetaHeightBoundByFieldDegree : Prop := ForAllPeriodSetups fun {K _ A _ c} s => A.dim ≠ 0 → ∀ t : ℝ, IsContentGenerator {P | c.canonicalHeight8 P ≤ t} →
  1 ≤ (2 * finrank ℚ K) ^ ack 11 A.dim * t ∧ HasUniformTupleHeightBound (levelThetaCoord 4 s.ε s.θ) ((2 * finrank ℚ K) ^ ack 11 A.dim * t)

def BoundedScaledProjectionModuloSubspace : Prop := ForAllThetaData fun {h} _ W ε θ => ∀ k : GroundField, FiniteDimensional ℚ k → (HasCompatibleLifts k ε θ fun _ _ _ => True) →
  ∀ U : Submodule ℂ (Fin h → ℂ), (∀ z ∈ U, z ∈ Submodule.span ℝ (U ∩ remaining_condition W '' standardLattice2 h : Set _)) → ∃ (n C : ℕ) (y : RationalPeriodMap h h) (N : Matrix _ _ ℂ),
    0 < n ∧ n ≤ (2 * finrank ℚ k) ^ ack 7 h ∧ IsIsogenyBounded W W C y ∧ (∀ l ∈ intLattice _, y l ∈ intLattice _) ∧ (∀ a, remaining_condition W (withTensor (y a)) = N *ᵥ remaining_condition W (withTensor a)) ∧
      (∀ z ∈ U, N *ᵥ z = 0) ∧ ∀ z, N *ᵥ z - n • z ∈ U
def ConditionalRationalTorsionBound : Prop := TorsionPoints2.importedTwoVarietyStatement → ForAllProjectiveHeightData fun k R _ x _ => ClosedSubgroupAndTorsionBounds x R →
  {a | Corresponds k (x a) ∧ IsOfFinAddOrder a}.encard ≤ ((2 * finrank ℚ k) ^ ack 7 R : ℕ)
def BoundedMultipleWithPrimeVanishing : Prop := TorsionPoints2.importedTwoVarietyStatement → ForAllPeriodCoordinateModels fun {K _ A _ _} s _ _ x _ ρ => A.dim ≠ 0 → ∀ ψ ∈ s.Hom, ∀ f C, InducedByPeriodMap s ρ ψ f → IsIsogenyBounded s.X.Ω s.W C ψ →
  ∀ P : RationalPoints A, ∃ n : ℕ, 0 < n ∧ n ≤ (2 * finrank ℚ K) ^ ack 10 A.dim ∧ ∀ p q, VanishesToOrder (fun m : ℤ => x (m • n • f (up A P))) (p * q) →
    VanishesToOrder (fun m : ℤ => x (m • n • f (up A P))) p ∨ VanishesToOrder (fun m : ℤ => x (m • n • f (up A P))) q
def SmallPointCountByFieldDegree : Prop := TorsionPoints2.importedTwoVarietyStatement → CoordIndex fun {K _ A _} c =>
  {P | ((2 * finrank ℚ K) ^ ack 13 A.dim : ℕ) * c.canonicalHeight8 P ≤ 1}.encard ≤ ((2 * finrank ℚ K) ^ ack 13 A.dim : ℕ)
def SmallPointNumericalBounds : Prop := ∀ g, (0 < g → 9 * (1 + slotDegree 1 g) * (ack 8 (ack 5 g) + ack 7 (8 * g)) ≤ ack 10 g ∧
  9 * (1 + slotDegree 1 g) * (ack 11 (8 * g) + ack 10 g) ≤ ack 13 g ∧ 9 * slotDegree 9 g * ack 7 (slotDegree 9 g) ≤ ack 8 g) ∧
    ∀ d, 0 < d → 4 * ((2 * d) ^ ack 13 g) ^ 3 + ack 31 g * (2 * d) ^ ack 13 g ≤ (2 * d) ^ ack 32 g

end CanonicalHeights2
