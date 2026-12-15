/- Reading edition
States the product smallness criterion and density statements for small and preperiodic
points of projective endomorphisms, including that large iterates of a homogeneous system
are represented by endomorphisms of degree dʲ.
-/

import P.AdditionalResults.C.ComplexAutomorphismHeightFramework
import P.AdditionalResults.P.ProjectiveDynamicsAndDensityConjectures

set_option autoImplicit false
noncomputable section
namespace Bound2.A
open MvPolynomial MeasureTheory Filter Topology Classical
open scoped BoundedContinuousFunction ENNReal
def ForAllNontrivialScaleChains (P : ∀ (_ : HeightStructureWithFiniteness) {ι I : Type} [Fintype ι] [Fintype I] {d : ℕ}, Ideal (Place2 ι) → ℕ → ∀ C : I → HomogeneousConeEndomorphism d, (∀ i, (C i).κ → Place2 ι) → Prop) : Prop :=
  ∀ (A : HeightStructureWithFiniteness) (ι I : Type) [Fintype ι] [Fintype I] d (p : Ideal (Place2 ι)) r (C : I → HomogeneousConeEndomorphism d) s, CoordIndex p r → On2 p C s → (scaleChain A p C s).NeBot → P A p r C s
def ScaleChainInvariantUnderReindexing : Prop := ForAllNontrivialScaleChains fun A _ I _ _ _ p _ C s => ∀ (I' : Type) [Fintype I'] (f : I' → I), HasDominatingPower p (toTensor2 (C ∘ f) (fun i => s (f i)) 0) →
  scaleChain A p (C ∘ f) (fun i => s (f i)) = scaleChain A p C s
def InvariantMeasureProperties : Prop := ForAllNontrivialScaleChains fun A _ _ _ _ _ p r C s => ∀ δ (ν : Measure (Fin r → ℂ)) c, HasDominatingPower p (toTensor2 C s 0) → HasAsymptoticDegree (toFamily2 p (toTensor2 C s 0)) r δ → LevelFunction ν c →
  ∃ μ, IsEquidistributionLimit A p (scaleChain A p C s) μ ∧ ∀ᵐ τ ∂A.P, HasLocalUniformPotentialApproximation p C s τ ν δ (μ τ)
def EquidistributionHeightAndPushforward : Prop := ForAllDimensionData fun ι _ p _ => ∀ (A : HeightStructureWithFiniteness) 𝓕 μ, 𝓕 ≤ gen p → 𝓕.NeBot → IsEquidistributionLimit A p 𝓕 μ → ∀ (κ : Type) [Fintype κ] (a : κ → Place2 ι),
  (∀ η, (∀ᶠ y in 𝓕, A.h (ev a y) ≤ η) → HasGenericHeightDiscrepancyBound A p a η μ) ∧ ∀ g p' 𝓕' μ', g ∉ p → IsEquidistributionLimit A p' 𝓕' μ' → Tendsto (fun x => (eval x g)⁻¹ • ev a x) 𝓕 𝓕' →
    ∀ᵐ τ ∂A.P, (μ τ).map (fun z => (eval z (map (τ : ℂ →+* ℂ) g))⁻¹ • ev (slotDegree τ a) z) = μ' τ
def FiniteLinearRelationWitnesses : Prop := ∀ (A : HeightStructureWithFiniteness) (ι : Type) [Fintype ι] (c : Finset ℂ) (B : ℝ) n (β : Fin n → Place2 ι), ∃ G : Finset (Fin n → ℂ), 0 ∉ G ∧ ∀ p : Ideal (Place2 ι), p.IsPrime →
  isDefinedOverFinset c p → (∃ᶠ y in gen p, A.h (ev (affineCoordinates4 ι) y) ≤ B) → (∃ a : Fin n → ℂ, a ≠ 0 ∧ ∑ i, a i • β i ∈ p) → ∃ a ∈ G, ∑ i, a i • β i ∈ p
def FiniteApproximationPrinciple : Prop := ForAllNontrivialScaleChains fun A ι _ _ _ _ p _ C s => ∀ μ (c : Finset ℂ) (B : ℝ) (S : Set ℕ) (p' : ℕ → Ideal (Place2 ι)) (μ' : ℕ → ConjugateMeasureFamily ι) (D : ℕ → ComplexRingAut → ℝ≥0∞),
  HasDominatingPower p (toTensor2 C s 0) → IsEquidistributionLimit A p (scaleChain A p C s) μ → HasNaturalDensityZero Sᶜ → (∀ g ∉ p, HasNaturalDensityZero {n | g ∈ p' n}) → (∀ n τ, IsProbabilityMeasure (μ' n τ)) →
  (∀ n ∈ S, (p' n).IsPrime ∧ p ≤ p' n ∧ isDefinedOverFinset c (p' n) ∧ (scaleChain A (p' n) C s).NeBot ∧ IsEquidistributionLimit A (p' n) (scaleChain A (p' n) C s) (μ' n)) →
  (∀ n, AEMeasurable (D n) A.P ∧ ∫⁻ τ, D n τ ∂A.P ≤ .ofReal B) → ∀ᵐ τ ∂A.P, ∃ N : ℕ → ℕ, StrictMono N ∧ (∃ b, ∀ j, mean2 (N j) (fun n => (D n τ).toReal) ≤ b) ∧
    ∀ φ : (ι → ℂ) →ᵇ ℝ, Tendsto (fun j => mean2 (N j) fun n => |∫ z, φ z ∂μ' n τ - ∫ z, φ z ∂μ τ|) atTop (𝓝 0)
def IsAlgebraicallyClosedUnderAction {Ω : Type} [Field Ω] [Algebra ℂ Ω] (S T : Set Ω) : Prop := ∀ x ∈ T, IsAlgebraic (IntermediateField.adjoin ℂ S) x
def ProductSmallnessCriterion : Prop := ∀ (A : HeightStructureWithFiniteness) (I Ω : Type) [Fintype I] [Field Ω] [Algebra ℂ Ω] d (C : I → HomogeneousConeEndomorphism d) (y : ∀ i, (C i).κ → Ω), 2 ≤ d →
  (∀ i, y i ≠ 0 ∧ (C i).J ≤ BoundContext.defectIdeal ℂ (y i)) → let subFamily := fun S : Set I => IsAdmissible18 A (fun i : S => C i) fun i => y i
  let R := fun S : Set I => ⋃ i ∈ S, BoundContext.embed2 (y i)
  let F := fun (n : ℕ) (z : ∀ i, (C i).κ → Ω) i => (fun w k => aeval w ((C i).F k))^[n] (z i)
  let J := fun z : ∀ i, (C i).κ → Ω => {P : Place2 (Σ i, (C i).κ) | (∃ m, P.IsWeightedHomogeneous (fun k => (Pi.single k.1 1 : I → ℕ)) m) ∧ aeval (fun k => z k.1 k.2) P = 0}
  (∀ (I' : Type) [Fintype I'] (f : I' → I), IsAdmissible18 A C y → IsAdmissible18 A (C ∘ f) fun i => y (f i)) ∧
  (∀ z, (∀ i, z i ≠ 0) → J z = J y → IsAdmissible18 A C y → IsAdmissible18 A C z) ∧ (∀ i, IsAdmissible18 A C y ↔ IsAdmissible18 A C (Function.update y i (F 1 y i))) ∧
  (∀ S T, subFamily S → subFamily T → IsAlgebraicallyClosedUnderAction (R (S ∩ T)) (R S) → subFamily (S ∪ T)) ∧ (∀ S T, subFamily S → subFamily T → BoundContext.translateWitt ℂ (R (S ∪ T)) = BoundContext.translateWitt ℂ (R S) + BoundContext.translateWitt ℂ (R T) → subFamily (S ∪ T)) ∧
  (∀ x : ∀ i, (C i).κ → ℂ, (∀ i, y i = algebraMap ℂ Ω ∘ x i) → (IsAdmissible18 A C y ↔ ∀ i, (C i).Preperiodic (x i))) ∧ (∀ n > 0, J (F n y) = J y → IsAdmissible18 A C y) ∧
  ∀ S (z : ∀ i, (C i).κ → Ω), (∀ i, z i ≠ 0) → (∀ a, ⋂ n, J (F (a + n) y) = J z) → IsAlgebraicallyClosedUnderAction (⋃ i ∈ S, BoundContext.embed2 (z i)) (⋃ i, BoundContext.embed2 (z i)) → subFamily S → IsAdmissible18 A C y
open Coordinates4
abbrev toConeEndomorphism {M D : ℕ} (θ : ProjectiveEndomorphism ℂ M D) : HomogeneousConeEndomorphism D :=
  ⟨Fin (M + 1), ⊥, θ.F, θ.homogeneous, fun _ _ _ => (bot_le : ⊥ ≤ BoundContext.defectIdeal ℂ _), fun _ _ => (bot_le : ⊥ ≤ BoundContext.defectIdeal ℂ _), fun x _ h => θ.hSolutions x (congrFun h)⟩
def hasDenseSmallPoints (A : HeightStructureWithFiniteness) {M D : ℕ} (θ : ProjectiveEndomorphism ℂ M D) (S : Set (Fin (M + 1) → ℂ)) : Prop := ∀ ε > 0, IsDenseIn {x : Fin (M + 1) → ℂ | logHeight2 A (toConeEndomorphism θ) x < ε} S
def DensePreperiodicFromCondition : Prop := ∀ N d (f : ProjectiveEndomorphism ℂ N d) Y, 2 ≤ d → IsConeVariety Y → IsSpecialByCorrespondence f Y → IsDenseIn f.preperiodicPoints Y
def StablePrimeIntersectionOnProgressions : Prop := ∀ (ι : Type) [Fintype ι] (F : ι → Place2 ι) (p : Ideal (Place2 ι)), p.IsPrime → ∃ (a b : ℕ) (I : Ideal (Place2 ι)), 0 < b ∧ I.IsPrime ∧
  ∀ a' b', 0 < b' → ⨅ j, (Ideal.comap (bind₁ F))^[a + b * (a' + b' * j)] p = I
def IterateEndomorphismRepresentation : Prop := ∀ d (C : HomogeneousConeEndomorphism d) M (e : Fin (M + 1) ≃ C.κ), 2 ≤ d → ∀ᶠ j in atTop, ∃ θ : ProjectiveEndomorphism ℂ M (d ^ j), ∀ x ∈ zeroLocus6 C.J, θ.map_mem2 (x ∘ e) = (ev C.F)^[j] x ∘ e
def DenseSmallPointsImplySpecialCorrespondence : Prop := ∀ A N d (f : ProjectiveEndomorphism ℂ N d) Y, 2 ≤ d → IsConeVariety Y → hasDenseSmallPoints A f Y → IsSpecialByCorrespondence f Y
def uniformFromCore : Prop := ExistsNormalizedNumberFieldHeight → CanonicalHeightAndIterateProperties → DenseSmallPointsImplySpecialCorrespondence → DensePreperiodicFromCondition → UnconditionalVariant ∧ UnconditionalStatement

end Bound2.A
