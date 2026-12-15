/- Reading edition
Defines ultrafilter specializations from complex to algebraic numbers and formulates
transfer principles for polynomial loci, projective heights, and canonical heights under
iteration.
-/

import P.AdditionalResults.C.ComplexAutomorphismHeightFramework
import P.AdditionalResults.P.ProjectiveDynamicsAndDensityConjectures

set_option autoImplicit false
noncomputable section
namespace Diophantine3.SpecializationStatements
open MvPolynomial MeasureTheory Filter Topology Coordinates4 Bound2.A
open scoped ENNReal
section
variable {k ι κ α : Type} [Field k]
def polynomialZeroLocus (T : Set (ι → k)) : Set (ι → k) := {x | ∀ P : MvPolynomial ι k, (∀ y ∈ T, eval y P = 0) → eval x P = 0}
def basicLocallyClosedSet (q : α → MvPolynomial ι k) (w : MvPolynomial ι k) : Set (ι → k) := {x | (∀ a, eval x (q a) = 0) ∧ eval x w ≠ 0}
def evalFamily (s : κ → MvPolynomial ι k) (x : ι → k) : κ → k := fun j => eval x (s j)
def Control (C : ℕ) (T : Set (ι → k)) : Prop := ∀ x, (∀ A : MvPolynomial ι k, A.totalDegree ≤ C → (∀ y ∈ T, eval y A = 0) → eval x A = 0) → x ∈ polynomialZeroLocus T
def IsBoundedIrreducible (T : Set (ι → k)) : Prop := T.Nonempty ∧ ∀ A B : MvPolynomial ι k, (∀ x ∈ T, eval x (A * B) = 0) → (∀ x ∈ T, eval x A = 0) ∨ ∀ x ∈ T, eval x B = 0
def IsHomogeneousFamily (q : α → MvPolynomial ι k) : Prop := ∀ a, ∃ e, (q a).IsHomogeneous e
end
def FiniteSpecializationDegreeWitnesses : Prop := ∀ (O k σ : Type) [CommRing O] [IsNoetherianRing O] [Field k] [Finite σ] (m : MonomialOrder.{0, 0} σ) (J : Ideal (MvPolynomial σ O)), ∃ G : Finset (MvPolynomial σ O),
  ∀ (φ : O →+* k), ∀ p ∈ J, map φ p ≠ 0 → ∃ g ∈ G, g ∈ J ∧ map φ g ≠ 0 ∧ m.degree (map φ g) ≤ m.degree (map φ p)
def BoundedPolynomialForIntegrality : Prop := ∀ (k ι κ : Type) [Field k] [IsAlgClosed k] [Fintype ι] [Fintype κ] (D : ℕ), ∃ C, ∀ (α : Type) (π : κ → ι) (q : α → MvPolynomial ι k) w,
  (∀ a, (q a).totalDegree ≤ D) → w.totalDegree ≤ D → Control C ((· ∘ π) '' basicLocallyClosedSet q w)
def UltrafilterFatouRealization : Prop := ∀ (X : Type) [MeasurableSpace X] (P : Measure X) [IsProbabilityMeasure P] (U : Ultrafilter ℕ), ↑U ≤ (atTop : Filter ℕ) →
  ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (τ : Ω → ℕ → X), IsProbabilityMeasure μ ∧ ∀ f : ℕ → X → ℝ≥0∞, (∀ i, Measurable (f i)) →
    Measurable (fun ω => liminf (fun i => f i (τ ω i)) U) ∧ ∫⁻ ω, liminf (fun i => f i (τ ω i)) U ∂μ ≤ liminf (fun i => ∫⁻ x, f i x ∂P) U
def PolynomialRootHeightBound : Prop := ∀ (A : HeightStructure) n (c : Fin (n + 1) → ℂ) (a : ℂ), c ≠ 0 → ∑ j, c j * a ^ (j : ℕ) = 0 → A.h ![1, a] ≤ A.h c + Real.log (n + 1)
def HasComplexHeightRepresentation : Prop := ∃ (A : HeightStructure) (j : Qbar →+* ℂ), ∀ (κ : Type) [Fintype κ] (x : κ → Qbar), x ≠ 0 → absoluteLogHeight2 x = A.h (j ∘ x)
structure UltrafilterSpecialization where
  U : Ultrafilter ℕ
  r : ℕ → ℂ → Qbar
  top : ↑U ≤ (atTop : Filter ℕ)
  hom : (∀ i, r i 0 = 0 ∧ r i 1 = 1) ∧ ∀ a b, ∀ᶠ i in U, r i (a + b) = r i a + r i b ∧ r i (a * b) = r i a * r i b
structure BoundedHeightModel extends UltrafilterSpecialization where
  jet_block_map_eq_top : ∀ y : ℕ → Qbar, (∃ B, ∀ᶠ i in U, absoluteLogHeight2 ![1, y i] ≤ B) ↔ ∃ a, ∀ᶠ i in U, r i a = y i
structure HeightLimitModel extends BoundedHeightModel where
  A : HeightStructure
  ht : ∀ (κ : Type) [Fintype κ] (x : κ → ℂ), x ≠ 0 → Tendsto (fun i => absoluteLogHeight2 (r i ∘ x)) U (𝓝 (A.h x))
def UltrafilterSpecialization.mapCoefficients3 (L : UltrafilterSpecialization) (i : ℕ) {ι : Type} (P : Place2 ι) : MvPolynomial ι Qbar := ∑ m ∈ P.support, monomial m (L.r i (P.coeff m))
def HasBoundedHeightModel : Prop := Nonempty BoundedHeightModel
def HasHeightLimitModel : Prop := Nonempty HeightLimitModel
def HeightLimitConstruction : Prop := HasComplexHeightRepresentation → HeightBasicProperties → RandomEmbeddingLiftsToAutMeasure → UltrafilterFatouRealization → HasBoundedHeightModel → HasHeightLimitModel
def DerivationSpaceProperties : Prop := ∀ L : UltrafilterSpecialization, (∀ a ≠ 0, ∀ᶠ i in L.U, L.r i a ≠ 0) ∧ ∀ (ι : Type) (P : Place2 ι), (∀ i, (∀ m, (L.mapCoefficients3 i P).coeff m = L.r i (P.coeff m)) ∧ (L.mapCoefficients3 i P).totalDegree ≤ P.totalDegree ∧
    (∀ e, P.IsHomogeneous e → (L.mapCoefficients3 i P).IsHomogeneous e) ∧ (∀ a, L.mapCoefficients3 i (C a : Place2 ι) = C (L.r i a)) ∧ ∀ j, L.mapCoefficients3 i (X j : Place2 ι) = X j) ∧
  (∀ Q, ∀ᶠ i in L.U, L.mapCoefficients3 i (P + Q) = L.mapCoefficients3 i P + L.mapCoefficients3 i Q ∧ L.mapCoefficients3 i (P - Q) = L.mapCoefficients3 i P - L.mapCoefficients3 i Q ∧ L.mapCoefficients3 i (P * Q) = L.mapCoefficients3 i P * L.mapCoefficients3 i Q) ∧
  (∀ x, ∀ᶠ i in L.U, eval (L.r i ∘ x) (L.mapCoefficients3 i P) = L.r i (eval x P)) ∧ ∀ (κ : Type) (s : ι → Place2 κ), ∀ᶠ i in L.U, L.mapCoefficients3 i (bind₁ s P) = bind₁ (L.mapCoefficients3 i ∘ s) (L.mapCoefficients3 i P)
def BezoutIsolatedPoints : Prop := ∀ (L : UltrafilterSpecialization) (c : Finset ℂ), ∃ e : ℂ ≃+* Germ (L.U : Filter ℕ) Qbar, ∀ a ∈ c, e a = (↑fun i => L.r i a : Germ (L.U : Filter ℕ) Qbar)
def FiniteProjectionCoverTransfer : Prop := ∀ (L : UltrafilterSpecialization) (ι α γ : Type) (κ β : γ → Type) [Finite ι] [Finite α] [Finite γ] [∀ c, Finite (κ c)] [∀ c, Finite (β c)] (P : α → Place2 ι) w (π : ∀ c, ι → κ c)
  (Q : ∀ c, β c → Place2 (κ c)) (v : ∀ c, Place2 (κ c)), basicLocallyClosedSet P w ⊆ ⋃ c, (· ∘ π c) '' basicLocallyClosedSet (Q c) (v c) →
    ∀ᶠ i in L.U, basicLocallyClosedSet (L.mapCoefficients3 i ∘ P) (L.mapCoefficients3 i w) ⊆ ⋃ c, (· ∘ π c) '' basicLocallyClosedSet (L.mapCoefficients3 i ∘ Q c) (L.mapCoefficients3 i (v c))
def FiberwiseClosureTransfer : Prop := ∀ (L : UltrafilterSpecialization) (ι κ α β μ ν : Type) [Fintype ι] [Fintype κ] [Finite α] [Finite β] [Fintype μ] [Finite ν] (P : α → Place2 ι) w (Q : β → Place2 κ) v
  (a : μ → ι) (b : ν → ι) (a' : μ → κ) (b' : ν → κ), (∀ x ∈ basicLocallyClosedSet P w, x ∘ a ∈ polynomialZeroLocus ((· ∘ a') '' {z ∈ basicLocallyClosedSet Q v | z ∘ b' = x ∘ b})) →
    ∀ᶠ i in L.U, ∀ x ∈ basicLocallyClosedSet (L.mapCoefficients3 i ∘ P) (L.mapCoefficients3 i w), x ∘ a ∈ polynomialZeroLocus ((· ∘ a') '' {z ∈ basicLocallyClosedSet (L.mapCoefficients3 i ∘ Q) (L.mapCoefficients3 i v) | z ∘ b' = x ∘ b})
def primitiveSpecializationsDefinable : Prop := ∀ (L : UltrafilterSpecialization) (ι α : Type) [Fintype ι] [Finite α] (q : α → Place2 ι) w, IsBoundedIrreducible (basicLocallyClosedSet q w) → ∀ᶠ i in L.U, IsBoundedIrreducible (basicLocallyClosedSet (L.mapCoefficients3 i ∘ q) (L.mapCoefficients3 i w))
def DimensionTransfer : Prop := ∀ (L : UltrafilterSpecialization) (ι α : Type) [Fintype ι] [Finite α] (q : α → Place2 ι) w, ∀ᶠ i in L.U, dim (basicLocallyClosedSet (L.mapCoefficients3 i ∘ q) (L.mapCoefficients3 i w)) = dim (basicLocallyClosedSet q w)
def FiniteVanishingTestTransfer : Prop := ∀ (L : UltrafilterSpecialization) (ι α : Type) [Fintype ι] [Finite α] (q : α → Place2 ι) w (T : Set (ι → ℂ)) D, basicLocallyClosedSet q w ⊆ polynomialZeroLocus T → ∃ S : Finset (ι → ℂ), ↑S ⊆ T ∧
  ∀ᶠ i in L.U, ∀ A : MvPolynomial ι Qbar, A.totalDegree ≤ D → (∀ y ∈ S, eval (L.r i ∘ y) A = 0) → ∀ x ∈ basicLocallyClosedSet (L.mapCoefficients3 i ∘ q) (L.mapCoefficients3 i w), eval x A = 0
def HomogeneousMapHeightBounds : Prop := ∀ (L : BoundedHeightModel) (ι κ α : Type) [Fintype ι] [Fintype κ] [Finite α] (q : α → Place2 ι) (s : κ → Place2 ι) (e : ℕ), (∀ j, (s j).IsHomogeneous e) → ∃ c : ℝ, ∀ᶠ i in L.U,
  ∀ x : ι → Qbar, x ≠ 0 → (evalFamily (L.mapCoefficients3 i ∘ s) x ≠ 0 → absoluteLogHeight2 (evalFamily (L.mapCoefficients3 i ∘ s) x) ≤ e * absoluteLogHeight2 x + c) ∧ (IsHomogeneousFamily q → (∀ y ∈ basicLocallyClosedSet q 1, evalFamily s y = 0 → y = 0) → x ∈ basicLocallyClosedSet (L.mapCoefficients3 i ∘ q) 1 →
    evalFamily (L.mapCoefficients3 i ∘ s) x ≠ 0 ∧ e * absoluteLogHeight2 x ≤ absoluteLogHeight2 (evalFamily (L.mapCoefficients3 i ∘ s) x) + c)
def canonicalHeight2 {κ : Type} [Finite κ] (F : κ → MvPolynomial κ Qbar) (d : ℕ) (x : κ → Qbar) : ℝ := limUnder atTop fun l : ℕ => absoluteLogHeight2 ((evalFamily F)^[l] x) / (d : ℝ) ^ l
def CanonicalHeightProperties2 : Prop := ∀ (L : BoundedHeightModel) (κ α : Type) [Fintype κ] [Finite α] d (q : α → Place2 κ) (F : κ → Place2 κ), 2 ≤ d → (∀ j, (F j).IsHomogeneous d) → IsHomogeneousFamily q →
  (∀ y ∈ basicLocallyClosedSet q 1, evalFamily F y ∈ basicLocallyClosedSet q 1 ∧ (evalFamily F y = 0 → y = 0)) → ∃ c : ℝ, ∀ᶠ i in L.U, let G := L.mapCoefficients3 i ∘ F; ∀ x ∈ basicLocallyClosedSet (L.mapCoefficients3 i ∘ q) 1, x ≠ 0 → evalFamily G x ∈ basicLocallyClosedSet (L.mapCoefficients3 i ∘ q) 1 ∧ evalFamily G x ≠ 0 ∧
    Tendsto (fun l : ℕ => absoluteLogHeight2 ((evalFamily G)^[l] x) / (d : ℝ) ^ l) atTop (𝓝 (canonicalHeight2 G d x)) ∧ |absoluteLogHeight2 x - canonicalHeight2 G d x| ≤ c ∧ 0 ≤ canonicalHeight2 G d x ∧ canonicalHeight2 G d (evalFamily G x) = d * canonicalHeight2 G d x ∧
      ∀ t : Qbar, t ≠ 0 → canonicalHeight2 G d (t • x) = canonicalHeight2 G d x
def EventualHomogeneousHeightBounds : Prop := ∀ (L : UltrafilterSpecialization) (ι κ α : Type) [Fintype ι] [Fintype κ] [Finite α] (q : α → Place2 ι) (s : κ → Place2 ι) (e : ℕ), (∀ j, (s j).IsHomogeneous e) → ∀ᶠ i in L.U, ∃ c : ℝ,
  ∀ x : ι → Qbar, x ≠ 0 → (evalFamily (L.mapCoefficients3 i ∘ s) x ≠ 0 → absoluteLogHeight2 (evalFamily (L.mapCoefficients3 i ∘ s) x) ≤ e * absoluteLogHeight2 x + c) ∧ (IsHomogeneousFamily q → (∀ y ∈ basicLocallyClosedSet q 1, evalFamily s y = 0 → y = 0) → x ∈ basicLocallyClosedSet (L.mapCoefficients3 i ∘ q) 1 →
    evalFamily (L.mapCoefficients3 i ∘ s) x ≠ 0 ∧ e * absoluteLogHeight2 x ≤ absoluteLogHeight2 (evalFamily (L.mapCoefficients3 i ∘ s) x) + c)
def EventualCanonicalHeightBounds : Prop := ∀ (L : UltrafilterSpecialization) (κ α : Type) [Fintype κ] [Finite α] d (q : α → Place2 κ) (F : κ → Place2 κ), 2 ≤ d → (∀ j, (F j).IsHomogeneous d) → IsHomogeneousFamily q →
  (∀ y ∈ basicLocallyClosedSet q 1, evalFamily F y ∈ basicLocallyClosedSet q 1 ∧ (evalFamily F y = 0 → y = 0)) → ∀ᶠ i in L.U, ∃ c : ℝ, let G := L.mapCoefficients3 i ∘ F; ∀ x ∈ basicLocallyClosedSet (L.mapCoefficients3 i ∘ q) 1, x ≠ 0 → evalFamily G x ∈ basicLocallyClosedSet (L.mapCoefficients3 i ∘ q) 1 ∧ evalFamily G x ≠ 0 ∧
    Tendsto (fun l : ℕ => absoluteLogHeight2 ((evalFamily G)^[l] x) / (d : ℝ) ^ l) atTop (𝓝 (canonicalHeight2 G d x)) ∧ |absoluteLogHeight2 x - canonicalHeight2 G d x| ≤ c ∧ 0 ≤ canonicalHeight2 G d x ∧ canonicalHeight2 G d (evalFamily G x) = d * canonicalHeight2 G d x ∧
      ∀ t : Qbar, t ≠ 0 → canonicalHeight2 G d (t • x) = canonicalHeight2 G d x
def Condition (A : HeightStructure) {N d : ℕ} (f : ProjectiveEndomorphism ℂ N d) (Z : Set (Fin (N + 1) → ℂ)) : Prop := ∀ ε > (0 : ℝ), IsDenseIn {x | ∀ᶠ l in atTop, A.h (f.map_mem2^[l] x) ≤ ε * d ^ l} Z
def CanonicalHeightDensityBound : Prop := ∀ (L : UltrafilterSpecialization) (A : HeightStructure) N d (f : ProjectiveEndomorphism ℂ N d) n (q : Fin n → Place2 (Fin (N + 1))), 2 ≤ d → IsHomogeneousFamily q → IsConeVariety (basicLocallyClosedSet q 1 \ {0}) →
  Condition A f (basicLocallyClosedSet q 1 \ {0}) → ∃ (w : _) (e : ℕ), 0 < e ∧ w.IsHomogeneous e ∧ (basicLocallyClosedSet q w).Nonempty ∧ ∀ y ∈ basicLocallyClosedSet q w, ∃ C : ℝ,
    ∀ᶠ i in L.U, ∀ δ > 0, basicLocallyClosedSet (L.mapCoefficients3 i ∘ q) (L.mapCoefficients3 i w) ⊆ polynomialZeroLocus {z ∈ basicLocallyClosedSet (L.mapCoefficients3 i ∘ q) (L.mapCoefficients3 i w) | canonicalHeight2 (L.mapCoefficients3 i ∘ f.F) d z ≤ C * canonicalHeight2 (L.mapCoefficients3 i ∘ f.F) d (L.r i ∘ y) + δ}
end Diophantine3.SpecializationStatements
