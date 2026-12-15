/- Reading edition
States structural properties of smallness for tuples of polarized dynamical systems, such
as restriction, iteration and the algebraic-point case, and combines them into the general
smallness criterion.
-/

import P.AdditionalResults.E.EquidistributionConstructionAssemblies

set_option autoImplicit false
noncomputable section
namespace Bound2.A
open MvPolynomial MeasureTheory Filter Topology Classical
open scoped BoundedContinuousFunction ENNReal
open Coordinates4
def multihomogeneousRelations {I Ω : Type} [Field Ω] [Algebra ℂ Ω] {d : ℕ} (C : I → HomogeneousConeEndomorphism d) (z : ∀ i, (C i).κ → Ω) : Set (Place2 (Σ i, (C i).κ)) :=
  {P | (∃ m, P.IsWeightedHomogeneous (fun k => (Pi.single k.1 1 : I → ℕ)) m) ∧ aeval (fun k => z k.1 k.2) P = 0}
def componentwiseIterate {I Ω : Type} [Field Ω] [Algebra ℂ Ω] {d : ℕ} (C : I → HomogeneousConeEndomorphism d) (n : ℕ) (z : ∀ i, (C i).κ → Ω) (i : I) : (C i).κ → Ω := (fun w k => aeval w ((C i).F k))^[n] (z i)
def MultihomogenizationExists : Prop := ∀ (I Ω : Type) [Fintype I] [Field Ω] [Algebra ℂ Ω] d (C : I → HomogeneousConeEndomorphism d) (o : ∀ i, (C i).κ) (g : Place2 (Σ i, (C i).κ)), ∃ (g' : Place2 (Σ i, (C i).κ)) (m : I → ℕ),
  g'.IsWeightedHomogeneous (fun k => (Pi.single k.1 1 : I → ℕ)) m ∧ ∀ z : ∀ i, (C i).κ → Ω, (∀ i, z i (o i) ≠ 0) →
    aeval (fun k : Σ i, (C i).κ => z k.1 k.2) g' = aeval (fun k : Σ i, (C i).κ => z k.1 k.2 / z k.1 (o k.1)) g * ∏ i, z i (o i) ^ m i
def SmallnessBasicProperties : Prop := ForAllConePointFamilies fun A I Ω _ _ _ _ C y => (∀ (I' : Type) [Fintype I'] (f : I' → I), IsAdmissible18 A C y → IsAdmissible18 A (C ∘ f) fun i => y (f i)) ∧
  (∀ z : ∀ i, (C i).κ → Ω, (∀ i, z i ≠ 0) → multihomogeneousRelations C z = multihomogeneousRelations C y → IsAdmissible18 A C y → IsAdmissible18 A C z) ∧ (∀ i, IsAdmissible18 A C y ↔ IsAdmissible18 A C (Function.update y i (componentwiseIterate C 1 y i))) ∧
  ∀ x : ∀ i, (C i).κ → ℂ, (∀ i, y i = algebraMap ℂ Ω ∘ x i) → (IsAdmissible18 A C y ↔ ∀ i, (C i).Preperiodic (x i))
def SmallnessUnionOfBlocks : Prop := ForAllConePointFamilies fun A I _ _ _ _ _ C y => let subFamily := fun S : Set I => IsAdmissible18 A (fun i : S => C i) fun i => y i; let R := fun S : Set I => ⋃ i ∈ S, BoundContext.embed2 (y i)
  ∀ S T, subFamily S → subFamily T → (IsAlgebraicallyClosedUnderAction (R (S ∩ T)) (R S) ∨ BoundContext.translateWitt ℂ (R (S ∪ T)) = BoundContext.translateWitt ℂ (R S) + BoundContext.translateWitt ℂ (R T)) → subFamily (S ∪ T)
def SmallFromPeriodicIdeal : Prop := ForAllConePointFamilies fun A _ _ _ _ _ _ C y => ∀ n > 0, multihomogeneousRelations C (componentwiseIterate C n y) = multihomogeneousRelations C y → IsAdmissible18 A C y
def SmallFromStableLimitIdeal : Prop := ForAllConePointFamilies fun A I Ω _ _ _ _ C y => ∀ (S : Set I) (z : ∀ i, (C i).κ → Ω), (∀ i, z i ≠ 0) → (∀ a, ⋂ n, multihomogeneousRelations C (componentwiseIterate C (a + n) y) = multihomogeneousRelations C z) →
  IsAlgebraicallyClosedUnderAction (⋃ i ∈ S, BoundContext.embed2 (z i)) (⋃ i, BoundContext.embed2 (z i)) → (IsAdmissible18 A (fun i : S => C i) fun i => y i) → IsAdmissible18 A C y
theorem small_criterion_of_components (a : SmallnessBasicProperties) (b : SmallnessUnionOfBlocks) (c : SmallFromPeriodicIdeal) (e : SmallFromStableLimitIdeal) : ProductSmallnessCriterion := fun A I Ω _ _ _ d C y h k =>
  have a := a A I Ω d C y h k
  ⟨a.1, a.2.1, a.2.2.1, fun S T s t u => b A I Ω d C y h k S T s t (.inl u), fun S T s t u => b A I Ω d C y h k S T s t (.inr u), a.2.2.2,
    c A I Ω d C y h k, e A I Ω d C y h k⟩
def ComplexBaseChangePreservesDensity : Prop := ∀ (k : Type) [Field k] [IsAlgClosed k] (j : k →+* ℂ) N d (f : ProjectiveEndomorphism k N d) Y, IsConeVariety Y → ∃ (f' : ProjectiveEndomorphism ℂ N d) (Y' : Set (Fin (N + 1) → ℂ)),
  (∀ x, f'.map_mem2 (j ∘ x) = j ∘ f.map_mem2 x) ∧ IsConeVariety Y' ∧ (∀ P, IsDenseIn P Y → IsDenseIn ((j ∘ ·) '' P) Y') ∧ (IsDenseIn f'.preperiodicPoints Y' → IsDenseIn f.preperiodicPoints Y)
def UniformityOfComplexBaseChange : Prop := ComplexBaseChangePreservesDensity → uniformFromCore
end Bound2.A
