/- Reading edition
States propositions about theta-type embeddings, quadratic height potentials and
quasi-periodic entire functions, including small-height multiplicative dependence and
fiber height comparisons, as hypotheses for later assembly.
-/

import P.AdditionalResults.D.DenseSmallAndPreperiodicPoints

set_option autoImplicit false
noncomputable section
namespace Bound2.A
open MvPolynomial MeasureTheory Filter Topology Classical
open scoped BoundedContinuousFunction ENNReal
open Coordinates4
def IsQuadraticPlusAffine {g : ℕ} (q : (Fin g → ℂ) → ℝ) : Prop := ∃ (B : (Fin g → ℂ) →ₗ[ℝ] (Fin g → ℂ) →ₗ[ℝ] ℝ) (l : (Fin g → ℂ) →ᵃ[ℝ] ℝ), ∀ z, q z = B z z + l z
def complexSymmetricDifference {g : ℕ} (q : (Fin g → ℂ) → ℝ) (v : Fin g → ℂ) : ℝ := q v + q (-v) + q (Complex.I • v) + q (-(Complex.I • v)) - 4 * q 0
section hom
variable {M D : ℕ} {θ : ProjectiveEndomorphism ℂ M D} {B : Set (Fin (M + 1) → ℂ)} (H : AbelianUniformization θ B)
def periodLattice5 : Submodule ℤ (Fin H.g → ℂ) := .span ℤ (Set.range H.basis)
def isQuadraticHeightPotential (q : (Fin H.g → ℂ) → ℝ) (κ : (Fin H.g → ℂ) → Fin H.t → ℝ) : Prop := IsQuadraticPlusAffine q ∧ (∀ j, IsQuadraticPlusAffine (κ · j)) ∧ (∀ z, κ (H.φ z) = (D : ℝ) • κ z) ∧
  (∀ z u, IsGreatest {x | ∃ i, H.ϑ i z ≠ 0 ∧ x = ∑ j, H.χ i j * ((u j).re - κ z j)} (inducedMap θ.F D (H.Φ (z, u)) - q z)) ∧
  (∀ i, H.ϑ i ≠ 0 → ∀ v, 0 ≤ complexSymmetricDifference (fun z => q z - ∑ j, H.χ i j * κ z j) v) ∧ (∀ v, complexSymmetricDifference q (H.φ v) = D * complexSymmetricDifference q v) ∧
  (∀ v ≠ 0, ∃ i, H.ϑ i ≠ 0 ∧ 0 < complexSymmetricDifference (fun z => q z - ∑ j, H.χ i j * κ z j) v) ∧
  ∀ z (w : Fin H.t → ℝ), w ≠ 0 → ∀ i, H.ϑ i ≠ 0 → ∃ i', H.ϑ i' z ≠ 0 ∧ ∑ j, H.χ i j * w j ≤ ∑ j, H.χ i' j * w j ∧ ∃ i'', H.ϑ i'' z ≠ 0 ∧ ∑ j, H.χ i'' j * w j < ∑ j, H.χ i' j * w j
def selectedCoordinates (z : Fin H.g → ℂ) : Fin (M + 1) → ℂ := fun i => if H.χ i = 0 then H.ϑ i z else 0
def shiftedDifferenceTriples (o : Fin H.g → ℂ) : Set (Fin 3 → Fin (M + 1) → ℂ) := {x | ∃ (z z' : _) (c : Fin 3 → ℂ), x = ![c 0 • selectedCoordinates H z, c 1 • selectedCoordinates H z', c 2 • selectedCoordinates H (z - z' + o)]}
def Std : Prop := (∀ i j, 0 ≤ H.χ i j) ∧ (∀ z, selectedCoordinates H z ≠ 0 ∧ (∀ z' (c : ℂ), selectedCoordinates H z' = c • selectedCoordinates H z → z' - z ∈ periodLattice5 H) ∧ ∀ j, ∃ i, H.χ i = Pi.single j 1 ∧ H.ϑ i z ≠ 0) ∧
  (∀ q κ, isQuadraticHeightPotential H q κ → ∀ z, κ (Complex.I • z) = κ z) ∧ (∀ z v, v ≠ 0 → LinearIndependent ℂ ![selectedCoordinates H z, fderiv ℂ (selectedCoordinates H) z v])
def AuxiliaryBounds : Prop := ∀ τ : ComplexRingAut, ∃ (θ' : ProjectiveEndomorphism ℂ M D) (H' : AbelianUniformization θ' ((τ ∘ ·) '' B)), θ'.F = slotDegree τ θ.F ∧ Std H' ∧ ∀ i, H'.χ i = 0 ↔ H.χ i = 0
def puncturedConeClosure (T : Set (Fin (M + 1) → ℂ)) : Set (Fin (M + 1) → ℂ) := {x | x ≠ 0 ∧ ∀ P, (∀ y ∈ T, ∀ c : ℂ, eval (c • y) P = 0) → eval x P = 0}
end hom
def ForAllHomogeneousData (P : ∀ {M D : ℕ} {θ : ProjectiveEndomorphism ℂ M D} {B : Set (Fin (M + 1) → ℂ)}, AbelianUniformization θ B → Prop) : Prop :=
  ∀ M D (θ : ProjectiveEndomorphism ℂ M D) B (H : AbelianUniformization θ B), 2 ≤ D → P H
def automorphicFunctionSpace {g : ℕ} (b : Module.Basis (Fin (2 * g)) ℝ (Fin g → ℂ)) (β : Fin (2 * g) → (Fin g → ℂ) →ᵃ[ℂ] ℂ) : Set ((Fin g → ℂ) → ℂ) :=
  {η | Differentiable ℂ η ∧ ∀ l z, η (z + b l) = Complex.exp (β l z) * η z}
def thetaQuadraticGrowthStatement : Prop := ∀ g b β, ∀ η ∈ automorphicFunctionSpace (g := g) b β, η ≠ 0 → ∃ q, IsQuadraticPlusAffine q ∧ (∀ l z, q (z + b l) = q z + (β l z).re) ∧ (∀ v, 0 ≤ complexSymmetricDifference q v) ∧
  ∀ v, complexSymmetricDifference q v = 0 → ∃ (a : (Fin g → ℂ) →ᵃ[ℂ] ℂ) (c : ℂ), ∀ η' ∈ automorphicFunctionSpace b β, ∀ z (s : ℂ), η' (z + s • v) = Complex.exp (s * a z + c * s ^ 2) * η' z
def AutomorphicVanishingOrderBound : Prop := ∀ g (b : Module.Basis (Fin (2 * g)) ℝ (Fin g → ℂ)), ∃ c : ℝ, ∀ β, ∀ η ∈ automorphicFunctionSpace b β, ∀ (q : (Fin g → ℂ) → ℝ) (K : ℝ) (m : ℕ), Continuous q →
  (∀ l z, q (z + b l) = q z + (β l z).re) → (∀ z, |q z| ≤ K * (1 + ‖z‖ ^ 2)) → c * K < m → η =O[𝓝 0] (‖·‖ ^ m) → η = 0
def ConePotentialAndCharts : Prop := ForAllHomogeneousData fun H => ∃ q κ, isQuadraticHeightPotential H q κ
def AffineImageClosureDimensionBound : Prop := ForAllHomogeneousData fun H => ∀ p₀ (L : Submodule ℂ ((Fin H.g → ℂ) × (Fin H.t → ℂ))), IsConeVariety (puncturedConeClosure ((H.Φ <| p₀ + ·) '' L)) ∧ Module.finrank ℂ L + 1 ≤ dim (puncturedConeClosure ((H.Φ <| p₀ + ·) '' L))
def frameReductionExists : Prop := ForAllHomogeneousData fun {_ _ θ _} H => ∃ α : (Fin H.g → ℂ) → Fin H.t → ℂ, (∀ j, IsQuadraticPlusAffine (fun z => (α z j).re) ∧ IsQuadraticPlusAffine fun z => (α z j).im) ∧ α 0 = 0 ∧
  (∀ l ∈ periodLattice5 H, ∃ a : (Fin H.g → ℂ) →ₗ[ℂ] Fin H.t → ℂ, (∀ z u, ∃ c : ℂ, H.Φ (z + l, u + a z + α l) = c • H.Φ (z, u)) ∧
    (∀ j, IsOfFinOrder (Complex.exp ((α l - α (-l)) j))) ∧ ∀ l' ∈ periodLattice5 H, ∀ j, IsOfFinOrder (Complex.exp ((α (l + l') - α l - α l' - a l') j))) ∧
  ∀ z u, H.Φ (z, u) ∈ θ.preperiodicPoints ↔ (∃ n : ℕ, 0 < n ∧ n • z ∈ periodLattice5 H) ∧ ∀ j, IsOfFinOrder (Complex.exp (u j - α z j))
def LatticeSpanOrLargerSubspaceInClosure : Prop := ∀ g (b : Module.Basis (Fin (2 * g)) ℝ (Fin g → ℂ)) (L : Submodule ℝ (Fin g → ℂ)), let Λ := Submodule.span ℤ (Set.range b)
  L ≤ .span ℝ ((L : Set _) ∩ Λ) ∨ ∃ L', L < L' ∧ (L' : Set (Fin g → ℂ)) ⊆ closure {x | ∃ v ∈ L, x - v ∈ Λ}
def TorsionImpliesDenseSpecialisations : Prop := ForAllHomogeneousData fun {_ _ θ _} H => ∀ S, H.Torsion2 S → IsDenseIn θ.preperiodicPoints S
def smallHeightMultiplicativeDependence : Prop := ∀ (A : HeightStructureWithFiniteness) (ι κ Ω : Type) [Fintype ι] [Fintype κ] [Field Ω] [Algebra ℂ Ω] (y : ι → Ω) (a b : κ → Place2 ι),
  (∀ k, aeval y (a k) ≠ 0 ∧ aeval y (b k) ≠ 0) → (∀ ε > 0, ∃ᶠ x in gen (BoundContext.defectIdeal ℂ y), ∀ k, A.h ![eval x (a k), eval x (b k)] < ε) →
    ∃ Λ : Submodule ℤ (κ → ℤ), BoundContext.translateWitt ℂ (Set.range fun k => aeval y (a k) / aeval y (b k)) + Module.finrank ℤ Λ = Fintype.card κ ∧
      ∀ n ∈ Λ, IsOfFinOrder (∏ k, (aeval y (a k) / aeval y (b k)) ^ n k)
def AnalyticImageProperties : Prop := ∀ g n m (b : Module.Basis (Fin (2 * g)) ℝ (Fin g → ℂ)) (ϑ : Fin n → (Fin g → ℂ) → Fin m → ℂ), (∀ i, Differentiable ℂ (ϑ i) ∧ (∀ z, ϑ i z ≠ 0) ∧
  ∀ l, ∃ β : (Fin g → ℂ) →ᵃ[ℂ] ℂ, ∀ z, ϑ i (z + b l) = Complex.exp (β z) • ϑ i z) → let E := {x : Fin n × Fin m → ℂ | ∃ (z : _) (c : Fin n → ℂ), ∀ i j, x (i, j) = c i * ϑ i z j}
  dim E ≤ g + n ∧ (dim E = g + n → Closed2 Set.univ E)
def DifferenceTriplesUnderConjugation : Prop := ForAllHomogeneousData fun {M D θ B} H => Std H → ∀ (τ : ComplexRingAut) (θ' : ProjectiveEndomorphism ℂ M D) (H' : AbelianUniformization θ' ((τ ∘ ·) '' B)), θ'.F = slotDegree τ θ.F → Std H' → (∀ i, H'.χ i = 0 ↔ H.χ i = 0) →
  ∃ o, shiftedDifferenceTriples H' o = (fun x i => τ ∘ x i) '' shiftedDifferenceTriples H 0
def NearIdentitySymmetryExtension : Prop := ForAllHomogeneousData fun {_ _ _ B} H => Std H → ∀ x ∈ B, (∃ i, H.χ i = 0 ∧ x i ≠ 0) → (∀ j, ∃ i, H.χ i = Pi.single j 1 ∧ x i ≠ 0) → ∃ p, ∃ c : ℂ, x = c • H.Φ p
def fiberHeightComparison : Prop := ∀ (A : HeightStructureWithFiniteness) (κ κ' : Type) [Fintype κ] [Fintype κ'] (J : Ideal (Place2 (κ ⊕ κ'))) (J' : Ideal (Place2 κ)),
  (∀ x y (c c' : ℂ), Sum.elim x y ∈ zeroLocus6 J → Sum.elim (c • x) (c' • y) ∈ zeroLocus6 J) → (∀ x ∉ zeroLocus6 J', ∀ k, {y | Sum.elim x y ∈ zeroLocus6 J ∧ y k = 1}.Finite) →
    ∃ c : ℝ, ∀ x ∉ zeroLocus6 J', ∀ y, x ≠ 0 → y ≠ 0 → Sum.elim x y ∈ zeroLocus6 J → A.h y ≤ c * A.h x + c
def DenseSmallPointsImplyTorsionTranslate : Prop := ForAllHomogeneousData fun {_ _ θ _} H => Std H → AuxiliaryBounds H → ∀ A V, IsConeVariety V → V ⊆ puncturedConeClosure (Set.range (selectedCoordinates H)) → hasDenseSmallPoints A θ V → ∃ (z₀ : _) (n : ℕ) (L : Submodule ℂ _), 0 < n ∧ n • z₀ ∈ periodLattice5 H ∧
  L.restrictScalars ℝ ≤ .span ℝ ((L : Set _) ∩ periodLattice5 H) ∧ V = {x | ∃ v ∈ L, ∃ c : ℂ, c ≠ 0 ∧ x = c • selectedCoordinates H (z₀ + v)}
def FiniteOrderOfGenericSmallHeights : Prop := ForAllHomogeneousData fun {M _ θ _} H => Std H → AuxiliaryBounds H → ∀ (A : HeightStructureWithFiniteness) (Ω : Type) [Field Ω] [Algebra ℂ Ω] (a : Fin (M + 1) → Ω) (c : Ω), a ≠ 0 → c ≠ 0 →
  (∀ P, (∀ x ∈ puncturedConeClosure (Set.range (selectedCoordinates H)), eval x P = 0) → aeval a P = 0) → IsAlgebraicallyClosedUnderAction (BoundContext.embed2 a) {c} →
  (∀ ε > 0, ∃ᶠ x in gen (BoundContext.defectIdeal ℂ fun o : Option (Fin (M + 1)) => o.elim c a), logHeight2 A (toConeEndomorphism θ) (x ∘ some) < ε ∧ A.h ![1, x none] < ε) → IsOfFinOrder c
def DenseSmallPointsImplyTorsionAndLift : Prop := ForAllHomogeneousData fun {_ _ θ B} H => Std H → AuxiliaryBounds H → ∀ A S, IsConeVariety S → S ⊆ B → (∃ p, H.Φ p ∈ S) → hasDenseSmallPoints A θ S → H.Torsion2 S ∧
  ∃ (p₀ : _) (L : Submodule ℂ ((Fin H.g → ℂ) × (Fin H.t → ℂ))), dim S = Module.finrank ℂ L + 1 ∧ ∀ p, H.Φ p ∈ S ↔ ∃ v ∈ L, ∃ l ∈ periodLattice5 H,
    ∃ a : (Fin H.g → ℂ) →ᵃ[ℂ] Fin H.t → ℂ, (∀ z u, ∃ c : ℂ, H.Φ (z + l, u + a z) = c • H.Φ (z, u)) ∧ p = p₀ + v + (l, a (p₀ + v).1)

end Bound2.A
