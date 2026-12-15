/- Reading edition
Builds Oseledets theory for invertible measurable matrix cocycles, including Birkhoff and
Kingman bounds, measurable subspace families, top Lyapunov subspaces and conjugacy to
block-diagonal cocycles with tempered growth.
-/

import Mathlib

set_option autoImplicit false
noncomputable section
namespace Bound2.G
open MeasureTheory ProbabilityTheory Filter Topology Metric Set
open scoped Matrix.Norms.Elementwise

variable {ι : Type} [Fintype ι] [DecidableEq ι] {Y : Type} [MeasurableSpace Y]
abbrev RealSquareMatrix (ι : Type) := Matrix ι ι ℝ
instance : MeasurableSpace (RealSquareMatrix ι) := borel _
instance : BorelSpace (RealSquareMatrix ι) := ⟨rfl⟩
def IsWeightPreservingUnit (w : ι → ℝ) (A : RealSquareMatrix ι) : Prop := IsUnit A ∧ ∀ i j, A i j ≠ 0 → w i = w j
def StrictlyRaisesWeight (w : ι → ℝ) (X : RealSquareMatrix ι) : Prop := ∀ i j, X i j ≠ 0 → w j < w i
def weightFlow (w : ι → ℝ) (t : ℝ) : RealSquareMatrix ι := Matrix.diagonal fun i => Real.exp (t * w i)
def natCocycle (T : Y → Y) (A : Y → RealSquareMatrix ι) : ℕ → Y → RealSquareMatrix ι
  | 0, _ => 1
  | n + 1, y => A (T^[n] y) * natCocycle T A n y
def HasSubexponentialNormalizedCocycleGrowth (P : Measure Y) (T : Y → Y) (w : ι → ℝ) (A : Y → RealSquareMatrix ι) : Prop :=
  Measurable A ∧ (∀ᵐ y ∂P, IsWeightPreservingUnit w (A y)) ∧ ∀ ε > (0 : ℝ), ∃ C : Y → ℝ, Measurable C ∧ ∀ᵐ y ∂P, ∀ n : ℕ,
    ‖weightFlow w (-n) * natCocycle T A n y‖ + ‖(natCocycle T A n y)⁻¹ * weightFlow w n‖ ≤ C y * C (T^[n] y) * Real.exp (ε * n)
def IsLogIntegrableWithInverse (P : Measure Y) (A : Y → RealSquareMatrix ι) : Prop := Integrable (fun y => Real.log (1 + ‖A y‖ + ‖(A y)⁻¹‖)) P
def IsMeasurableSubspaceFamily {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (v : Y → Submodule ℝ F) : Prop := ∀ c, Measurable fun y => infDist c (v y : Set F)

def InvariantSubspacesAreWeightInvariant : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (Y : Type) [MeasurableSpace Y] (P : Measure Y) [IsProbabilityMeasure P] (T : Y → Y)
  (w : ι → ℝ) (A : Y → RealSquareMatrix ι) (v : Y → Submodule ℝ (ι → ℝ)), MeasurePreserving T P P → HasSubexponentialNormalizedCocycleGrowth P T w A → IsMeasurableSubspaceFamily v →
    (∀ᵐ y ∂P, v (T y) ≤ (v y).map (A y).mulVecLin) → ∀ᵐ y ∂P, (v y).map (A y).mulVecLin = v (T y) ∧ ∀ t, (v y).map (weightFlow w t).mulVecLin = v y
def LusinCompactImage : Prop := ∀ (Y : Type) [MeasurableSpace Y] [StandardBorelSpace Y] (P : Measure Y) [IsFiniteMeasure P] (F : Y → ℕ → ℝ) (G : Set Y),
  Measurable F → (∀ᵐ y ∂P, y ∈ G) → ∀ η > (0 : ENNReal), ∃ K ⊆ G, MeasurableSet K ∧ P Kᶜ ≤ η ∧ IsCompact (F '' K)
def MeasurableIntersectionOfKernels : Prop := ∀ (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] (Y : Type) [MeasurableSpace Y]
  (f : ℕ → Y → F →ₗ[ℝ] ℝ), (∀ i c, Measurable fun y => f i y c) → IsMeasurableSubspaceFamily fun y => ⨅ i, LinearMap.ker (f i y)
def GrowthBoundCriterion : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (Y : Type) [MeasurableSpace Y] (P : Measure Y) [IsProbabilityMeasure P] (T : Y → Y)
  (w : ι → ℝ) (A : Y → RealSquareMatrix ι), Ergodic T P → HasSubexponentialNormalizedCocycleGrowth P T w A →
    (Integrable (fun y => Real.log (1 + ‖A y‖)) P ∨ Integrable (fun y => Real.log (1 + ‖(A y)⁻¹‖)) P) → IsLogIntegrableWithInverse P A

def intCocycle (T : Y ≃ᵐ Y) (A : Y → RealSquareMatrix ι) : ℤ → Y → RealSquareMatrix ι
  | .ofNat n, y => natCocycle T A n y
  | .negSucc n, y => (natCocycle T A (n + 1) (T.symm^[n + 1] y))⁻¹
def intIterate (T : Y ≃ᵐ Y) : ℤ → Y → Y
  | .ofNat n => T^[n]
  | .negSucc n => T.symm^[n + 1]
def HasTwoSidedGrowthBound (T : Y ≃ᵐ Y) (A : Y → RealSquareMatrix ι) (χ : ℝ) (y : Y) (v : ι → ℝ) : Prop :=
  ∀ ε > (0 : ℝ), ∃ C, ∀ n : ℤ, ‖(intCocycle T A n y).mulVec v‖ ≤ C * Real.exp (χ * n + ε * |(n : ℝ)|)
def IsIntegrableErgodicCocycle (P : Measure Y) (T : Y ≃ᵐ Y) (A : Y → RealSquareMatrix ι) : Prop := Ergodic T P ∧ Measurable A ∧ (∀ y, IsUnit (A y)) ∧ IsLogIntegrableWithInverse P A
def IsMeasurableGrowthBasis (P : Measure Y) (T : Y ≃ᵐ Y) (A : Y → RealSquareMatrix ι) (w : ι → ℝ) (Z : Y → RealSquareMatrix ι) : Prop :=
  Measurable Z ∧ ∀ᵐ y ∂P, IsUnit (Z y) ∧ IsWeightPreservingUnit w ((Z (T y))⁻¹ * A y * Z y) ∧ ∀ i, HasTwoSidedGrowthBound T A (w i) y fun j => Z y j i
def Sub (P : Measure Y) (T : Y → Y) (a : ℕ → Y → ℝ) (χ : ℝ) : Prop := (∀ n, Measurable (a n) ∧ Integrable (a n) P) ∧ (∀ y, a 0 y = 0) ∧
  (∀ k n y, a (k + n) y ≤ a k y + a n (T^[k] y)) ∧ Tendsto (fun n : ℕ => (∫ y, a n y ∂P) / n) atTop (𝓝 χ)
def OseledetsBlockConjugacyExists : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (Y : Type) [MeasurableSpace Y] (P : Measure Y) [IsProbabilityMeasure P] (T : Y ≃ᵐ Y)
  (A : Y → RealSquareMatrix ι), IsIntegrableErgodicCocycle P T A → ∃ w Z, IsMeasurableGrowthBasis P T A w Z
def IntegerCocycleIdentities : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (Y : Type) [MeasurableSpace Y] (T : Y ≃ᵐ Y) (A : Y → RealSquareMatrix ι), (∀ y, IsUnit (A y)) →
  (∀ k n y, intIterate T (k + n) y = intIterate T n (intIterate T k y) ∧ intCocycle T A (k + n) y = intCocycle T A n (intIterate T k y) * intCocycle T A k y ∧ IsUnit (intCocycle T A n y)) ∧
  (Measurable A → ∀ n, Measurable (intCocycle T A n) ∧ Measurable fun y => (A y)⁻¹)
def BirkhoffErgodicTheorem : Prop := ∀ (Y : Type) [MeasurableSpace Y] (P : Measure Y) [IsProbabilityMeasure P] (T : Y → Y) (f : Y → ℝ), Ergodic T P → Measurable f →
  Integrable f P → ∀ᵐ y ∂P, Tendsto (fun n : ℕ => birkhoffSum T f n y / n) atTop (𝓝 (∫ y, f y ∂P))
def TemperedSublinearGrowth : Prop := ∀ (Y : Type) [MeasurableSpace Y] (P : Measure Y) [IsProbabilityMeasure P] (T : Y ≃ᵐ Y) (f : Y → ℝ), Ergodic T P → Measurable f →
  Integrable (fun y => f (T y) - f y) P → ∀ᵐ y ∂P, ∀ ε > (0 : ℝ), ∃ C, ∀ n : ℤ, |f (intIterate T n y)| ≤ C + ε * |(n : ℝ)|
def KingmanUpperBound : Prop := ∀ (Y : Type) [MeasurableSpace Y] (P : Measure Y) [IsProbabilityMeasure P] (T : Y → Y) a χ, Ergodic T P → Sub P T a χ →
  ∀ᵐ y ∂P, ∀ ε > (0 : ℝ), ∃ C, ∀ n : ℕ, a n y ≤ C + (χ + ε) * n
def PositiveMeasureOfFrequentRecordTimes : Prop := ∀ (Y : Type) [MeasurableSpace Y] (P : Measure Y) [IsProbabilityMeasure P] (T : Y → Y) a χ, MeasurePreserving T P P → Sub P T a χ →
  0 < χ → P {y | ∃ᶠ n in atTop, ∀ k ≤ n, a (n - k) (T^[k] y) ≤ a n y} ≠ 0
def SubspaceGeometryProperties : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι], ∃ p : Submodule ℝ (ι → ℝ) → RealSquareMatrix ι,
  (∀ v, (p v).transpose = p v ∧ p v * p v = p v ∧ LinearMap.range (p v).mulVecLin = v ∧ (p v).trace = Module.finrank ℝ v) ∧
  (∀ (Y : Type) [MeasurableSpace Y] (v : Y → Submodule ℝ (ι → ℝ)), IsMeasurableSubspaceFamily v ↔ Measurable fun y => p (v y)) ∧
  ∃ c : ℝ, ∀ (g : RealSquareMatrix ι) v v', IsUnit g → ‖p (v.map g.mulVecLin) - p (v'.map g.mulVecLin)‖ ≤ c * ‖g‖ * ‖g⁻¹‖ * ‖p v - p v'‖
def SummableSubspaceMeasurable : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (Y : Type) [MeasurableSpace Y] (B : ℕ → Y → RealSquareMatrix ι) (v : Y → Submodule ℝ (ι → ℝ)),
  (∀ k, Measurable (B k)) → (∀ y u, u ∈ v y ↔ Summable fun k => ‖(B k y).mulVec u‖ ^ 2) → IsMeasurableSubspaceFamily v
def TopLyapunovSubspaceExists : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] [Nonempty ι] (Y : Type) [MeasurableSpace Y] (P : Measure Y) [IsProbabilityMeasure P]
  (T : Y ≃ᵐ Y) (A : Y → RealSquareMatrix ι), IsIntegrableErgodicCocycle P T A → ∃ (χ : ℝ) (k : ℕ) (v : Y → Submodule ℝ (ι → ℝ)), 0 < k ∧ IsMeasurableSubspaceFamily v ∧ ∀ᵐ y ∂P, Module.finrank ℝ (v y) = k ∧
    (v y).map (A y).mulVecLin = v (T y) ∧ (∀ u ∈ v y, HasTwoSidedGrowthBound T A χ y u) ∧ ∀ ε > (0 : ℝ), ∃ C, ∀ n : ℕ, ‖(intCocycle T A (-n) y)⁻¹‖ ≤ C * Real.exp ((χ + ε) * n)
def ExistsBoundedMeasurableAdaptedBasis : Prop := ∀ (k l : ℕ) (Y : Type) [MeasurableSpace Y] (v : Y → Submodule ℝ (Fin k ⊕ Fin l → ℝ)), IsMeasurableSubspaceFamily v →
  ∃ (M : Y → RealSquareMatrix (Fin k ⊕ Fin l)) (c : ℝ), Measurable M ∧ ∀ y, IsUnit (M y) ∧ ‖M y‖ + ‖(M y)⁻¹‖ ≤ c ∧
    (Module.finrank ℝ (v y) = k → ∀ u, (M y).mulVec u ∈ v y ↔ ∀ i, u (.inr i) = 0)
def UniformOrbitEstimates : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (Y : Type) [MeasurableSpace Y] (P : Measure Y) [IsProbabilityMeasure P] (T : Y ≃ᵐ Y)
  (A : Y → RealSquareMatrix ι) (χ : ℝ), IsIntegrableErgodicCocycle P T A → (∀ᵐ y ∂P, ∀ u, HasTwoSidedGrowthBound T A χ y u) →
    ∀ᵐ y ∂P, ∀ ε > (0 : ℝ), ∃ C, ∀ k n : ℤ, ‖intCocycle T A n (intIterate T k y)‖ ≤ C * Real.exp (χ * n + ε * (|(n : ℝ)| + |(k : ℝ)|))
def UpperTriangularCocycleSplitting : Prop := ∀ (k l : ℕ) (Y : Type) [MeasurableSpace Y] (P : Measure Y) [IsProbabilityMeasure P] (T : Y ≃ᵐ Y) (A : Y → RealSquareMatrix (Fin k ⊕ Fin l))
  (χ : ℝ) w Z, IsIntegrableErgodicCocycle P T A → (∀ y, (A y).toBlocks₂₁ = 0) → IsIntegrableErgodicCocycle P T (fun y => (A y).toBlocks₁₁) → IsIntegrableErgodicCocycle P T (fun y => (A y).toBlocks₂₂) →
    (∀ᵐ y ∂P, ∀ u, HasTwoSidedGrowthBound T (fun y => (A y).toBlocks₁₁) χ y u) → IsMeasurableGrowthBasis P T (fun y => (A y).toBlocks₂₂) w Z → (∀ i, w i ≤ χ) →
    ∃ Z', IsMeasurableGrowthBasis P T A (Sum.elim (fun _ => χ) w) Z'
def OseledetsFromComponents : Prop := IntegerCocycleIdentities → TopLyapunovSubspaceExists → ExistsBoundedMeasurableAdaptedBasis → UpperTriangularCocycleSplitting → OseledetsBlockConjugacyExists
def OseledetsConjugacyConsequences : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (Y : Type) [MeasurableSpace Y] (P : Measure Y) [IsProbabilityMeasure P] (T : Y ≃ᵐ Y)
  (A : Y → RealSquareMatrix ι) w Z, MeasurePreserving T P P → Measurable A → (∀ y, IsUnit (A y)) → IsMeasurableGrowthBasis P T A w Z →
    HasSubexponentialNormalizedCocycleGrowth P T w (fun y => (Z (T y))⁻¹ * A y * Z y) ∧ ∀ᵐ y ∂P, ∀ χ u, HasTwoSidedGrowthBound T A χ y ((Z y).mulVec u) ↔ ∀ i, u i ≠ 0 → w i = χ

end Bound2.G
