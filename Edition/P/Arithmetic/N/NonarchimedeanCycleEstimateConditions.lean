/- Reading edition
Formulates rigidity, disk mapping, residue duality and determinant estimates for
polynomial cycles, together with combinatorial conditions controlling products of orbit
differences.
-/

import P.Arithmetic.P.PolynomialCyclesAndCriticalDisks

noncomputable section

open Polynomial Finset Function Filter Topology MeasureTheory
open scoped Classical ENNReal

namespace ArithmeticCore.DiscreteRankOneValuation

def ForAllNontriviallyValuedCycles (P : ∀ (L : Type) [Field L] (e n : ℕ) [NeZero n], CycleWithMarkedCriticalPoints L e n → AbsoluteValue L ℝ → Prop) : Prop :=
  ∀ (L : Type) [Field L] [IsAlgClosed L] [CharZero L] (e n : ℕ) [NeZero n] (Z : CycleWithMarkedCriticalPoints L e n) (v : AbsoluteValue L ℝ),
    NonarchimedeanTrivialOnNaturals v → (∃ t : L, 1 < v t) → P L e n Z v

def ComplexPolynomialAreaInequality : Prop := ∀ (g : ℂ[X]) (h : ℂ → ℝ≥0∞) (W : Set ℂ), 1 ≤ g.natDegree → Measurable h → MeasurableSet W →
  ∫⁻ w in W, ((g - C w).roots.map fun z => h z / ‖(derivative g).eval z‖ₑ ^ 2).sum ≤
    ∫⁻ z in (fun z => g.eval z) ⁻¹' W, h z

def InvariantPartialFractionRigidity (k : Type) [Field k] : Prop := ∀ (g : k[X]) (T exceptSet2 : Finset k) (s r R : k → k), 2 ≤ g.natDegree →
  (∀ b ∈ T, g.eval b = b) → (∀ b ∈ T, r b ≠ 0 → (derivative g).eval b = 1) →
  (∀ z, R z = ∑ b ∈ T, (s b / (z - b) + r b / (z - b) ^ 2)) →
  (∀ w ∉ exceptSet2, ((g - C w).roots.map fun z => R z / (derivative g).eval z ^ 2).sum = R w) → ∀ b ∈ T, s b = 0 ∧ r b = 0
def ComplexPartialFractionRigidity : Prop := InvariantPartialFractionRigidity ℂ
def AlgebraicallyClosedFieldCase : Prop := ∀ (k : Type) [Field k] [IsAlgClosed k] [CharZero k], InvariantPartialFractionRigidity k

def PolynomialDiskEstimates : Prop := ForAllNontriviallyValuedCycles fun L _ _ _ _ Z v => ∀ (z : L) (s : ℝ), 0 < s →
  (∀ y y', v (y - z) ≤ s → v (y' - z) ≤ s → v (Z.f.eval y - Z.f.eval y') ≤ v (y - y') * Z.diskExpansionFactor v z s) ∧
  (∀ w, v (w - Z.f.eval z) ≤ Z.imported_height_final_tail v z s →
    ((Z.f - C w).roots.filter fun y => v (y - z) ≤ s).card = Z.criticalPointCount v z s + 1) ∧
  (∀ k, v ((taylor z Z.f).coeff (k + 1)) * s ^ k ≤ Z.diskExpansionFactor v z s) ∧
  v ((taylor z Z.f).coeff (Z.criticalPointCount v z s + 1)) * s ^ Z.criticalPointCount v z s = Z.diskExpansionFactor v z s ∧
  v ((derivative Z.f).eval z) = Z.diskExpansionFactor v z 0

def OrbitExpansionBounds : Prop := ForAllNontriviallyValuedCycles fun _ _ _ _ _ Z v => (∀ i, 1 ≤ Z.diskExpansionFactor v (Z.x i) (v (Z.x i - Z.x (i + 1)))) ∧
  (∀ i, Z.diskExpansionFactor v (Z.x i) (v (Z.x i - Z.x (i + 1))) = 1 → ∀ a, v (Z.x a - Z.x i) ≤ v (Z.x i - Z.x (i + 1))) ∧
  1 ≤ ∏ t, Z.diskExpansionFactor v (Z.x t) (Z.minCyclePointDistance v t) ∧
  ∀ a, v (Z.x a - Z.x 0) ≤ v (Z.x 0 - Z.x 1) * ∏ i, Z.diskExpansionFactor v (Z.x i) (v (Z.x i - Z.x (i + 1)))

def BackwardDiskRadiusDichotomy : Prop := ForAllNontriviallyValuedCycles fun _ _ _ n _ Z v => (1 < v Z.convolveMatrix ∨ ∃ values8, Z.ImportedChain v values8) ∧
  ∀ (b : ℕ → ZMod n) (s : ℕ → ℝ), (∀ k, 0 < s k ∧ Z.imported_height_final_tail v (Z.x (b (k + 1))) (s (k + 1)) = s k ∧
    v (Z.x (b (k + 1) + 1) - Z.x (b k)) ≤ s k) → (1 < v Z.convolveMatrix → ∃ k, s k < Z.minCyclePointDistance v (b k)) ∧
    ∀ values8, Z.ImportedChain v values8 → values8 (b 0) ≤ s 0 → ∀ ε > 0, ∃ k, |s k - values8 (b k)| < ε

def CycleRadiusClassBounds : Prop := ForAllNontriviallyValuedCycles fun _ _ _ n _ Z v => ∀ values8, Z.ImportedChain v values8 →
  (∀ a b, v (Z.x a - Z.x b) ≤ values8 a → values8 b = values8 a ∧ v (Z.x (a - 1) - Z.x (b - 1)) ≤ values8 (a - 1)) ∧
  ∀ a₀ b₀, a₀ ≠ b₀ → v (Z.x a₀ - Z.x b₀) < values8 a₀ → (∀ a j, values8 a ≤ v (Z.x a - Z.c j)) ∧ ∃ m : ℕ, m ∣ n ∧ m < n ∧
    (∀ a b, v (Z.x a - Z.x b) < values8 a ↔ ∃ k : ℕ, b = a + (k * m : ℕ)) ∧
    (∀ a b, a ≠ b → v (Z.x a - Z.x b) < values8 a → v (Z.x a - Z.x b) = Z.minCyclePointDistance v a) ∧
    ∀ a, v (Z.convolveMatrix - 1) ≤ (Z.minCyclePointDistance v a / values8 a) ^ (n / m)

def Dual : Prop := ∀ (L ι : Type) [Field L] [IsAlgClosed L] [Fintype ι] [Nonempty ι] (v : AbsoluteValue L ℝ)
  (B r : ι → L) (κ : ℝ), NonarchimedeanTrivialOnNaturals v → Injective B → ∑ p, r p = 0 → 0 ≤ κ →
    (HasWeightedPartialFractionBound v B r κ ↔ ∀ β, IsNonexpandingOnPoints v B β → v (∑ p, r p * β p) ≤ κ)

def ResidueNormAttainment : Prop := ForAllNontriviallyValuedCycles fun L _ _ n _ Z v => ∀ r : ZMod n → L, ∑ a, r a = 0 → r ≠ 0 →
  ∃ M, 0 < M ∧ HasWeightedPartialFractionBound v Z.x r M ∧ ∃ a s, Z.Top v r M a s

def TopRadiusProperties : Prop := ForAllNontriviallyValuedCycles fun L _ _ n _ Z v => ∀ (r : ZMod n → L) (M : ℝ) (a : ZMod n), 0 < M → HasWeightedPartialFractionBound v Z.x r M →
  (∀ s < Z.minCyclePointDistance v a, ¬ Z.Top v r M a s) ∧
  (∀ t : L, t ≠ 0 → ¬ Z.Top v r M a (v t) → ∀ᶠ s in 𝓝 (v t), ¬ Z.Top v r M a s) ∧
  ∀ s (T : Finset L), Z.Top v r M a s → ∃ z, v (z - Z.x a) = s ∧ distanceToPoles v Z.x z = s ∧
    v (partialFractionSum Z.x r z) * s ^ 2 = M ∧ ∀ y ∈ T, s ≤ v (z - y)

def PushforwardIdentities : Prop := ForAllNontriviallyValuedCycles fun L _ e n _ Z _ => ∀ r : ZMod n → L, ∑ p, Z.push r p = 0 ∧
  (∀ w, (∀ p, w ≠ Z.B p) → partialFractionSum Z.B (Z.push r) w =
    ((Z.f - C w).roots.map fun z => partialFractionSum Z.x r z / (derivative Z.f).eval z ^ 2).sum) ∧
  ∀ g β, Z.IsCycleDeformation g β → g.degree < e → ∑ p, Z.residuePushDefect r p * Z.ext g β p = 0

def Lift : Prop := ForAllNontriviallyValuedCycles fun _ _ _ _ _ Z v => ∀ z, (∀ p, Z.f.eval z ≠ Z.B p) →
  distanceToPoles v Z.B (Z.f.eval z) ≤ v ((derivative Z.f).eval z) * distanceToPoles v Z.x z ∧
  (distanceToPoles v Z.B (Z.f.eval z) = v ((derivative Z.f).eval z) * distanceToPoles v Z.x z →
    Z.imported_height_final_tail v z (distanceToPoles v Z.x z) = distanceToPoles v Z.B (Z.f.eval z))

def TopRadiusPreimage : Prop := ForAllNontriviallyValuedCycles fun _ _ _ _ _ Z v => ∀ r M a s', Z.StrictPushforwardBound v r M → Z.Top v r M a s' →
  ∃ b s, Z.Top v r M b s ∧ Z.imported_height_final_tail v (Z.x b) s = s' ∧ v (Z.x (b + 1) - Z.x a) ≤ s'
def NoMaximumAtInvariantRadius : Prop := ForAllNontriviallyValuedCycles fun _ _ _ _ _ Z v => ∀ r M values8, Z.StrictPushforwardBound v r M → Z.ImportedChain v values8 → ∀ a, ¬ Z.Top v r M a (values8 a)
def NoTopBelowRadius : Prop := ForAllNontriviallyValuedCycles fun _ _ _ _ _ Z v => ∀ r M values8, Z.StrictPushforwardBound v r M → Z.ImportedChain v values8 →
  (∀ a, ¬ Z.Top v r M a (values8 a)) → ∀ a s, s < values8 a → ¬ Z.Top v r M a s
def ResidueBoundOfPushDefect : Prop := ForAllNontriviallyValuedCycles fun _ _ _ _ _ Z v => ∀ r κ, ∑ a, r a = 0 → 0 ≤ κ → HasWeightedPartialFractionBound v Z.B (Z.residuePushDefect r) κ →
  HasWeightedPartialFractionBound v Z.x r κ

def BlockDeterminantComparison : Prop := ∀ (L μ ν : Type) [Field L] [Fintype μ] [Fintype ν] (v : AbsoluteValue L ℝ)
  (A : Matrix μ μ L) (A' : Matrix μ ν L) (Y : Matrix μ ν L) (Y' : Matrix ν ν L), IsNonarchimedean v →
  (∀ (y : μ → L) (κ : ℝ), 0 ≤ κ → (∀ j, v (Matrix.vecMul y A j) ≤ κ) → (∀ j, v (Matrix.vecMul y A' j) ≤ κ) →
    ∀ i, v (y i) ≤ κ) → A * Y + A' * Y' = 0 → (∀ i j, v (Y i j) ≤ 1) → (∀ i j, v (Y' i j) ≤ 1) →
  ∀ (P : Matrix ν μ L) (P' : Matrix ν ν L), v (P * Y + P' * Y').det ≤ v (Matrix.fromBlocks A A' P P').det

def CriticalEvaluationDetBound : Prop := ForAllNontriviallyValuedCycles fun L _ e n _ Z v => ∀ (g : Fin e → L[X]) (β : Fin e → ZMod n → L),
  (∀ i, Z.IsCycleDeformation (g i) (β i) ∧ (g i).degree < e ∧ IsNonexpandingOnPoints v Z.B (Z.ext (g i) (β i))) →
  v (Matrix.of fun i j => (g i).eval (Z.c j)).det * v Z.convolveMatrix ≤ v (Z.convolveMatrix - 1) * ∏ j, Z.criticalValueSeparation v j

def AugmentedCoeffDetBound : Prop := ForAllNontriviallyValuedCycles fun L _ e n _ Z v => ∀ (g : Fin e → L[X]) (β : Fin e → ZMod n → L),
  (∀ i, Z.IsCycleDeformation (g i) (β i) ∧ v ((g i).coeff (e + 1)) ≤ v Z.f.leadingCoeff ∧ IsNonexpandingOnPoints v Z.B (Z.ext (g i) (β i))) →
  v (augmentedCoeffDet Z.f g) ≤ v (Z.convolveMatrix - 1) * Z.bound v

def IntegralDeformationBound : Prop := ∀ (L : Type) [Field L] [CharZero L] (e n : ℕ) [NeZero n] (Z : PolynomialCycle L e n) (v : AbsoluteValue L ℝ)
  (g : Fin e → L[X]) (β : Fin e → ZMod n → L), NonarchimedeanTrivialOnNaturals v → Z.HasGoodReduction5 v →
  (∀ i, Z.IsCycleDeformation (g i) (β i) ∧ (∀ k, v ((g i).coeff k) ≤ 1) ∧ ∀ a, v (β i a) ≤ 1) → v (augmentedCoeffDet Z.f g) ≤ v (Z.convolveMatrix - 1)

def Count2 : Prop := ∀ u w : Multiset ℝ, u.card = w.card → (∀ y ∈ u, 0 < y) → (∀ y ∈ w, 0 < y) →
  (∀ τ, (w.filter (· ≤ τ)).card ≤ (u.filter (· ≤ τ)).card) → u.prod ≤ w.prod ∧ (u.prod = w.prod → u = w)

def WeightedVandermondeBound : Prop := ForAllNontriviallyValuedCycles fun _ _ e n _ Z v => ∀ p ∈ admissiblePairs e n,
  Z.bound v * v (Z.differenceProduct2 p.2) * Z.pairExpansionProduct v p ≤ 1 ∧ (Z.bound v * v (Z.differenceProduct2 p.2) * Z.pairExpansionProduct v p = 1 → Z.HasBalancedDiskCounts v p.2)

def SizeOrResidueCycle : Prop := ForAllNontriviallyValuedCycles fun _ _ e n _ Z v => ∀ q W, Z.WeightedCycleHypotheses v q W → ∀ p ∈ admissiblePairs e n,
  Z.size v W p ≤ q ∨ ∃ m : ℕ, Z.IsResidueCycleWithMultiplierBound v q m ∧ ∀ a ∈ p.2, a + m ∉ p.2

def WeightedThetaBounds : Prop := ForAllNontriviallyValuedCycles fun _ _ e n _ Z v => ∀ q W S, Z.WeightedCycleHypotheses v q W → IsAdmissibleSubset e n S →
  W ^ n * v (Z.theta8 S) ≤ q ^ n ∧ (∀ m, Z.IsResidueCycleWithMultiplierBound v q m → W ^ n * v (Z.theta8 S) ≤ q ^ (n + 1)) ∧
  ∀ k, W ^ n * v (Z.theta8 S) * v (Z.x k) ≤ 1

def SmallPairOfLargeOrbitPoint : Prop := ForAllNontriviallyValuedCycles fun _ _ e n _ Z v => ∀ q W k, Z.WeightedCycleHypotheses v q W → 1 < v (Z.x k) →
  ∃ p ∈ admissiblePairs e n, Z.size v W p ≤ q ^ 2

def Regular2 : Prop := ForAllNontriviallyValuedCycles fun _ _ e n _ Z v => ∀ q W S k, Z.WeightedCycleHypotheses v q W → IsAdmissibleSubset e n S →
  (W ^ pairExponent e n * v (Z.weightedThetaProduct S)) ^ (pairExponent e n + 1) * max 1 (v (Z.x k)) ≤ q ^ (pairExponent e n * (pairExponent e n + 1))

def AdmissibleOrbitSubsetExistence : Prop := ∀ (e n : ℕ) [NeZero n], 2 ≤ e → e + 3 ≤ n → ∃ S, IsAdmissibleSubset e n S

end ArithmeticCore.DiscreteRankOneValuation
