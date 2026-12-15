/- Reading edition
Defines weighted heights and volumes over number fields and formulates reductions from
small vector bounds to independent families and weighted minor inequalities.
-/

module
public import P.Arithmetic.U.UltraproductWeightedSpanAndRigidityPart2
public import P.Arithmetic.U.UniformPreperiodicPointBounds

@[expose] public section

noncomputable section
namespace ArithmeticCore.UltraproductHeights
open Module Real NumberField Matrix StatementData
variable {K K' : Type} [Field K] [NumberField K] [Field K'] [NumberField K'] {n : ℕ}

def size (v : InfinitePlace K ⊕ FinitePlace K) (a : K) : ℝ := v.elim (fun v => v a ^ v.mult) fun w => w a

structure AdelicWeightedBasis (K : Type) [Field K] [NumberField K] (n : ℕ) where
  A : InfinitePlace K ⊕ FinitePlace K → Matrix (Fin n) (Fin n) K
  y : InfinitePlace K ⊕ FinitePlace K → Fin n → ℝ
  det_ne_zero2 : ∀ v, (A v).det ≠ 0
  finite : {v | A v ≠ 1 ∨ y v ≠ 0}.Finite

namespace AdelicWeightedBasis
variable (g : AdelicWeightedBasis K n)
def height2 (x : Fin n → K) : ℝ := (∑ᶠ v, log (⨆ j, size v ((g.A v *ᵥ x) j) * exp (g.y v j))) / finrank ℚ K
def volume3 : ℝ := (∑ᶠ v, (log (size v (g.A v).det) + ∑ j, g.y v j)) / finrank ℚ K
def mass2 : ℝ := (∑ᶠ (w : FinitePlace K) (_ : g.y (.inr w) ≠ 0), log (Ideal.absNorm w.maximalIdeal.asIdeal)) / finrank ℚ K
def Bounded2 (κ : ℝ) : Prop :=
  (∑ᶠ v, (log (⨆ p : Fin n × Fin n, max 1 (max (size v (g.A v p.1 p.2)) (size v ((g.A v)⁻¹ p.1 p.2)))) +
    ∑ j, |g.y v j|)) / finrank ℚ K ≤ κ ∧ g.mass2 ≤ κ ∧ IntermediateField.adjoin ℚ {a : K | ht a ≤ κ} = ⊤
def Over (g' : AdelicWeightedBasis K' n) (ι : K →+* K') : Prop := ∀ v', ∃ (v : InfinitePlace K ⊕ FinitePlace K) (e : ℕ),
  (∀ a, size v' (ι a) = size v a ^ e) ∧ g'.A v' = (g.A v).map ι ∧ g'.y v' = e • g.y v
def Dual (g' : AdelicWeightedBasis K n) : Prop := ∀ v, g'.A v = (g.A v)⁻¹ᵀ ∧ g'.y v = -g.y v
def HasSmallIndependentFamily (r T : ℕ) (κ b : ℝ) : Prop := ∃ (K' : Type) (_ : Field K') (_ : NumberField K') (ι : K →+* K')
  (g' : AdelicWeightedBasis K' n) (x : Fin r → Fin n → K'), finrank ℚ K' ≤ T ∧ g.Over g' ι ∧ g'.Bounded2 κ ∧
    LinearIndependent K' x ∧ (∀ a j, ht (x a j) ≤ κ) ∧ ∑ a, g'.height2 (x a) ≤ b
end AdelicWeightedBasis

def SmallVectorDiscriminantBound : Prop := ∀ n, 0 < n → ∀ (K : Type) [Field K] [NumberField K] (g : AdelicWeightedBasis K n),
  ∃ x ≠ 0, g.height2 x ≤ g.volume3 / n + g.mass2 + log |(discr K : ℝ)| + 2
def BaseChangeProperties : Prop := ∀ (n : ℕ) (K K' : Type) [Field K] [NumberField K] [Field K'] [NumberField K']
  (ι : K →+* K') (g : AdelicWeightedBasis K n), (∃ g', g.Over g' ι) ∧ ∀ g', g.Over g' ι → g'.volume3 = g.volume3 ∧
    (∀ x, x ≠ 0 → g'.height2 (ι ∘ x) = g.height2 x) ∧
    ∀ κ, g.Bounded2 κ → IntermediateField.adjoin ℚ {a : K' | ht a ≤ κ} = ⊤ → g'.Bounded2 κ
def HeightVolumeDualityProperties : Prop := ∀ (n : ℕ) (K : Type) [Field K] [NumberField K] (g : AdelicWeightedBasis K n),
  (∀ x (c : K), x ≠ 0 → c ≠ 0 → g.height2 (c • x) = g.height2 x) ∧
  (∀ κ x, g.Bounded2 κ → x ≠ 0 → |g.height2 x - Height.logHeight x / finrank ℚ K| ≤ κ + n) ∧
  (∀ x : Fin n → Fin n → K, LinearIndependent K x → g.volume3 ≤ ∑ a, g.height2 (x a) + n ^ 2) ∧
  ∃ g', g.Dual g' ∧ g'.volume3 = -g.volume3 ∧ ∀ κ, g.Bounded2 κ → g'.Bounded2 κ
def HyperplaneRestrictionReduction : Prop := ∀ n, ∃ C : ℝ, ∀ (K : Type) [Field K] [NumberField K] (g g' : AdelicWeightedBasis K (n + 1))
  (l : Fin (n + 1) → K) (κ : ℝ), 1 ≤ κ → g.Dual g' → l ≠ 0 → g.Bounded2 κ → (∀ j, ht (l j) ≤ κ) →
    ∃ e : AdelicWeightedBasis K n, e.Bounded2 (C * κ) ∧ e.volume3 = g.volume3 + g'.height2 l ∧
      ∀ T κ' b, κ ≤ κ' → e.HasSmallIndependentFamily 1 T κ' b → g.HasSmallIndependentFamily 1 T (C * κ') (b + C)
def AsymptoticSmallVector (n : ℕ) : Prop := ∀ δ > (0 : ℝ), ∀ (C : ℝ) (d : ℕ), ∃ (T : ℕ) (C' J₀ : ℝ), ∀ J ≥ J₀,
  ∀ (K : Type) [Field K] [NumberField K] (g : AdelicWeightedBasis K n), finrank ℚ K ≤ d → g.Bounded2 (C * J) →
    g.HasSmallIndependentFamily 1 T (C' * J) (g.volume3 / n + δ * J)
def BasisHeightReduction : Prop := ∀ n, 0 < n → ∃ C : ℝ, ∀ (K : Type) [Field K] [NumberField K] (g : AdelicWeightedBasis K n)
  (x : Fin n → Fin n → K) (κ : ℝ), 1 ≤ κ → g.Bounded2 κ → LinearIndependent K x → (∀ a j, ht (x a j) ≤ κ) →
    ∃ e : AdelicWeightedBasis K n, e.Bounded2 (C * κ) ∧ e.volume3 = g.volume3 - ∑ a, g.height2 (x a) ∧
      ∀ T κ' b, κ ≤ κ' → e.HasSmallIndependentFamily 1 T κ' b → g.HasSmallIndependentFamily n T κ' (∑ a, g.height2 (x a) + b + C)
def AsymptoticSmallBasis : Prop := ∀ n, ∀ δ > (0 : ℝ), ∀ (C : ℝ) (d : ℕ), ∃ (T : ℕ) (C' J₀ : ℝ), ∀ J ≥ J₀,
  ∀ (K : Type) [Field K] [NumberField K] (g : AdelicWeightedBasis K n), finrank ℚ K ≤ d → g.Bounded2 (C * J) →
    g.HasSmallIndependentFamily n T (C' * J) (g.volume3 + δ * J)
def weightedMinorHeight {r t : ℕ} (y : InfinitePlace K ⊕ FinitePlace K → Fin t → ℝ) (B : Fin r → Fin t → K) : ℝ :=
  (∑ᶠ v, log (⨆ s : Fin r ↪ Fin t, size v (Matrix.of fun a e => B a (s e)).det * exp (-∑ e, y v (s e)))) / finrank ℚ K
def WeightedMinorSubmodularity : Prop := ∀ t, ∃ C : ℝ, ∀ (K : Type) [Field K] [NumberField K]
  (y : InfinitePlace K ⊕ FinitePlace K → Fin t → ℝ), (Function.support y).Finite → ∀ (a b c : ℕ)
  (P : Fin a → Fin t → K) (Q : Fin b → Fin t → K) (R : Fin c → Fin t → K),
    LinearIndependent K (Fin.append (Fin.append P Q) R) →
    weightedMinorHeight y (Fin.append (Fin.append P Q) R) + weightedMinorHeight y P ≤
      weightedMinorHeight y (Fin.append P Q) + weightedMinorHeight y (Fin.append P R) + C

def RankTwoSmallVectorReduction : Prop := SmallVectorDiscriminantBound → BaseChangeProperties → HeightVolumeDualityProperties → PreperiodicPoints.DiscriminantBoundOfGeneratorHeights → AsymptoticSmallVector 2
def SmallVectorDimensionReduction : Prop := BaseChangeProperties → HeightVolumeDualityProperties → HyperplaneRestrictionReduction → AsymptoticSmallVector 2 → ∀ n, 0 < n → AsymptoticSmallVector n
def SmallBasisFromSmallVectors : Prop := BaseChangeProperties → HeightVolumeDualityProperties → BasisHeightReduction → (∀ n, 0 < n → AsymptoticSmallVector n) → AsymptoticSmallBasis
def WeightedSpanBoundFromHeightProperties : Prop := BaseChangeProperties → HeightVolumeDualityProperties → AsymptoticSmallBasis → WeightedMinorSubmodularity → WeightedSpanBoundFromPolynomialEstimates

end ArithmeticCore.UltraproductHeights
