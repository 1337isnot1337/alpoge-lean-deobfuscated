/- Reading edition
Defines ℓ-adic log-sum-exp padicDecompositionCost, normalized asymptoticValuation over
tensorPow n T, and diagonalStabilizedCost using nonzero integral diagonal products.
-/

module

public import P.Auxiliary.W.WeightedTypeFunctionalCalculus

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace AuxiliaryTheory.PlanarValuation
variable {V P : Type} {X Y : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]

def PadicTensorBound (ℓ : ℕ) (m : ℤ) (T : (∀ v, X v) → ℚ) : Prop := ∀ x, padicNorm ℓ (T x) ≤ (ℓ : ℚ) ^ (-m)

def padicDecompositionCost (F : TensorValuation P) (ℓ : ℕ) (G : ℝ) (T : (∀ v, X v) → ℚ) (y : V → P) : ℝ :=
  sInf {r | ∃ (J : ℕ) (t : Fin J → (∀ v, X v) → ℚ) (m : Fin J → ℤ), (∀ j, t j ≠ 0 ∧ PadicTensorBound ℓ (m j) (t j)) ∧
    T = ∑ j, t j ∧ r = G * Real.log (∑ j, Real.exp ((F.val (mkLabeled (t j) y) - m j) / G))}

def asymptoticValuation (F : TensorValuation P) (ℓ : ℕ) (G : ℝ) (T : (∀ v, X v) → ℚ) (y : V → P) : ℝ :=
  sInf {r | ∃ n : ℕ, 0 < n ∧ r = padicDecompositionCost F ℓ G (tensorPow n T) y / n}

structure DiagonalProductData (V : Type) where
  m : ℕ
  S : Fin m → Finset V
  n : Fin m → ℕ

def DiagonalProductData.toTensor2 (z : DiagonalProductData V) : (V → ∀ i, Fin (z.n i + 1)) → ℚ :=
  bigTensor (X := fun i _ => Fin (z.n i + 1)) fun i => diagonalIndicator (z.S i)

def diagonalStabilizedCost (F : TensorValuation P) (ℓ : ℕ) (G : ℝ) (T : (∀ v, X v) → ℚ) (y : V → P) : ℝ :=
  sInf {r | ∃ z : DiagonalProductData V, r = asymptoticValuation F ℓ G (tensor2 T z.toTensor2) y - F.val (mkLabeled z.toTensor2 y)}

def DiagonalValuationLowerBound (F : TensorValuation P) (ℓ : ℕ) (G : ℝ) (y : V → P) : Prop := ∀ z : DiagonalProductData V,
    F.val (mkLabeled z.toTensor2 y) ≤ asymptoticValuation F ℓ G z.toTensor2 y

theorem DiagonalProductData.diagonal_product_ne_zero (z : DiagonalProductData V) : z.toTensor2 ≠ 0 :=
    bigTensor_ne_zero fun _ => diagonal_ne_zero _
theorem DiagonalProductData.diagonal_product_integral (z : DiagonalProductData V) : Integral z.toTensor2 :=
    Integral.bigTensor fun _ => integral_diagonal _

end AuxiliaryTheory.PlanarValuation
