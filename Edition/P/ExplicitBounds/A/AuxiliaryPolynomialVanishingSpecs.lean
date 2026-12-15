/- Reading edition
Defines matrix action and twist families of Witt polynomials and the vanishing-order
submodule, and states auxiliary polynomial existence plus stability of vanishing order and
lower weight under derivatives.
-/

import P.Arithmetic.A.ArithmeticConstraintAndVanishingData
section

noncomputable section
namespace ArithBounds.SubspaceTheorem2
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial

section
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K]

def matrixActionFamily (m N : ℕ) (matrix2 : Matrix (Fin N) (Fin N) (WittVector p K)) :
    CoordinateFamily p (Fin N) (CoordPolynomial K fun _ : Fin N => m + 1) :=
  fun i => ∑ j, WittVector.map (C : K →+* CoordPolynomial K fun _ : Fin N => m + 1) (matrix2 i j) * wittVariables p (fun _ :
      Fin N => m + 1) K j

def twistFamily (m N : ℕ) (e : Fin N → ℕ) : CoordinateFamily p (Fin N) (CoordPolynomial K fun _ : Fin (N + 1) => m + 1) :=
  fun i => wittVariables p (fun _ : Fin (N + 1) => m + 1) K 0 ^ e i * wittVariables p (fun _ : Fin (N + 1) => m +
      1) K i.succ

def vanishingOrderSubmodule (m N : ℕ) (s : ℝ) : Submodule K (CoordPolynomial K fun _ : Fin (N + 1) => m + 1) :=
  restrictSupport K {a | s ≤ (a ⟨(0, 0), Nat.succ_pos m⟩ : ℝ) / (p : ℝ) ^ m}
end

def AuxiliaryPolynomialExists : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (N q r₁ b c' l m T : ℕ)
    (matrix2 : Fin q → Matrix (Fin N) (Fin N) (WittVector p K)),
    1 ≤ N → r₁ < p → 8 * (q + 1) * N ≤ 2 ^ b → 8 * (q + 1) * N * 2 ^ N * 2 ^ ((b + 1) *
        N) ≤ 2 ^ c' →
    m = 4 ^ ((l + 3 + b + 1) / 2) - 1 → (m + 1) * (m + 2) ≤ T →
    ∃ (P₀ : CoordPolynomial K fun _ : Fin N => m + 1) (γ : ℝ), P₀ ≠ 0 ∧ P₀ ∈ exactWeight p (fun _ : Fin N => m +
        1) K 1 γ ∧
      γ ≤ N * (l + 3 + (b + 1 + 2 * c')) * T ∧
      (∀ f i, ev K (fun _ : Fin N => m + 1) (matrixActionFamily p K m N (matrix2 f)) P₀ ∈
        weightAtLeast p (fun _ : Fin N => m + 1) K (indicatorWeight2 {i}) ((l + 3) * T)) ∧
      ∀ f (e : Fin N → ℕ), e ≠ 0 → (∀ i, e i ≤ r₁) →
        ev K (fun _ : Fin N => m + 1) (twistFamily p K m N e) (ev K (fun _ : Fin N => m + 1) (matrixActionFamily
            p K m N (matrix2 f)) P₀) ∈
          vanishingOrderSubmodule p K m N ((((l + 1) * (∑ i, e i : ℕ) : ℝ) - l - 3 - (b + 1 + 2 * c')) * T)

def DerivativePreservesVanishing : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (N r₁ m c : ℕ) (matrix2 : Matrix (Fin N)
      (Fin N) (WittVector p K))
    (e : Fin N → ℕ) (P : CoordPolynomial K fun _ : Fin N => m + 1) (σ : ℝ), matrix2.det.coeff 0 ≠ 0 → (∀ i, e i ≤ r₁) →
    ev K (fun _ : Fin N => m + 1) (twistFamily p K m N e) (ev K (fun _ : Fin N => m + 1) (matrixActionFamily p K
        m N matrix2) P) ∈
      vanishingOrderSubmodule p K m N σ →
    ∀ I : WittMultiIndex fun _ : Fin N => m + 1, indexWeight p 1 I ≤ c →
      ev K (fun _ : Fin N => m + 1) (twistFamily p K m N e)
          (ev K (fun _ : Fin N => m + 1) (matrixActionFamily p K m N matrix2) (D p K I P)) ∈
        vanishingOrderSubmodule p K m N (σ - (m + 1) * (r₁ + 1) * c)

def DerivativePreservesLowerWeight : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (N m : ℕ) (matrix2 : Matrix (Fin N) (Fin N)
      (WittVector p K))
    (P : CoordPolynomial K fun _ : Fin N => m + 1) (δ c : ℝ), matrix2.det.coeff 0 ≠ 0 →
    (∀ j, ev K (fun _ : Fin N => m + 1) (matrixActionFamily p K m N matrix2) P ∈ weightAtLeast p (fun _ : Fin N => m + 1) K
        (indicatorWeight2 {j}) δ) →
    ∀ I : WittMultiIndex fun _ : Fin N => m + 1, indexWeight p 1 I ≤ c → ∀ j,
      ev K (fun _ : Fin N => m + 1) (matrixActionFamily p K m N matrix2) (D p K I P) ∈
        weightAtLeast p (fun _ : Fin N => m + 1) K (indicatorWeight2 {j}) (δ - c)

end ArithBounds.SubspaceTheorem2
