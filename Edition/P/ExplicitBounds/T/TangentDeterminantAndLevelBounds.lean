/- Reading edition
Defines local determinant bounds for rational tangent matrices and formulates explicit
small relation criteria and number field estimates involving formal arcs. Warning: `Small2` and `logarithmicRadical2` are shared names. The numeral is not part of the mathematics.
-/

import P.ExplicitBounds.W.WeightedWittPerturbationAndAuxiliaryBounds
import P.ExplicitBounds.H.HeightBoundAssemblyFramework

section

open scoped BigOperators
noncomputable section
namespace ArithBounds.ProjectiveEstimates.LevelBounds
open MvPolynomial NumberField

def PadicIntegralRow {ι : Type} (q : ℕ) (x v : ι → ℚ) : Prop :=
  ∃ c : ℚ, 0 ≤ padicValRat q (q * c) ∧ ∀ l, 0 ≤ padicValRat q (v l / x l - c * padicValRat q (x l))

def DeterminantValuationBound {σ ι : Type} [Fintype σ] [DecidableEq σ] (x : ι → ℚ) (V : Matrix σ ι ℚ)
    (G : ℝ) : Prop :=
  ∃ (S : Finset Nat.Primes) (o : Nat.Primes → ℝ) (o' : ℝ), (∀ q ∉ S, o q = 0) ∧
    G ≤ ∑ q ∈ S, o q * Real.log (q : ℕ) + o' ∧ ∀ C : Matrix σ σ ℚ, C.det ≠ 0 →
      (∀ q : Nat.Primes, (∀ a, PadicIntegralRow q x ((C * V) a)) → o q ≤ padicValRat q C.det) ∧
      ((∀ a l, |(C * V) a l / x l| ≤ 1) → o' ≤ -Real.log |(C.det : ℝ)|)

def TangentKernelBasis {s r : ℕ} (ρ : Fin r → MvPolynomial (Fin s ⊕ Fin r) ℤ) (x : Fin s ⊕ Fin r → ℚ)
    (V : Matrix (Fin s) (Fin s ⊕ Fin r) ℚ) : Prop :=
  (∀ a b, V a (.inl b) = if a = b then 1 else 0) ∧ ∀ a i, ∑ l, aeval x (pderiv l (ρ i)) * V a l = 0

def TangentHeightBoundAtLevel (K k g κ m T : ℕ) : Prop :=
  ∀ (s r X : ℕ) (ρ : Fin r → MvPolynomial (Fin s ⊕ Fin r) ℤ) (x : Fin s ⊕ Fin r → ℚ)
      (V : Matrix (Fin s) (Fin s ⊕ Fin r) ℚ)
    (J : ℝ), 0 < s → 0 < r → s + r ≤ K → 2 ≤ X → (∀ i, Construction6.Small2 X g (ρ i) ∧ aeval x (ρ i) =
        0) →
    aeval x (ProjectiveEstimates.OrderedLevels.dependentJacobianDet ρ) ≠ 0 → (∀ l, x l ≠ 0) → TangentKernelBasis ρ x V →
        T * Real.log X ≤ J →
    ∑ l, Height.logHeight₁ (x l) ≤ K * J → DeterminantValuationBound x V (J / k) → Construction6.hasSmallHeightRelation κ m
        J fun i => x (.inl i)

def levelExponent3 (K k L : ℕ) : ℕ := 10 ^ 12 * (K + 1) ^ 3 * k * (L + 1)

def LevelBoundsAllLevels : Prop := ∀ K k L m : ℕ, 0 < k → k ≤ 2 ^ L →
  TangentHeightBoundAtLevel K k (2 ^ 2 ^ L) (2 ^ 2 ^ levelExponent3 K k L) m ((m + 2) ^ 2 ^ 2 ^ levelExponent3 K k L)

def FormalArcsThroughPoint {σ ι : Type} [Fintype σ] {d : ℕ} (ξ : ι → MvPolynomial (Fin d) ℤ) (a : Fin d → ℚ)
    (v : Matrix σ (Fin d) ℚ) :
    Prop :=
  ∀ c : σ → ℚ, ∃ γ : Fin d → PowerSeries ℚ, (∀ l, PowerSeries.coeff 0 (γ l) = a l ∧
    PowerSeries.coeff 1 (γ l) = ∑ b, c b * v b l) ∧ ∀ i, aeval a (ξ i) = 0 → aeval γ (ξ i) = 0

def factorialSixthPowerBound (d : ℕ) : ℕ := (d + 3).factorial ^ 6

def LevelPolynomials : Prop := ∀ d : ℕ, ∃ (N : ℕ) (ξ : Fin N → MvPolynomial (Fin d) ℤ), N ≤ factorialSixthPowerBound d ∧
  (∀ i, Construction6.Small2 2 (factorialSixthPowerBound d) (ξ i)) ∧ ∀ (F : Type) [Field F] [NumberField F] (x₀ : F) (s
      : ℕ)
    (v : Matrix (Fin s) (Fin d) ℚ), Module.finrank ℚ F = d → x₀ ≠ 0 → x₀ ≠ 1 →
        LinearIndependent ℚ v.row →
    FormalArcsThroughPoint ξ (Construction6.charpolyCoefficients d x₀) v →
    DeterminantValuationBound
        (fun i : {i // aeval (Construction6.charpolyCoefficients d x₀) (ξ i) ≠ 0} =>
            aeval (Construction6.charpolyCoefficients d x₀) (ξ i))
      (Matrix.of fun b i => ∑ l, aeval (Construction6.charpolyCoefficients d x₀) (pderiv l (ξ i)) * v b l)
      (s * (StatementData.ht x₀ - StatementData.logarithmicRadical2 x₀ - Real.log |(discr F : ℝ)| / d) - factorialSixthPowerBound d)

end ArithBounds.ProjectiveEstimates.LevelBounds
