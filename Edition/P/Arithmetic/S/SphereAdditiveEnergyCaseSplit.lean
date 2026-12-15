/- Reading edition
Defines orthogonal pair counts and sphere additive energy bounds, then states
orthogonality of equal sums, quadruple sum monotonicity, and case-wise energy estimates
from pair counts.
-/

module
public import P.Arithmetic.S.SphereLatticePointQuadrupleSums

@[expose] public section

noncomputable section
namespace ArithmeticCore.IntegralPointCounting2.HasFourVertexRepresentation

def orthogonalPairCountBound (C : ℝ → ℝ) : Prop := ∀ ε > (0 : ℝ), ∀ (B : ℕ) (e z : Fin 4 → ℤ), 1 ≤ B → content2 e = 1 →
  normSq4 e ≤ B → normSq4 z ≤ B →
    ({y : Fin 4 → ℤ | y ≠ 0 ∧ z - y ≠ 0 ∧ e ⬝ᵥ y = 0 ∧ e ⬝ᵥ (z - y) = 0 ∧ y ⬝ᵥ (z - y) = 0 ∧
      normSq4 (primitivePart y) ≤ normSq4 e ∧ normSq4 (primitivePart (z - y)) ≤ normSq4 e}.ncard : ℝ) ≤
      C ε * (B : ℝ) ^ ε

def sphereEnergyBound (K : ℝ → ℝ) : Prop := ∀ ε > (0 : ℝ), ∀ (n : ℕ) (a : (Fin 4 → ℤ) → ℂ), 1 ≤ n →
  sphereAdditiveEnergy 4 n a ≤ K ε * (n : ℝ) ^ ε * sphereL2NormSq 4 n a ^ 2

def equalSum_orthogonality : Prop := ∀ (d : ℕ) (m : ℤ) (x₁ x₂ x₃ x₄ : Fin d → ℤ), normSq4 x₁ = m → normSq4 x₂ = m →
  normSq4 x₃ = m → normSq4 x₄ = m → x₁ + x₂ = x₃ + x₄ →
    (x₁ + x₂) ⬝ᵥ (x₁ - x₃) = 0 ∧ (x₁ + x₂) ⬝ᵥ (x₁ - x₄) = 0 ∧ (x₁ - x₃) ⬝ᵥ (x₁ - x₄) = 0

def PrimitivePartFacts : Prop := ∀ (d : ℕ) (x y : Fin d → ℤ),
  0 ≤ content2 x ∧ (∀ i, content2 x ∣ x i) ∧ (x ≠ 0 → 0 < content2 x ∧ content2 (primitivePart x) = 1) ∧
    x = content2 x • primitivePart x ∧ normSq4 (primitivePart (-x)) = normSq4 (primitivePart x) ∧
    (x ⬝ᵥ y = 0 ↔ primitivePart x ⬝ᵥ y = 0 ∨ x = 0) ∧ normSq4 (primitivePart x) ≤ normSq4 x

def QuadrupleSumBoundOfFiberBounds : Prop := ∀ (d n : ℕ) (R : (Fin d → ℤ) → (Fin d → ℤ) → (Fin d → ℤ) → (Fin d → ℤ) → Prop) (K : ℝ)
  (a : (Fin d → ℤ) → ℂ),
  (∀ p ∈ spherePoints d n, ∀ q ∈ spherePoints d n, ({project2 : (Fin d → ℤ) × (Fin d → ℤ) |
    project2.1 ∈ spherePoints d n ∧ project2.2 ∈ spherePoints d n ∧ R p q project2.1 project2.2}.ncard : ℝ) ≤ K) →
  (∀ r ∈ spherePoints d n, ∀ s ∈ spherePoints d n, ({hpq2 : (Fin d → ℤ) × (Fin d → ℤ) |
    hpq2.1 ∈ spherePoints d n ∧ hpq2.2 ∈ spherePoints d n ∧ R hpq2.1 hpq2.2 r s}.ncard : ℝ) ≤ K) →
  quadrupleSum d n R a ≤ K * sphereL2NormSq d n a ^ 2

def quadrupleSumMonotoneFacts : Prop := ∀ (d n : ℕ) (R S : (Fin d → ℤ) → (Fin d → ℤ) → (Fin d → ℤ) → (Fin d → ℤ) → Prop)
  (a : (Fin d → ℤ) → ℂ),
  ((∀ x₁ x₂ x₃ x₄, R x₁ x₂ x₃ x₄ → S x₁ x₂ x₃ x₄) → quadrupleSum d n R a ≤ quadrupleSum d n S a) ∧
  quadrupleSum d n (fun x₁ x₂ x₃ x₄ => R x₁ x₂ x₃ x₄ ∨ S x₁ x₂ x₃ x₄) a ≤ quadrupleSum d n R a + quadrupleSum d n S a ∧
  quadrupleSum d n (fun x₁ x₂ x₃ x₄ => R x₁ x₃ x₂ x₄) a = quadrupleSum d n R a

def DegenerateEnergyBound : Prop := ∀ (d n : ℕ) (a : (Fin d → ℤ) → ℂ),
  quadrupleSum d n (fun x₁ x₂ x₃ x₄ => x₁ + x₂ = x₃ + x₄ ∧ (x₁ + x₂ = 0 ∨ x₁ = x₃ ∨ x₁ = x₄)) a ≤
    3 * sphereL2NormSq d n a ^ 2

def DegenerateOrPrimitiveDominance : Prop := ∀ (d : ℕ) (x₁ x₂ x₃ x₄ : Fin d → ℤ), x₁ + x₂ = x₃ + x₄ →
  (x₁ + x₂ = 0 ∨ x₁ = x₃ ∨ x₁ = x₄) ∨ dominatesPrimitive (x₁ + x₂) (x₁ - x₃) (x₁ - x₄) ∨
    dominatesPrimitive (x₁ - x₃) (x₁ + x₂) (x₁ - x₄) ∨ dominatesPrimitive (x₁ - x₄) (x₁ + x₂) (x₁ - x₃)

def SumLeadEnergyBound : Prop := ∀ C : ℝ → ℝ, orthogonalPairCountBound C → ∀ ε > (0 : ℝ), ∀ (n : ℕ) (a : (Fin 4 → ℤ) → ℂ), 1 ≤ n →
  quadrupleSum 4 n (fun x₁ x₂ x₃ x₄ => x₁ + x₂ = x₃ + x₄ ∧ dominatesPrimitive (x₁ + x₂) (x₁ - x₃) (x₁ - x₄)) a ≤
    C ε * 4 ^ ε * (n : ℝ) ^ ε * sphereL2NormSq 4 n a ^ 2

def secondDominantCaseBound : Prop := ∀ C : ℝ → ℝ, orthogonalPairCountBound C → ∀ ε > (0 : ℝ), ∀ (n : ℕ) (a : (Fin 4 → ℤ) → ℂ), 1 ≤ n →
  quadrupleSum 4 n (fun x₁ x₂ x₃ x₄ => x₁ + x₂ = x₃ + x₄ ∧ dominatesPrimitive (x₁ - x₃) (x₁ + x₂) (x₁ - x₄)) a ≤
    C ε * 4 ^ ε * (n : ℝ) ^ ε * sphereL2NormSq 4 n a ^ 2

def thirdDominantCaseBound : Prop := ∀ C : ℝ → ℝ, orthogonalPairCountBound C → ∀ ε > (0 : ℝ), ∀ (n : ℕ) (a : (Fin 4 → ℤ) → ℂ),
  1 ≤ n → quadrupleSum 4 n (fun x₁ x₂ x₃ x₄ => x₁ + x₂ = x₃ + x₄ ∧ dominatesPrimitive (x₁ - x₄) (x₁ + x₂) (x₁ - x₃)) a ≤
    C ε * 4 ^ ε * (n : ℝ) ^ ε * sphereL2NormSq 4 n a ^ 2

end ArithmeticCore.IntegralPointCounting2.HasFourVertexRepresentation
