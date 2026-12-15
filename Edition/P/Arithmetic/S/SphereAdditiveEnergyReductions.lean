/- Reading edition
States uniform counting bounds for orthogonal points in a hyperplane and additive energy
bounds for weighted sphere points, together with reductions between these and orthogonal
pair counts.
-/

module
public import P.Arithmetic.S.SphereAdditiveEnergyCaseSplit

@[expose] public section

noncomputable section
namespace ArithmeticCore.IntegralPointCounting2.SphereAdditiveEnergy
open ArithmeticCore.IntegralPointCounting2.HasFourVertexRepresentation

def hyperplaneOrthogonalCountBound (K : ℕ → ℕ) : Prop := ∀ n : ℕ, ∀ X ≥ (1 : ℝ), ∀ (e ζ : Fin 4 → ℤ)
  (T : Finset (Fin 4 → ℤ)), Finset.univ.gcd e = 1 → e ⬝ᵥ ζ = 0 → (∀ i, |(e i : ℝ)| ≤ X ∧ |(ζ i : ℝ)| ≤ X) →
    (∀ y ∈ T, e ⬝ᵥ y = 0 ∧ y ⬝ᵥ (ζ - y) = 0 ∧ ∃ (g : ℤ) (f : Fin 4 → ℤ), y = g • f ∧ f ⬝ᵥ f ≤ e ⬝ᵥ e) →
      (T.card : ℝ) ≤ K n * X ^ (1 / (n + 1) : ℝ)

def sphereSumsetEnergyBound (K : ℕ → ℕ) : Prop := ∀ n m : ℕ, 0 < m → ∀ (S : Finset (Fin 4 → ℤ))
  (a : (Fin 4 → ℤ) → ℂ), (∀ x ∈ S, x ⬝ᵥ x = m) →
    ∑ y ∈ (S ×ˢ S).image (fun p => p.1 + p.2), ‖∑ p ∈ (S ×ˢ S).filter (fun p => p.1 + p.2 = y), a p.1 * a p.2‖ ^ 2 ≤
      K n * (m : ℝ) ^ (1 / (n + 1) : ℝ) * (∑ x ∈ S, ‖a x‖ ^ 2) ^ 2

def PlaneSliceCountBound : Prop := ∀ K : ℕ → ℕ, hyperplaneOrthogonalCountBound K → orthogonalPairCountBound fun ε => (K ⌈1 / ε⌉₊ : ℝ)

def SphereSetEnergyBound : Prop := ∀ K : ℝ → ℝ, sphereEnergyBound K → sphereSumsetEnergyBound fun n => ⌈K (1 / (n + 1))⌉₊

end ArithmeticCore.IntegralPointCounting2.SphereAdditiveEnergy
