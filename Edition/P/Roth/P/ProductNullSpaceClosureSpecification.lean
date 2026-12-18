/- Reading edition
Defines `frobeniusProductNull` and the recursive `accumulatedLevelDegree`, then states
`FrobeniusMonomialNullMembership` as a specification only. Under its weight, relation
and membership hypotheses, some exponents `e` put `Y` times the Frobenius substitution
of the product of `X (cc, i) ^ e i` in the level `d + 1` null space. Nothing is proved
here. Warning: `sum_product_of_injective_placement` is only an index selector function
in this module. No sum, product or injectivity is stated for it.
-/

module
public import P.Arithmetic.E.ExposureRuleSystemsAndValuations

@[expose] public section

noncomputable section
namespace ArithmeticCore.Roth2.Subspace2
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial

def frobeniusProductNull (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {ι κ : Type} (d m k : ℕ)
    (r : CoordinateFamily p (κ × Fin d) (CoordPolynomial K fun _ : ι × Fin d => m + 1)) (sum_product_of_injective_placement : ℕ → ι) (τ : ι → ℝ) (γ : ℕ → ℝ) (g : ℕ → ℕ) :
    ℕ → Submodule K (CoordPolynomial K fun _ : ι × Fin d => m + 1) :=
  null (ι := ι × Fin d) (κ := κ × Fin d) (φ := Unit) p K (m + 1) k r (fun x => τ x.1) γ
    (fun j _ => (∏ i, wittFrobeniusSubstitution p _ K (X (sum_product_of_injective_placement j, i))) ^ g j)

def accumulatedLevelDegree (d κ : ℕ) (G : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | 1 => d * κ
  | j + 2 => accumulatedLevelDegree d κ G (j + 1) + κ + (d - 1) * G (j + 2)

def FrobeniusMonomialNullMembership : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (ι κ : Type) [Fintype ι] [Fintype κ] [DecidableEq ι] (d m k weightBound degreeBound kY : ℕ)
    (r : CoordinateFamily p (κ × Fin d) (CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) fun _ : ι × Fin d => m + 1)) (sum_product_of_injective_placement : ℕ → ι) (τ : ι → ℝ)
    (γ : ℕ → ℝ) (g G : ℕ → ℕ) (a cc s₀ t₀ : ι) (M₀ : ℤ) (Y : CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) fun _ : ι × Fin d => m + 1)
    (weightLevel : ℝ) (h : Fin d → MvPolynomial (Fin 2) (PrimeCoordinates.PrimeFieldClosure p)) (δ : Fin d → ℕ),
    1 ≤ d → a ≠ cc → ¬ (p : ℤ) ∣ M₀ → (∀ x, 0 ≤ τ x) →
    (∀ j, 1 ≤ j → j ≤ d → sum_product_of_injective_placement j = cc ∧ g j = G (j + 1) ∧
      weightLevel + max (τ a) (τ cc) * accumulatedLevelDegree d degreeBound G (j + 1) ≤ γ j) →
    kY + 4 * (accumulatedLevelDegree d degreeBound G (d + 1) + G (d + 1) + degreeBound + 2) ≤ weightBound → 2 * weightBound ≤ k →
    (∀ i, wittFrobeniusSubstitution p _ (PrimeCoordinates.PrimeFieldClosure p) (X (s₀, i) * X (a, i) + X (t₀, i) * X (cc, i) - C (M₀ : PrimeCoordinates.PrimeFieldClosure p)) ∈
      relationSpace p (PrimeCoordinates.PrimeFieldClosure p) (m + 1) k r) →
    (∀ i, h i ≠ 0 ∧ (h i).IsHomogeneous (δ i) ∧ δ i ≤ degreeBound) →
    Y ∈ weightAtMost p (fun _ : ι × Fin d => m + 1) (PrimeCoordinates.PrimeFieldClosure p) 1 kY →
    Y ∈ weightAtMost p (fun _ : ι × Fin d => m + 1) (PrimeCoordinates.PrimeFieldClosure p) (fun x => τ x.1) weightLevel →
    Y * wittFrobeniusSubstitution p _ (PrimeCoordinates.PrimeFieldClosure p) (∏ i, aeval ![X (a, i), X (cc, i)] (h i)) ∈
      (frobeniusProductNull p (PrimeCoordinates.PrimeFieldClosure p) d m k r sum_product_of_injective_placement τ γ g 1 ⊔ relationSpace p (PrimeCoordinates.PrimeFieldClosure p) (m + 1) k r) *
        weightAtMost p (fun _ : ι × Fin d => m + 1) (PrimeCoordinates.PrimeFieldClosure p) 1 weightBound →
    ∃ e : Fin d → ℕ, Y * wittFrobeniusSubstitution p _ (PrimeCoordinates.PrimeFieldClosure p) (∏ i, X (cc, i) ^ e i) ∈
      frobeniusProductNull p (PrimeCoordinates.PrimeFieldClosure p) d m k r sum_product_of_injective_placement τ γ g (d + 1)

end ArithmeticCore.Roth2.Subspace2
