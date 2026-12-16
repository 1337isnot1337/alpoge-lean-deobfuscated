/- Reading edition
Defines SeparatedScaleApproximation d Q on separated Λ ⊆ [(log J)^b/2, (log J)^b].
Requires CombinationSystems on primes in [J^C₀, 2J^C₀] with SatisfiesFiberIdentity and
Q approximated off badLocus by restricted finite-basic y (bounded d.D) for BoxLaw L.
-/

module

public import P.PrimeCoordinates.C.CombinationSystemsAndFiberIdentity
public import P.PrimeCoordinates.M.ModularBoxesAndUniformIntegerApproximations

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates
open MetricCone

open Classical in
def SeparatedScaleApproximation {A : ArithmeticModel} (d : DegreeTheory A)
    (Q : ∀ (p : Nat.Primes) (n : ℕ) (η : ℝ) (Λ : Finset ℝ), CombinationSystem (p := p) (A.res p) n η Λ → Prop) : Prop :=
  ∀ (n C₀ : ℕ) (C₁ : ℝ), 10 ≤ C₀ → ∃ b₀ : ℕ, ∀ b ≥ b₀, ∃ C : ℕ, ∀ᶠ J : ℝ in atTop,
    ∀ Λ : Finset ℝ, (∀ l ∈ Λ, Real.log J ^ b / 2 ≤ l ∧ l ≤ Real.log J ^ b) →
    (∀ l ∈ Λ, ∀ l' ∈ Λ, l < l' → upperWindow ((Real.log J)⁻¹ ^ 2) l ≤ lo ((Real.log J)⁻¹ ^ 2) l') →
    ∃ 𝒥 : ∀ p : Nat.Primes, J ^ C₀ ≤ (p : ℕ) → (p : ℕ) ≤ 2 * J ^ C₀ →
        CombinationSystem (p := p) (A.res p) n ((Real.log J)⁻¹ ^ 2) Λ,
      (∀ p h h', (𝒥 p h h').SatisfiesFiberIdentity ∧ Q p _ _ _ (𝒥 p h h')) ∧
      ∀ (l : Λ) (j : Fin n) (z : ℝ) (L : SampleDomain → ℤ), C * Real.log J ≤ z → z ≤ C₁ * J → BoxLaw J z L →
        ∃ (y : A.M.F) (badLocus : Finset ℕ), A.isFiniteBasic y ∧ y.firstMoment = 0 ∧
          y.step (Real.log J + 2) = ⊥ ∧ y.step (-(Real.log J + 2)) = ⊤ ∧
          d.D y ≤ (1 + 3 / √(Real.log J)) * (j + 1) * lo ((Real.log J)⁻¹ ^ 2) l * windowLogWidth ((Real.log J)⁻¹ ^ 2) * z +
            Real.log J ^ C ∧
          (badLocus.card : ℝ) ≤ (Real.log J)⁻¹ ^ 5 *
            ((Finset.Icc ⌈J ^ C₀⌉₊ ⌊2 * J ^ C₀⌋₊).filter Nat.Prime).card ∧
          ∀ (p : Nat.Primes) h h', p.1 ∉ badLocus → ∀ (E : SampleDomain → ZMod ((p : ℕ) ^ n)) (I : Finset CoordSlot), Uniform2 E →
            ConfigPartition.DependsOnlyOn (Setoid.ker E) I → ConfigPartition.DependsOnlyOn (Setoid.ker L) I →
            finiteProb I (fun ω => E ω ≠ L ω) ≤ J⁻¹ ^ 4 →
            dist (A.reduceFiltration p y) ((𝒥 p h h').comb (fun _ : Unit => E) fun q => if q.2 = (l, j) then 1 else 0) ≤
              2 * (Real.log J)⁻¹ ^ 5

end AuxiliaryTheory.PrimeCoordinates
