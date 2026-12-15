/- Reading edition
Defines compatible families of linear maps, a Galois lifting condition requiring trivial
action modulo the lattice on eight-torsion, and an inertia condition on prime-to-p
torsion.
-/

import P.AdditionalResults.T.TorsionActionsAndPeriodMapFamilies
import P.AdditionalResults.T.ThetaTransportUnderEightTorsionFixers

open AbelianVarietyArithmetic Hypotheses ThetaArithmetic.T Transcendence.K Torsion5 Jacobian2 Matrix Module
noncomputable section
namespace diagonalEqualizer.stepFiber

variable {K M L : ComplexSubfield} [NumberField K] [NumberField M] [NumberField L] {A : AbelianVariety3 K} {e : AlgNumbers →+* ℂ}
  {ε : ℚ → AlgNumbers} {g l : ℕ} {X : Ab M e ε (Fin g)} {π : RatCharSpace (Fin g) →+ Hypotheses.GeometricPoint2 A} {n ι : Type} [Fintype n]
  [DecidableEq n] [Fintype ι] {W : Matrix n n ℂ} {φ : ι → RatCharSpace n →ₗ[ℚ] RatCharSpace (Fin g)}

structure IsLevelStructure (X : Ab M e ε (Fin g)) (π : RatCharSpace (Fin g) →+ Hypotheses.GeometricPoint2 A) (W : Matrix n n ℂ)
    (φ : ι → RatCharSpace n →ₗ[ℚ] RatCharSpace (Fin g)) (l : ℕ) : Prop where
  exists_model_with_given_periods : TorsionUniformization A X π
  sg : CellAssignment W
  iso : EquivariantBasisChanges W X.Ω φ l
  jet_block_map_eq_top : ∀ x : ι → RatCharSpace (Fin g), ∃ a, ∀ i, φ i a = x i
  low : ∀ a, (∀ i, π (φ i a) = 0) → a ∈ Torsion5.intLattice n
  up : ∀ a ∈ Torsion5.intLattice n, ∀ i, π (l • φ i a) = 0

def HasCompatibleGaloisLift (ε : ℚ → AlgNumbers) (π : RatCharSpace (Fin g) →+ Hypotheses.GeometricPoint2 A) (φ : ι → RatCharSpace n →ₗ[ℚ] RatCharSpace (Fin g)) (γ : absoluteGaloisGroup K) :
    Prop :=
  FixingAutomorphisms A ε γ ∧ ∃ c : ℕ, c ≠ 0 ∧ ∀ (N : ℕ) (U : RatCharSpace (Fin g) →ₗ[ℚ] RatCharSpace (Fin g)), c ∣ N →
    (∀ a, π (N • a) = 0 → γ • π a = π (U a) ∧
      ∀ b, π (N • b) = 0 → γ.1 (ε (hyPolar a b)) = ε (hyPolar (U a) (U b))) →
    ∃ U' : RatCharSpace n →ₗ[ℚ] RatCharSpace n, (∀ i a, φ i (U' a) = U (φ i a)) ∧
      ∀ a, 8 • a ∈ Torsion5.intLattice n → U' a - a ∈ Torsion5.intLattice n

def FixesPrimeToTorsion {C : Type} [AddCommGroup C] (w : absoluteGaloisGroup K → C → C) (m : ℕ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (i : AlgNumbers →+* PadicAlgCl p) (γ : absoluteGaloisGroup K), m < p → ActsByResiduePower i 1 γ.1 →
    ∀ (N : ℕ) y, ¬ p ∣ N → N • y = 0 → w γ y = y

end diagonalEqualizer.stepFiber

end
