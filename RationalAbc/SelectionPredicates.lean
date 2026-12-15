import RationalAbc.UniformTransfer

/-!
# Two ingredients of prime selection before specialization

The last vanishing test makes sense for arbitrary types of variables,
relations and factors. Its finite version is the predicate used by the
prime-selection theorem. Similarly, the last increase of the threshold
acts on a function of one variable once we fix the sizes of the system.

Reading edition of Alpöge–Anonymous–Claude, project 11.
-/

open MvPolynomial
open RationalAbcReading.Auxiliary RationalAbcReading.Certificates
open RationalAbcReading.WeightedCount.Support RationalAbcReading.WeightedPoint

noncomputable section

namespace RationalAbcReading.UniformTransfer

-- Project 11 · P.M35199 · lines 26–30
def TerminalAt {ι κ φ : Type} (n s k p : ℕ) [Fact p.Prime] (z : ι → ℤ)
    (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ)
    (g : ℕ → φ → ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ) : Prop :=
  ∀ F ∈ nullFiltration p (PrimeFieldClosure p) n k
      (fun i => aeval (wittVariables p (fun _ : ι => n) (PrimeFieldClosure p)) (ρ i)) τ γ
      (fun j f => liftForm p _ _ (MvPolynomial.map (Int.castRingHom _) (u j f)) ^ g j f) s,
    evalWitt (PrimeFieldClosure p) (fun _ : ι => n) (integerWittPoint p (PrimeFieldClosure p) z) F = 0

-- Finiteness enters in the interface to prime selection.
theorem terminalAt_iff {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ]
    (n s k p : ℕ) [hp : Fact p.Prime] (z : ι → ℤ)
    (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ)
    (g : ℕ → φ → ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ) :
    TerminalAt n s k p z ρ u g τ γ ↔ terminalVanishing ι κ φ n s k z ρ u g τ γ p hp :=
  Iff.rfl

-- Project 11 · P.M44363 · line 5
def squareThreshold (F : ℕ → ℕ) (k : ℕ) : ℕ :=
  (10 ^ 4 * k ^ 8 * (F (1000 * k ^ 8) + 1)) ^ 2

-- First enlarge the index bound to (4s + 2)a, then change the size k.
theorem squareEnvelope_eq (F : ℕ → ℕ → ℕ → ℕ → ℕ) (a s n k : ℕ) :
    squareEnvelope F a s n k = squareThreshold (F ((4 * s + 2) * a) s n) k :=
  rfl

end RationalAbcReading.UniformTransfer
