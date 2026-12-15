/- Reading edition
Defines a scaled box sum of partition elements of residues reduced modulo P, using the
lifted value of a residue plus a perturbation together with its quotient by Ω.
-/

module
public import P.Zeta.P.ProfileFramesAndLiftedInputs

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone

def _root_.ZeroEstimates.Setup2.liftedPartitionSum (w : Setup2) {σ : Type} [Fintype σ] [DecidableEq σ] {N : ℕ} {q degreeVec : σ → ℕ} (t : ℝ)
    (Ω : σ → ℕ) (P : Nat.Primes) (A : Finset σ) (X₁ : ∀ k : σ × Fin N, SampleDomain → ZMod (q k.1))
    (E : ∀ k : σ × Fin N, SampleDomain → ZMod (degreeVec k.1)) : w.A.M.F :=
  coneSum (Finset.univ.filter fun k : σ × Fin N => k.1 ∈ A) fun k =>
    t.toNNReal • partitionValue w.A.toEquivariantModel
      (fun ω => ((((X₁ k ω).val + (E k ω).val : ℕ) : ZMod (P : ℕ)), (X₁ k ω).val / Ω k.1))

end ZetaTheory
