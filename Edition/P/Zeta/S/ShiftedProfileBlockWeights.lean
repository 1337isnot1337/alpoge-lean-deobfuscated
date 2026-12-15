/- Reading edition
Defines exponential band conditions, shifted height profiles, replicated block weights,
their total weight, and the data required for a controlled graded approximation.
-/

module

public import P.Zeta.P.PairedResidueBoxTransformations

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.DefectVanishesOn

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate

open Classical

def shiftedRampWeight (r i : ℕ) : WeightSystem := fun j _ => Real.toNNReal (1 - ((i : ℝ) + j) / r)

def extendedProfile3 (r : ℕ) (η : ℝ) (k₀ : ℤ) (i : ℕ) : WeightSystem := fun j k =>
  if 0 ≤ k ∧ k < ⌈Real.log 2 / η⌉ then shiftedRampWeight r i j k
  else if k₀ ≤ k ∧ k < 0 then (if j < r then 1 else 0) else 0

def overlapsBetaWindow (η β : ℝ) (k : ℤ) : Prop :=
  7 / 5 * (1 - β) < Real.exp ((k + 1) * η) ∧ Real.exp (k * η) < 7 / 5 * (1 + β)

def insideCentralWindow (η : ℝ) (k : ℤ) : Prop :=
  6 / 5 ≤ Real.exp (k * η) ∧ Real.exp ((k + 1) * η) ≤ 8 / 5

abbrev Setup3 (n r : ℕ) (Λ : Type) : Type := {α : Λ × Fin (n + 1) // n ≤ (α.2 : ℕ) + r}

def shiftedHeight2 {n r : ℕ} {Λ : Type} (f : Λ → ℤ → ℕ) (α : Setup3 n r Λ) : ℤ → ℕ :=
  fun k => f α.1.1 k + α.1.2 - n

def taperedBlockWeight (r : ℕ) (g : ℤ → ℕ) (l : ℕ) : WeightSystem := fun j k =>
  if j < g k then
    Real.toNNReal (((r : ℝ) - ((l : ℝ) + j) - max 0 ((l : ℝ) + j + 1 - g k)) / r)
  else 0

abbrev ReplicatedBlockIndex (m r : ℕ) (Λ : Type) (N₁ : ℕ) : Type := (Setup3 m r Λ × Fin N₁) × Fin (r + 1)

def replicatedBlockWeight {m r : ℕ} {Λ : Type} {N₁ : ℕ} (f : Λ → ℤ → ℕ) (α : ReplicatedBlockIndex m r Λ N₁) : WeightSystem :=
  taperedBlockWeight r (shiftedHeight2 f α.1.1) α.2

def totalReplicatedBlockWeight (η : ℝ) (m r : ℕ) {Λ : Type} [Fintype Λ] (N₁ : ℕ) (f : Λ → ℤ → ℕ) : ℝ :=
  ∑ α : ReplicatedBlockIndex m r Λ N₁, WeightSystem.wt (replicatedBlockWeight f α) η r 0 ⌈Real.log 1.9 / η⌉

variable (w : ZeroEstimates.Setup2)

structure BlockApproximationData (sc : InfiniteDepthScaling) (h η β : ℝ) (r : ℕ) (Φ : Type) [Fintype Φ] [DecidableEq Φ]
    (q q₁ : ℕ) [NeZero q] [NeZero q₁] (stepFamily : Φ × Fin (r + 1) → WeightSystem) (k₀ : ℤ)
    (D R o ν lo U δ δ₁ S Λ e : ℝ) where
  scaleBound2 : ∀ α j k, (stepFamily α j k : ℝ) ≤ r * ((stepFamily α j k : ℝ) - stepFamily α (j + 1) k)
  depthBound : ∀ α j k, stepFamily α j k ≤ extendedProfile3 r η k₀ α.2 j k
  componentBound : ∀ α j k, ¬ insideCentralWindow η k → stepFamily α j k = 0
  joinBound : ∀ α j k, overlapsBetaWindow η β k → stepFamily α j k = shiftedRampWeight r α.2 j k
  y : StructuralData w (WeightedStepFiberCompatibility.Box fun _ : Φ × Fin (r + 1) => q)
  rat : HasUniformPathApproximation y R D o
  norm_le_of_boundedBy : familyNorm y ≤ ν
  abv : PrimePowerApproximation.UniformStackApproximation sc (fun α => (stepFamily α).toBoundedStep h η) y lo U δ
  upper : ∀ ζ₁ : ∀ α : Φ × Fin (r + 1), CellStableFamily w sc q₁ ((extendedProfile3 r η k₀ α.2).toBoundedStep h η),
    (∀ α, PrimePowerApproximation.CellApproximationBounds (ζ₁ α)) →
      Le liftAdd y (StructuralData.stack fun α => (ζ₁ α).toStructuralData)
        (δ₁ * Real.sqrt (Fintype.card (Φ × Fin (r + 1))))
  mod : AsympMonotone y S Λ e
  qBound2 : (q₁ : ℝ) * sc.T ^ 10 ≤ q

end ZetaTheory.DefectVanishesOn
