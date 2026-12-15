/- Reading edition
Defines the scaled sign tables, the stacked family weighted by (r−i)+ρ0 across
coordinates, the framed node sum over Φ at a prime, and the prefix lift sum of an input.
-/

module

public import P.Zeta.P.PushedGradedFamilyConstruction
public import P.Zeta.C.CellIndicatorProfiles

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.GradedFlag.StackedFamilyDefinitions

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.ProjectiveLineShells ZetaTheory.Filter ZetaTheory.TransferCertificate ZetaTheory.GradedFlag

variable {w : ZeroEstimates.Setup2}

variable {Φ : Type} [Fintype Φ] [DecidableEq Φ] {r : ℕ} {Q : Φ × Fin (r + 1) → ℕ} [∀ α, NeZero (Q α)]

def scaledTable (ρ₀ : ℝ≥0) (g : Φ × Fin (r + 1) → ℕ → ℝ → ℝ≥0) (φ : Φ) : ProfileFamily r :=
  fun i => (((r - (i : ℕ) : ℕ) : ℝ≥0) + ρ₀) • g (φ, i)

def stackedFamily {sc : InfiniteDepthScaling} (ρ₀ : ℝ≥0) {g : Φ × Fin (r + 1) → ℕ → ℝ → ℝ≥0} (J : ∀ α, w.VanishingWeights sc (Q α) (g α)) :
    StructuralData w (∀ α, ZMod (Q α)) :=
  StructuralData.stack fun α => StructuralData.smul (((r - (α.2 : ℕ) : ℕ) : ℝ≥0) + ρ₀) (J α).toRationalApproximantFamily.toStructuralData

def framedNodeSum (P : Nat.Primes) (n : ℕ) (a : Φ → ProfileFamily r) (E : SampleDomain → Φ × Fin (r + 1) → ZMod ((P : ℕ) ^ n))
    (v : IntegralProjectivePoint) : (w.core P).W'.M.F :=
  if h : 7 ≤ (P : ℕ) then coneSum Finset.univ fun φ => nodeShellPoint (w.sys P h) n (a φ) (fun o l => E o (φ, l)) v
  else 0

def prefixLiftSum (P : Nat.Primes) (ρ₀ : ℝ≥0) (A : SampleDomain → ∀ α : Φ × Fin (r + 1), ZMod (Q α)) :
    (w.core P).W'.M.F :=
  coneSum (Finset.range r) (fun i => partitionValue (w.core P).W' fun o => prefixRestrict i (A o)) ⊞₂
    ρ₀ • partitionValue (w.core P).W' A

end ZetaTheory.GradedFlag.StackedFamilyDefinitions
