/- Reading edition
Defines a reduced beta parameter min(beta0 / 3, 1 / 500), a segment count (segmentDegree + 1) * 2 ^ h0, an index equivalence between flat indices and level-dyadic products, the resulting segment outputs, and a lower shell index.
-/

module

public import P.Zeta.S.SmallIndexThresholdCounts

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.SieveParams.IndexSize

open ZeroEstimates ZetaTheory.MatrixExpBound ZetaTheory.SieveParams.towerOutputBound

def reducedBeta (β₀ : ℝ) : ℝ := min (β₀ / 3) (1 / 500)

def segmentCount (β : ℝ) (r h₀ : ℕ) : ℕ := (segmentDegree β r + 1) * 2 ^ h₀

def segmentIndexEquiv (β : ℝ) (r h₀ : ℕ) : Fin (segmentCount β r h₀) ≃ Fin (segmentDegree β r + 1) × Fin (2 ^ h₀) :=
  finProdFinEquiv.symm

def segmentOutput (η β : ℝ) (r h₀ : ℕ) (t : Fin (segmentCount β r h₀)) : ℤ → ℕ :=
  thresholdCount η β r h₀ (segmentIndexEquiv β r h₀ t)

def lowerShellIndex (η β : ℝ) : ℤ := ⌈Real.log (7 / 5 * (1 - β)) / η⌉

end ZetaTheory.SieveParams.IndexSize
