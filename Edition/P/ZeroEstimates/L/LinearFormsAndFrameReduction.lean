/- Reading edition
Defines the linear polynomial attached to a coefficient pair, bounds its degree by one,
reduces a coordinate pair by a two-by-two matrix, and identifies the trivial symmetric
power.
-/

module

public import P.Auxiliary.G.GradedFamilySaturationByLinearProducts
public import P.Auxiliary.S.SymmetricPowerMatricesAndFrobeniusShifts
public import P.Auxiliary.T.TruncatedFamiliesOfSaturatedGradings

@[expose] public section

noncomputable section
namespace ZeroEstimates
open AuxiliaryTheory Polynomial

section Ring
variable {R : Type} [CommRing R]

def linearPoly (p : R × R) : R[X] := C p.1 * X + C p.2

theorem natDegree_le_one (p : R × R) : (linearPoly p).natDegree ≤ 1 :=
  natDegree_linear_le

end Ring

section Field
variable {K : Type} [Field K]

def rowPairMulMatrix (γ : Matrix (Fin 2) (Fin 2) K) (p : K × K) : K × K :=
  (p.1 * γ 0 0 + p.2 * γ 1 0, p.1 * γ 0 1 + p.2 * γ 1 1)

theorem symPow_one_eq_one (γ : Matrix (Fin 2) (Fin 2) K) : LocalModels.symPowMatrix γ 1 = 1 := by
  ext i j
  fin_cases i; fin_cases j
  simp [LocalModels.symPowMatrix]

end Field

end ZeroEstimates
