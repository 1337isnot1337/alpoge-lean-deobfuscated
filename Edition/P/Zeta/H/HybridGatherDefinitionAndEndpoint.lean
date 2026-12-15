/- Reading edition
Defines the hybrid family gather interpolating between two residue sequences in descent
step data and proves that scaling the final hybrid gather recovers the target element.
-/

module

public import P.Zeta.D.DescentStepConfigurationData

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZetaTheory.ZeroDensityData2.Auxiliary28
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone CompleteCATZeroSpace ZeroEstimates ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {E : ZeroDensityData2 L}

def mixRows (F : E.DescentStepData) (k : ℕ) : E.w.W.M.F :=
  E.combinedOutput (fun j : Fin F.S.r => F.e j) (fun j => F.S.N j)
    (fun j => if (j : ℕ) < k then F.X.X' j else F.X.X j)

theorem u_eq_smul_mixRows_r (F : E.DescentStepData) : F.u = E.A • mixRows F F.r := by
  have h : ∀ j : Fin F.S.r, (j : ℕ) < F.r := fun j => F.r_eq ▸ j.isLt
  simp only [DescentStepData.u, mixRows, h, ite_true]

end ZetaTheory.ZeroDensityData2.Auxiliary28

end
