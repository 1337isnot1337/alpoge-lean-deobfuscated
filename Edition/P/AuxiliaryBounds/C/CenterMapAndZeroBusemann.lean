/- Reading edition
Combines center and truncation estimates to prove that the center map is nonexpanding and
that the Busemann pairing vanishes at the zero filtration.
-/

module

public import P.AuxiliaryBounds.P.PrimeWeightingsAndDigitCones
import P.Auxiliary.C.CenteredFiltrationDistanceSplitting

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open scoped NNReal
namespace ZeroEstimates
open AuxiliaryTheory MetricCone CompleteCATZeroSpace

variable {𝔏 : Type} [CompleteValuedLattice 𝔏] (v : IndexSet 𝔏)

theorem dist_nu_le_dist (z z' : Filtration2 𝔏) : dist (v.nu2 z) (v.nu2 z') ≤ dist z z' :=
  (v.center_properties z z').1.trans (Filtration2.dist_truncation_le v.mass_eq_one z z')

theorem busemann_zero_left2 (n : v.T.toMeasuredLattice.X) : v.b (0 : Filtration2 𝔏) n = 0 := by
  have h := v.abs_busemann_le 0 n
  have hn : norm2 (0 : Filtration2 𝔏).center2 = 0 :=
    le_antisymm ((Filtration2.norm_truncation_le v.mass_eq_one 0).trans (by simp)) (by unfold MetricCone.norm2; exact dist_nonneg)
  rw [hn, zero_mul] at h
  exact abs_nonpos_iff.1 h

end ZeroEstimates
