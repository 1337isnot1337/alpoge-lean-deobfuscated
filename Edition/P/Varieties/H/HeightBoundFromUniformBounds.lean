/- Reading edition
Combines adapted uniform bounds with normalized integral generators outside S to derive
the main height bound statement for varieties of general type over number fields.
-/

import P.Varieties.R.ReductionAndImportedFoundations
import P.Varieties.G.GaloisInvariantReductionCharts
import P.Varieties.H.HeightLogBudgetEstimates
set_option autoImplicit false
namespace ProjectiveVarieties2.B
open MvPolynomial
theorem height_bound_of_local_equivalence : ImportedFoundations → AdaptedUniformBounds → NormalizedGeneratorsOutsideS → BirationalCase2.Szpiro2 := by
  intro o interp exists_GL_of_dyadicInvertible N n d r
  obtain ⟨a, D, exists_GL_of_dyadicInvertible⟩ := exists_GL_of_dyadicInvertible N n d r
  obtain ⟨c, interp⟩ := interp N n D a r
  refine ⟨c + c * (3 * (c * (a + 1))), fun K _ _ e S I hIBound => ?_⟩
  obtain ⟨g, t, G, t0, l, s, gt, off⟩ := exists_GL_of_dyadicInvertible K e S I hIBound
  obtain ⟨L, R, _, _, _, _, _, x, u, χ, f, hfSpec, top, n0, z, dg, sz⟩ := interp K e _ G (Nat.mul_pos t0 (Finset.prod_pos fun w _ => HeightBudgetEstimates.absNorm_pos w)) gt off
  have hGenProp : BirationalCase2.IsHomogeneousGenericPoint (hom_isSaturated (gen (quarterMin (algebraMap K L) G))) x := ⟨hfSpec.1.2, hfSpec.2⟩
  rw [((o.gen N K _ G).2.2.2 L _).1, (o.field N K L _).2.1, s, (o.move N K I g).2.2.2.2.2.1] at hGenProp
  exact ⟨L, R, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, _, u, χ, f.trans (Nat.le_add_right _ _), ValuationExtension7.isFunctionField_mulVec o.move hGenProp, top, n0, z, dg.trans (Nat.le_add_right _ _),
    fun α => (HeightBudgetEstimates.logHeight_le_of_size o.sizeHeightComparison (sz α)).trans (HeightBudgetEstimates.mul_log_prod_discr_le_mul_logConductorSize S t0 Module.finrank_pos f l)⟩
end ProjectiveVarieties2.B
