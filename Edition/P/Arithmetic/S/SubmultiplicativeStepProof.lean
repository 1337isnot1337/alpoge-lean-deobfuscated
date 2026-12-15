/- Reading edition
Proves the submultiplicative step from ground, local ring and imported model data. It
extracts section and module data from the normalization hypothesis and bounds products of
weights.
-/

import P.Arithmetic.G.GluingAndOrthonormalityStatements
import P.Arithmetic.G.GaussPointAndNodeFiberLemmas
import P.Arithmetic.R.ResidueReductionCalculus

namespace ArithmeticCore.ValuedFunctionFields.Statements3

open Module Conjugation
open scoped Classical NNReal

theorem submultiplicative_weights : SubmultiplicativeStep := by
  intro hData K nm cn L Ω F _ _ _ _ _ _ t ht hg C b n hn
  have cl := hData.saturated_of_lift_base
  obtain ⟨S, M, hM, -⟩ := (nm L Ω F t ht hg C).1 b
  have z0 := fun i => (K.vertex L Ω F t ht C.X b S M hM.pre i).2.2
  have e := fun n hn q hq => (cn L Ω F t ht C.X b S M hM.pre n hn q hq).2
  refine ⟨?_, fun n' hn' q hq q' hq' => ?_⟩
  · obtain ⟨r, q, hq, hon⟩ := hM.dim (fun i => (C.X.D (M.z i) ^ n)⁻¹) (C.X.R n 0)
      (fun h => inv_ne_zero (zpow_ne_zero n (z0 S.pos.some)) (congrFun h _)) (cl.finiteDim _ _ _)
    refine ⟨r, q, hq, fun a => ?_⟩
    rw [← hon a, WeightedCopyFamily.ν, e n hn _ (hq ▸ Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _
      (Submodule.subset_span ⟨j, rfl⟩))]
    simp only [GaussianRayAgreement.differentialNorm, div_eq_mul_inv]
  · have m : q * q' ∈ C.X.R (n + n') 0 := (mem_graded_piece_iff_order_bounds cl).2 fun P =>
      P.bounded_mono232 (le_of_eq (by simp; ring)) (P.bounded_mul67 cl.existence3 ((mem_graded_piece_iff_order_bounds cl).1 hq P) ((mem_graded_piece_iff_order_bounds cl).1 hq' P))
    refine ⟨m, ?_⟩
    rw [WeightedCopyFamily.ν, WeightedCopyFamily.ν, WeightedCopyFamily.ν, e _ (by omega) _ m, e n hn q hq, e n' hn' q' hq']
    refine Finset.sup_le fun i hi => ?_
    rw [GaussianRayAgreement.differentialNorm, zpow_add₀ (z0 i), mul_div_mul_comm, map_mul]
    exact mul_le_mul' (Finset.le_sup (f := fun i => M.differentialNorm C.X n i q) hi)
      (Finset.le_sup (f := fun i => M.differentialNorm C.X n' i q') hi)

end ArithmeticCore.ValuedFunctionFields.Statements3
