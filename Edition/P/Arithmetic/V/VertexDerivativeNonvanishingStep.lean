/- Reading edition
Proves a step about frames by first showing the derivative at each vertex value is
nonzero, using vertex data from the transport hypotheses.
-/

import P.Arithmetic.D.DerivedImageProgramStatements
import P.Arithmetic.T.TensorBoxesOrthonormalFramesAndDivisorWeights

namespace ArithmeticCore.ValuedFunctionFields.riemannRoch

open Module TensorProduct
open scoped NNReal Classical

theorem vertex_derivative_step_holds : ReductionCompatibilityStep := by
  intro hm hF hL L Ω F _ _ _ _ _ _ t ht hg X b S M hM a a' i v
  have hz : X.D (M.z v) ≠ 0 := (hm.vertex L Ω F t ht X b S M hM.pre v).2.2
  set w := (X.D (M.z v))⁻¹ with hw
  have hw0 : w ≠ 0 := inv_ne_zero hz
  have e : ∀ (n : ℤ) q, q / X.D (M.z v) ^ n = w ^ n * q := fun n q => by rw [hw, inv_zpow, div_eq_inv_mul]
  have exists_dualising_nodal_derivation2 : ∀ f, M.v v ((w • X.D) f) ≤ M.v v f :=
    hM.exists_dualising_nodal_derivation2 v ((w • X.D).restrictScalars ℤ) (fun c => by simp) (by simp [hw, hz])
  have frame_solution_derivative_bounds : ∀ (j : ℕ) f, M.v v ((w • X.D)^[j] f) ≤ M.v v f := fun j f => by
    induction j with
    | zero => exact le_rfl
    | succ j ih => exact Function.iterate_succ_apply' _ j f ▸ (exists_dualising_nodal_derivation2 _).trans ih
  refine ⟨fun s hs hWitness => ?_, fun I _ q q' hq hq' hWitness => mem_jet_filtration_iff.2 fun j hj => ?_⟩
  · have hs' : (w ^ a) ⊗ₜ[Ω] (w ^ a') * s ∈ tensorClosure Ω {f | M.v v f ≤ 1} {f | M.v v f ≤ 1} :=
      tmul_mul_mem_sums (fun f hf => e a f ▸ hf) (fun f hf => e a' f ▸ hf) hs
    rw [GaussianRayAgreement.differentialNorm, e, zpow_add₀ hw0, zpow_add₀ hw0, zpow_natCast, ← (hL Ω F X.D w _ _ i s hWitness).2]
    refine sums_induction_on (p := fun s => M.v v (jetMap (w • X.D) i s) ≤ 1) (fun f hf q hq => ?_) (by simp)
      (fun s t hs ht => ?_) (fun s hs => ?_) hs'
    · rw [castIntegralMatrix_tmul, map_mul]
      exact mul_le_one' hf ((frame_solution_derivative_bounds i q).trans hq)
    · rw [map_add]
      exact (Valuation.map_add _ _ _).trans (max_le hs ht)
    · rwa [map_neg, Valuation.map_neg]
  · have hRedIter : ∀ (j : ℕ) f, M.v v f ≤ 1 → M.red v ((w • X.D)^[j] f) = (S.X v).D^[j] (M.red v f) := fun j f hf => by
      induction j with
      | zero => rfl
      | succ j ih =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih,
          ← (hF L Ω F t ht hg X b S M hM).1 v _ ((frame_solution_derivative_bounds j f).trans hf), GaussianRayAgreement.reduceQuotientByDerivPow, e, zpow_one]
        rfl
    have h0 := mem_jet_filtration_iff.1 (hL Ω F X.D w (w ^ a) (w ^ a') i _ hWitness).1 j hj
    simp only [Finset.mul_sum, Algebra.TensorProduct.tmul_mul_tmul, map_sum, castIntegralMatrix_tmul, ← e] at h0
    have h1 := congrArg (M.red v) h0
    rw [hM.toIsReductionModel.reduce_zero5, (hM.toIsReductionModel.red_sum _ _ fun l _ => ?_).1] at h1
    · rw [map_sum, ← h1]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [castIntegralMatrix_tmul, hM.addLe _ _ _ (hq l) ((frame_solution_derivative_bounds j _).trans (hq' l)), hRedIter j _ (hq' l)]
      rfl
    · rw [map_mul]
      exact mul_le_one' (hq l) ((frame_solution_derivative_bounds j _).trans (hq' l))

end ArithmeticCore.ValuedFunctionFields.riemannRoch
