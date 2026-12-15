/- Reading edition
Derives the stated p-adic evaluation properties from bounded fibre witness data, using
that the valuation of p equals its inverse.
-/

import P.PureShimura.P.PAdicHeckeOrbitStatements
import P.PureShimura.A.AdicCompletenessOfMultivariatePowerSeries
import P.PureShimura.A.AdicEvaluationOfPowerSeries
set_option autoImplicit false
noncomputable section
namespace PureShimura2.TangentSymplecticCorrespondence
open PureShimura2.LatticeModel AdicPowerSeriesEvaluation

theorem evaluate4 (hReductionData5 : boundedFiberWitnesses) : PadicEvaluationProperties := fun p e m => by
  obtain ⟨-, -, pd, -, -, -, hValuationAux, -⟩ := hReductionData5.2 p e
  have hp : e.v.ν (p : e.w.V) = (p : ℝ)⁻¹ := e.v.hp.2
  have p1 : (1 : ℝ) < p := Nat.one_lt_cast.2 e.v.hp.1.one_lt
  have h0 := (inv_pos.2 (one_pos.trans p1)).trans_eq hp.symm
  have h1 := hp.trans_lt (inv_lt_one_of_one_lt₀ p1)
  refine ⟨existsUnique_eval_of_valuation_lt_one e.hMemIff14 pd.2 h0 h1 (fun _ _ _ _ _ _ _ c => AuxiliaryHypothesis.exists_ringHom_extend_of_adicComplete c) fun _ _ _ _ _ c _ _ => AuxiliaryHypothesis.ringHom_ext_of_adicComplete c,
    exists_eval_extension e.hMemIff14 pd.2 h0 h1 (fun _ _ _ _ _ _ _ c => AuxiliaryHypothesis.exists_ringHom_extend_of_adicComplete c) (fun _ _ _ _ _ c _ _ => AuxiliaryHypothesis.ringHom_ext_of_adicComplete c) e.ι hValuationAux,
    fun G ev hEvalSpec A ρ B hBSpec r1 r2 d h => exists_uniform_bound4 e.hMemIff14 pd.2 h0 h1 (fun _ _ _ _ _ _ _ c => AuxiliaryHypothesis.exists_ringHom_extend_of_adicComplete c) (fun _ _ _ _ _ c _ _ => AuxiliaryHypothesis.ringHom_ext_of_adicComplete c)
      e.v.add7 (fun _ c => AuxiliaryHypothesis.isAdicComplete_sup_varIdeal c) G ev hEvalSpec A ρ B hBSpec (by rwa [hp]) r2 d ?_⟩
  rwa [hp, Real.inv_rpow p.cast_nonneg, ← Real.rpow_neg p.cast_nonneg]
end PureShimura2.TangentSymplecticCorrespondence
