/- Reading edition
Assembles several geometric and height hypotheses, including a general type property for
finitely generated fields over the algebraic closure of ℚ, into an addition statement with
combined pole bounds.
-/

import P.AdditionalResults.W.WronskianCertificatesAndFiberPowerCriteria
import P.AdditionalResults.T.TowerTransitivityReduction

set_option autoImplicit false
namespace UniformBounds2.TowerTransitivityReduction
open IntermediateField

theorem main_reduction5 : UniformBounds2.GeneralTypeTowerAssembly := by
  classical
  intro hBase sub down wp ad k Ω R _ _ _ _ _ _ _ _
  have h : Main2 fun k K _ _ _ => GT.GeneralType2 k K := ⟨fun _ _ _ _ _ a => a.1, sub, down⟩
  refine of_finitelyGenerated h (fun F _ _ fg => ?_) k Ω R
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap (AlgebraicClosure ℚ) F).injective
  refine transitiveOver_of_algClosed_steps h F fun Ω R _ _ _ _ _ _ hAlg a b => ?_
  obtain ⟨hBaseInput, n, t, -, -, -, tb, -⟩ := id a
  obtain ⟨hFormulaSat, n', y, D, -, -, hTranscendenceBasis, du, -⟩ := id b
  exact ad F (wp F fg) Ω R (Fin n) (Fin n') t y D hBaseInput tb
    ⟨hFormulaSat, hTranscendenceBasis, fun a b => (congrFun (congrFun du a) b).trans Matrix.one_apply⟩ hAlg b a

end UniformBounds2.TowerTransitivityReduction
