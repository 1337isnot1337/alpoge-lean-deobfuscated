/- Reading edition
Combines component matching and directional rigidity to show that a transport between
models compatible with an automorphism is uniquely determined on places and reductions
-/

import P.Arithmetic.S.SemistableReductionStepStatements
import P.Arithmetic.G.GaussPointAndNodeFiberLemmas

noncomputable section

namespace ArithmeticCore.ValuedFunctionFields.SemistableReduction2

open Module
open scoped NNReal Classical

theorem model_transport_unique_holds : ModelTransportStep := by
  intro G K hF hR L Ω F _ _ _ _ _ _ t hB X b S M hM S' M' hM' j h1 h2 π hπ
  have hm := K.move L Ω F t hB X b S' M' hM' F j h1
  rw [show b.1.comap j.τ.toRingHom = b.1 from Valuation.ext h2] at hm
  obtain ⟨I, hOneLeI, hAlphaLe, e, he, hDomainMul⟩ := hF L Ω F t hB X b S M hM S' _ hm π fun i => Valuation.ext (hπ i)
  have r := hR L Ω F t hB X b S M hM S' _ hm e hDomainMul
  refine ⟨I, hOneLeI, hAlphaLe, ?_⟩
  rw [← he]
  refine ⟨fun β => (r β).2.1, fun x β => (r β).1 x, fun β => Eq.trans ?_ (r β).2.2, e.bijective,
    fun β f hf => ((hDomainMul β).2 f hf).1⟩
  exact congrArg (fun a => size2 (M'.v _ a)) (j.σ.apply_symm_apply _).symm

end ArithmeticCore.ValuedFunctionFields.SemistableReduction2
