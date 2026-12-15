/- Reading edition
Proves that a curve function field contains a function with a pole, starting from a
transcendental generator and showing its translates by constants are nonconstant.
-/

import P.Arithmetic.A.AdelicRiemannRochRoadmap
import P.Arithmetic.F.FrameDerivationAtUniformizer

namespace ArithmeticCore.ValuedFunctionFields

theorem nonconstant_pole_step : NonconstantPoleStep := by
  intro hBase hM hA hC hR k F _ _ _ hK
  obtain ⟨x, hx, -⟩ := hK.exists_transcendental5
  have hnc : ∀ c d : k, x - algebraMap k F c ≠ algebraMap k F d := by
    intro c d h
    apply hx
    rw [sub_eq_iff_eq_add] at h
    rw [h, ← map_add]
    exact isAlgebraic_algebraMap _
  choose f hf using fun c : k => hBase k F (x - algebraMap k F c) (hnc c)
  haveI := hK.isAlgClosed2
  have hinj : Function.Injective f := by
    intro c c' h
    have h1 := hf c
    have h2 := hf c'
    rw [h] at h1
    have g1 : (f c').OrderAtLeast3 1 (x - algebraMap k F c) := Or.inr (by omega)
    have g2 : (f c').OrderAtLeast3 1 (x - algebraMap k F c') := Or.inr (by omega)
    have hShift := (f c').bounded_sub8 hM hA g1 g2
    have e : x - algebraMap k F c - (x - algebraMap k F c') = algebraMap k F (c' - c) := by
      rw [map_sub]; ring
    rw [e] at hShift
    exact (sub_eq_zero.mp ((f c').eq_zero_of_const_upperTail_one hC hShift)).symm
  exact Infinite.of_injective f hinj

end ArithmeticCore.ValuedFunctionFields
