/- Reading edition
Combines the Riemann–Roch hypothesis at the zero divisor and at the canonical divisor,
with the one-dimensional constant space, to derive a dimension statement for the canonical
divisor.
-/

import P.Arithmetic.A.AdelicRiemannRochRoadmap
import P.Arithmetic.F.FrameDerivationAtUniformizer

namespace ArithmeticCore.ValuedFunctionFields

theorem finrank_riemann_roch_space_zero (hN : regularEverywhereConst) (hI : memRRSpaceIff) (hC : orderConstZero) {k F : Type} [Field k] [Field F]
    [Algebra k F] [IsCurveFunctionField k F] : Module.finrank k (riemannRochSpace2 k (0 : Divisor2 k F)) = 1 := by
  have h : riemannRochSpace2 k (0 : Divisor2 k F) = Submodule.span k {(1 : F)} := by
    apply le_antisymm
    · intro f hf
      rw [hI k F] at hf
      obtain ⟨c, rfl⟩ := hN k F f (fun P => by simpa using hf P)
      rw [Submodule.mem_span_singleton]
      exact ⟨c, by rw [Algebra.smul_def, mul_one]⟩
    · rw [Submodule.span_le, Set.singleton_subset_iff]
      have := const_mem_rrSpace_zero hI hC (F := F) (1 : k)
      simpa using this
  rw [h, finrank_span_singleton one_ne_zero]

theorem canonical_divisor_dimension : CanonicalDegreeStep := by
  intro hFamily hN hI hL hC k F _ _ _ _ Φ
  have h0 := hFamily k F Φ 0
  have hK := hFamily k F Φ Φ.K
  rw [sub_zero, finrank_riemann_roch_space_zero hN hI hC] at h0
  rw [sub_self, finrank_riemann_roch_space_zero hN hI hC] at hK
  have hd : (0 : Divisor2 k F).indexWeight = 0 := by unfold Divisor2.indexWeight; simp
  rw [hd] at h0
  push_cast at h0 hK
  linarith

end ArithmeticCore.ValuedFunctionFields
