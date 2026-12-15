/- Reading edition
Shows the space of the zero divisor is the constants with dimension one, then derives the
dimensions of pluricanonical spaces from the canonical degree 2g − 2.
-/

import P.SurfaceInequalities.U.UltraproductTransferInterface
import P.Arithmetic.F.FrameDerivationAtUniformizer

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.HasBoundedFibers

open Module ValuedFunctionFields

namespace RiemannRochDimension

variable {k K : Type} [Field k] [Field K] [Algebra k K] [IsCurveFunctionField k K]

theorem space_zero_eq_span_one (L : FunctionFieldInputs) : riemannRochSpace2 k (0 : Divisor2 k K) = Submodule.span k {(1 : K)} := by
  apply le_antisymm
  · intro f hf
    rw [L.spaceMono k K] at hf
    obtain ⟨c, rfl⟩ := L.liftBound2 k K f fun P => by simpa using hf P
    rw [Algebra.algebraMap_eq_smul_one]
    exact Submodule.smul_mem _ c (Submodule.mem_span_singleton_self 1)
  · rw [Submodule.span_le, Set.singleton_subset_iff]
    simpa using const_mem_rrSpace_zero (F := K) L.spaceMono L.valZero (1 : k)

theorem finrank_zero_divisor_space (L : FunctionFieldInputs) : finrank k (riemannRochSpace2 k (0 : Divisor2 k K)) = 1 := by
  rw [space_zero_eq_span_one L]
  exact finrank_span_singleton one_ne_zero

end RiemannRochDimension

open RiemannRochDimension in
theorem dimension_step : DimensionStep := by
  intro L k K _ _ _ _ X w hg
  have hK : X.K.indexWeight = 2 * (genus2 k K : ℤ) - 2 := L.degreeAdd k K X
  refine ⟨?_, ?_, ?_⟩
  · exact L.finiteDim k K _
  · rintro rfl
    have h := L.degreeMul k K X X.K
    rw [sub_self, finrank_zero_divisor_space L, hK] at h
    have h1 : finrank k (riemannRochSpace2 k X.K) = genus2 k K := by omega
    unfold Frame.R
    have e : ((1 : ℕ) : ℤ) • X.K + 0 = X.K := by
      ext P
      simp
    rw [e]
    exact h1
  · intro hw
    have hDegCanonical : ((w : ℤ) • X.K + 0).indexWeight = w * (2 * (genus2 k K : ℤ) - 2) := by
      rw [add_zero, Divisor2.degree_zsmul, hK]
    have hlt : 2 * (genus2 k K : ℤ) - 2 < ((w : ℤ) • X.K + 0).indexWeight := by
      rw [hDegCanonical]
      have hg' : (2 : ℤ) ≤ genus2 k K := by exact_mod_cast hg
      have hw' : (2 : ℤ) ≤ w := by exact_mod_cast hw
      nlinarith
    have h := L.weightData k K _ hlt
    rw [hDegCanonical] at h
    unfold Frame.R
    have e : ((dim (genus2 k K) w : ℕ) : ℤ) = (2 * w - 1) * (genus2 k K - 1) := by
      unfold dim
      push_cast [Nat.cast_sub (by omega : 1 ≤ 2 * w), Nat.cast_sub (by omega : 1 ≤ genus2 k K)]
      ring
    have : (finrank k (riemannRochSpace2 k ((w : ℤ) • X.K + 0)) : ℤ) = (dim (genus2 k K) w : ℕ) := by
      rw [h, e]
      ring
    exact_mod_cast this

end ArithmeticCore.BogomolovMiyaokaYauTheory.HasBoundedFibers
