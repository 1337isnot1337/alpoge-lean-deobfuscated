/- Reading edition
Derives from the ground axioms and local ring existence a statement about the parameter
product attached to each branch pair, using the leading-entry and difference conditions
supplied by the model's parametrization data.
-/

import P.Arithmetic.S.SemistableReductionStepStatements
import P.Arithmetic.G.GaussPointAndNodeFiberLemmas

noncomputable section

namespace ArithmeticCore.ValuedFunctionFields.SemistableReduction2

open Module
open scoped NNReal Classical

theorem pair_parameter_product_of_ground : BalancedValuationStep := by
  intro G K L Ω F _ _ _ _ _ _ t hB X b S M hM β hβ
  obtain ⟨c0, hc0Mem, hc0Prop, hxy⟩ := (hM.par β).2.2 hβ
  have v2 : M.v (S.other4 β).1 (M.par β) = b.1 c0 := by
    rw [← hM.ext (S.other4 β).1, ← hxy, map_mul, (K.coord L Ω F t hB X b S M hM _).2.2.1, mul_one]
  have nz : ∀ {c : Ω}, c ≠ 0 → b.1 c ≠ 0 := fun h => (map_ne_zero _).mpr h
  have sq : ∀ c, c ≠ 0 → 2 * size2 (b.1 c) = M.branchLength β → b.1 c ^ 2 = b.1 c0 := fun c hc h => by
    rw [GaussianRayAgreement.branchLength, v2, ← Nat.cast_two, ← neg_log_pow] at h
    exact le_antisymm ((negLog_le_iff (nz hc0Mem) (pow_ne_zero _ (nz hc))).mp h.ge)
      ((negLog_le_iff (pow_ne_zero _ (nz hc)) (nz hc0Mem)).mp h.le)
  have mid : ∀ c, c ≠ 0 → 2 * size2 (b.1 c) = M.branchLength β → M.IsAdmissibleScale b.1 β c := fun c hc h => by
    have c1 : b.1 c < 1 := by rwa [← sq c hc h, pow_lt_one_iff two_ne_zero] at hc0Prop
    refine ⟨c1, fun _ => ?_⟩
    rw [v2, ← sq c hc h, pow_two]
    exact mul_lt_of_lt_one_left (pos_iff_ne_zero.mpr (nz hc)) c1
  refine ⟨?_, mid, ?_, ?_⟩
  · obtain ⟨c, rfl⟩ := hB.exists_pow_eq2 c0 two_pos
    exact ⟨c, fun h => hc0Mem (by simp [h]), by rw [GaussianRayAgreement.branchLength, v2, map_pow, neg_log_pow, Nat.cast_two]⟩
  · rintro m m' ⟨c, hc, h1, h2⟩ ⟨c', hc', hFirstEq, h2'⟩
    obtain ⟨m₀, -, hu⟩ := K.middle L Ω F t hB X b S M hM β c hc (mid c hc h1)
    exact (hu c m rfl h2).trans (hu c' m' ((pow_left_inj₀ zero_le zero_le two_ne_zero).mp
      ((sq c' hc' hFirstEq).trans (sq c hc h1).symm)) h2').symm
  · rintro m ⟨c, hc, h1, h2, h3⟩
    refine ⟨c, hc, h1.trans ((K.coord L Ω F t hB X b S M hM β).2.2.2 hβ).2.symm, ?_, M.local_ring_swap_eq β ▸ h3⟩
    have cF : algebraMap Ω F c ≠ 0 := (map_ne_zero _).mpr hc
    have x0 : M.par β ≠ 0 := fun h => h2.ne_zero8 (by rw [h, zero_div])
    rw [show M.par (S.other4 β) / algebraMap Ω F c = (c0 / c ^ 2) • (M.par β / algebraMap Ω F c)⁻¹ by
      rw [Algebra.smul_def, map_div₀, ← hxy, map_pow]
      field_simp]
    exact h2.inv2.smul_of_unit (by rw [map_div₀, map_pow, sq c hc h1, div_self (nz hc0Mem)])

end ArithmeticCore.ValuedFunctionFields.SemistableReduction2
