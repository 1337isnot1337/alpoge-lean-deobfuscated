/- Reading edition
Proves the shift chain goal from norm mean degree axioms, using the averaging property for
scaled points and then handling each shifted chain condition separately.
-/

import P.Arithmetic.D.DependencyStatementsForAutomorphismBounds
import P.Arithmetic.R.ReductionMapsAndBranchLocalOrders

noncomputable section

namespace ArithmeticCore.ValuedFunctionFields.CurveAutomorphisms

open Module Finset
open scoped NNReal Classical

theorem shift_chain_goal_holds : ShiftChainGoal := by
  intro hA L Ω _ _ _ t hb N N' b
  have mulLeftLin := hA.mean L Ω t hb
  refine ⟨?_, fun e u ζ γ h k n c hc hn => ?_⟩
  · obtain ⟨hu, ⟨w, hw, hwu⟩, -⟩ := mulLeftLin.exists_local_uniformizer_pow_factorization N b
    obtain ⟨e, u, ζ, γ, h1, h2, h3, h4, h5, h6, h7, hAuxBound, -⟩ := mulLeftLin.components2 N N' b w hw hwu
    have : e * size2 (b.1 u) = b.positiveOrderInf N := by rw [← hwu, ← h2, map_pow, neg_log_pow]
    exact ⟨e, u, ζ, γ, h1, h3, ⟨pos_of_mul_pos_right (this ▸ hu) (Nat.cast_nonneg e), this⟩, h4, h5, h6, h7, hAuxBound⟩
  have hL : ∀ (g : Ω ≃ₐ[N.1] Ω) (x : L), g (algebraMap L Ω x) = algebraMap L Ω x := fun g x =>
    g.commutes ⟨_, N.1.algebraMap_mem (algebraMap L _ x)⟩
  have hk : ∀ k : ℕ, (∀ a, b.1 ((γ ^ k) a) = b.1 a) ∧ (γ ^ k) u = algebraMap L Ω (ζ ^ k) * u := fun k => by
    induction k with
    | zero => simp
    | succ k ih =>
      refine ⟨fun a => by rw [pow_succ', AlgEquiv.mul_apply, ← h.basisAction, ih.1], ?_⟩
      rw [pow_succ', AlgEquiv.mul_apply, ih.2, map_mul, hL, h.hGammaU, pow_succ, map_mul, mul_assoc]
  have hu : u ≠ 0 := by
    rintro rfl
    simpa [size2] using h.size.1
  have huAux := pow_ne_zero n hu
  have h0 := (Valuation.ne_zero_iff b.1).2 hc
  have hAtZero := (Valuation.ne_zero_iff b.1).2 huAux
  rw [← neg_log_pow, ← map_pow] at hn
  have h1 : b.1 (c / u ^ n) = 1 := by
    rw [map_div₀, le_antisymm ((negLog_le_iff hAtZero h0).1 hn.ge) ((negLog_le_iff h0 hAtZero).1 hn.le), div_self hAtZero]
  obtain ⟨a, rfl⟩ : ∃ a, c = a * u ^ n := ⟨c / u ^ n, by field_simp⟩
  rw [mul_div_cancel_right₀ _ huAux] at h1
  have ha : a ≠ 0 := left_ne_zero_of_mul hc
  obtain ⟨x, hx⟩ := mulLeftLin.residue b a h1.le
  have e1 : (γ ^ k) (a * u ^ n) / (a * u ^ n) - algebraMap L Ω (ζ ^ (k * n)) =
      algebraMap L Ω (ζ ^ (k * n)) * (((γ ^ k) (a - algebraMap L Ω x) - (a - algebraMap L Ω x)) / a) := by
    rw [map_mul, map_pow, (hk k).2, map_sub, hL, pow_mul, map_pow _ _ n, mul_pow]
    field_simp
    ring
  rw [e1, map_mul, map_div₀, h1, div_one]
  exact mul_lt_one_of_nonneg_of_lt_one_right (b.valuation_algebra_map_le_one12 _) zero_le
    (b.1.map_sub_lt (((hk k).1 _).trans_lt hx) hx)

end ArithmeticCore.ValuedFunctionFields.CurveAutomorphisms
