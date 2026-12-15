/- Reading edition
Establishes the nonarchimedean spread shift input from the finite orbit Jacobian condition
using an explicit factorial-power constant.
-/

import P.SurfaceInequalities.B.BmyEffectiveInputStatements
import P.SurfaceInequalities.E.EvaluationDeterminantBasisChange

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.ActiveKeysBounded.Statement4

open Module ValuedFunctionFields NumberField Coordinates4 TangentFrame HodgeIndexProperty Vojta
open scoped Classical

theorem nonarch_spread_shift_of_jacobian (G : HodgeIndexProperty.ArithmeticPrerequisites) : NonarchimedeanSpreadShift := by
  refine ⟨fun p => (((33 * p.2 ^ 2).factorial ^ (33 * p.2 ^ 2 + 1)) ^ 3 * p.2.factorial ^ (p.2 ^ 2 * 32 + 1)) ^ dim p.1 32,
    by unfold dim; fun_prop, fun g N₀ => ?_⟩
  have fl := nonarch_integrality_step_holds G.val G.valuation2 (branch_taylor_bound_step_holds G.saturated_of_lift_base G.val G.valuationData3.eq progression_interpolation_holds)
  obtain ⟨c, hc⟩ : ∃ c : ℕ, c = (33 * N₀ ^ 2).factorial ^ (33 * N₀ ^ 2 + 1) := ⟨_, rfl⟩
  obtain ⟨c', hc'⟩ : ∃ c : ℕ, c = N₀.factorial ^ (N₀ ^ 2 * 32 + 1) := ⟨_, rfl⟩
  have c0 : c ≠ 0 := hc ▸ pow_ne_zero _ (Nat.factorial_ne_zero _)
  have hCNeZero : c' ≠ 0 := hc' ▸ pow_ne_zero _ (Nat.factorial_ne_zero _)
  refine ⟨(c ^ 3 * c') ^ dim g 32, by rw [hc, hc'], by positivity, fun F K _ _ _ _ _ _ n C X s b v y hP hVol hS a ha => ?_⟩
  have hN := Nat.le_self_pow two_ne_zero N₀
  have one : ∀ (w : ℕ) φ, 0 < w → w ≤ 32 → φ ∈ X.R w 0 ∧ CoordinateFamily v X b (33 * N₀ ^ 2) w φ → (c : Qbar) • φ ∈ X.R w 0 ∧
      ∀ V : ValuationSubring K, LiesOverAbsoluteValue V v → ∃ d ∈ V, ∃ u ∈ Finset.univ.image fun i => X.x - algebraMap Qbar K (b i),
        (c : Qbar) • φ = d * (X.D u / u) ^ w := fun w φ h0 h1 h => ⟨Submodule.smul_mem _ _ h.1, fun V hV => by
    obtain ⟨i, hi⟩ := fl N₀ _ w K X s b hP.branch hP.le (by nlinarith) h0 v hVol φ h.1 h.2 V hV
    have hD : X.D (X.x - algebraMap Qbar K (b i)) = 1 := by rw [map_sub, X.hD, X.D.map_algebraMap, sub_zero]
    have hu : X.x - algebraMap Qbar K (b i) ≠ 0 := fun e => by simp [e] at hD
    refine ⟨_, hi, _, Finset.mem_image.2 ⟨i, Finset.mem_univ _, rfl⟩, ?_⟩
    rw [hD, mul_assoc, ← mul_pow, mul_one_div_cancel hu, one_pow, mul_one, Algebra.smul_def, map_natCast, hc]
    push_cast
    rfl⟩
  obtain ⟨e, γ, he, hγ, hy⟩ := hS (fun i => (c : Qbar) • a i) _ fun i => ⟨one 7 _ (by omega) (by omega) (ha i).1,
    one 7 _ (by omega) (by omega) (ha i).2.1, one 17 _ (by omega) (by omega) (ha i).2.2⟩
  have q0 : (c : Qbar) ≠ 0 := Nat.cast_ne_zero.2 c0
  have p0 := v.pos q0
  have p1 : 0 < v c' := v.pos (Nat.cast_ne_zero.2 hCNeZero)
  have hw : (fun i => wronskian7 X (a i)) = fun i => ∑ j, (((c : Qbar) ^ 3)⁻¹ • γ) i j • e j := funext fun i => by
    simp only [Matrix.smul_apply, smul_assoc, ← Finset.smul_sum, ← hγ]
    rw [eq_inv_smul_iff₀ (pow_ne_zero 3 q0)]
    simp only [wronskian7, Prod.smul_fst, Prod.smul_snd, Derivation.map_smul]
    simp only [Algebra.smul_def, map_pow]
    ring
  refine evaluation_det_sup_le (Real.exp_pos _).le one_pos.le fun Q hQ => ?_
  have h := (G.branchEstimate K X s b hP.branch v 32 _ e 1 (v c')⁻¹ (by omega) (by positivity) (fun j => (he j).1)
    (fun i Q hQ ρ hρ hb => by
      have h := G.valuationData3.fin K X s b hP.branch v N₀ 32 hVol (le_self_add.trans hP.le) _ (he i).1 (he i).2 Q hQ ρ hρ hb
      simp only [Matrix.one_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
      rwa [← one_div, le_div_iff₀' p1, hc', Nat.cast_pow, map_pow]) Q hQ).2 hVol
  rw [Matrix.det_one, map_one, one_mul] at h
  rw [hw, weighted_eval_det_change_basis G.saturated_of_lift_base G.valuationData3.eq hP.branch v (w := 32) (by omega) (fun j => (he j).1) _ hQ, Matrix.det_smul, Real.exp_add,
    Real.exp_log (v.pos (Nat.cast_ne_zero.2 (by positivity)))]
  simp only [Nat.cast_pow, Nat.cast_mul, map_mul, map_pow, map_inv₀, Fintype.card_fin]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h (by positivity)) (by positivity)).trans
    (hy.trans_eq' ?_)
  rw [mul_pow, inv_pow, inv_pow]
  field_simp

end ArithmeticCore.BogomolovMiyaokaYauTheory.ActiveKeysBounded.Statement4

namespace ArithmeticCore.Vojta

open BogomolovMiyaokaYauTheory BogomolovMiyaokaYauTheory.HodgeIndexProperty

theorem nonarch_spread_shift_proof : SpreadShiftReduction := ActiveKeysBounded.Statement4.nonarch_spread_shift_of_jacobian

end ArithmeticCore.Vojta
