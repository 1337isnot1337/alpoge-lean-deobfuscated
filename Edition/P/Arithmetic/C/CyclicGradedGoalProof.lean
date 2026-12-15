/- Reading edition
Proves the cyclic graded goal for a root of unity power by showing the relevant power
equals one and propagating finiteness from the eigen hypothesis.
-/

import P.Arithmetic.D.DependencyStatementsForAutomorphismBounds

noncomputable section

namespace ArithmeticCore.ValuedFunctionFields.CurveAutomorphisms

open Module Finset
open scoped NNReal Classical

theorem cyclic_graded_goal_holds : CyclicGradedGoal := by
  rintro hE L V _ _ _ _ ζ T o W h ⟨m, rfl⟩ ind hT
  have := h.fin
  have hη : (ζ ^ m) ^ (o + 2) = 1 := by rw [← pow_mul, mul_comm, h.prim.pow_eq_one]
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective _ (LinearMap.ker_eq_bot.2 ind.dfinsupp_lsum_injective)
  let Λ : End L V := DFinsupp.lsum ℕ (fun i => (ζ ^ m) ^ i.val • (W i).subtype) ∘ₗ g
  have hΛ : ∀ i, ∀ v ∈ W i, Λ v = (ζ ^ m) ^ i.val • v := fun i v hWitness => by
    have : g v = DFinsupp.single i ⟨v, hWitness⟩ := by simpa using LinearMap.congr_fun hg (DFinsupp.single i ⟨v, hWitness⟩)
    simp [Λ, this]
  have key : ∀ v ∈ ⨆ i, W i, Λ v ∈ ⨆ i, W i ∧ Λ (T v) = ζ ^ m • T (Λ v) ∧ (Λ ^ (o + 2)) v = v := fun v hWitness => by
    induction hWitness using Submodule.iSup_induction' with
    | mem i v hWitness =>
      refine ⟨hΛ i v hWitness ▸ Submodule.smul_mem _ _ (Submodule.mem_iSup_of_mem i hWitness), ?_, ?_⟩
      · rw [hΛ _ _ (hT i v hWitness), hΛ i v hWitness, map_smul, smul_smul, ZMod.val_add, ← pow_eq_pow_mod _ hη,
          show (1 : ZMod (o + 2)).val = 1 from rfl, pow_succ']
      · have : ∀ k : ℕ, (Λ ^ k) v = ((ζ ^ m) ^ i.val) ^ k • v := fun k => by
          induction k with
          | zero => simp
          | succ k ih => rw [pow_succ', End.mul_apply, ih, map_smul, hΛ i v hWitness, smul_smul, pow_succ]
        rw [this, pow_right_comm, hη, one_pow, one_smul]
    | zero => simp
    | add v w _ _ a b => simp only [map_add, smul_add, a.2, b.2, and_self, and_true, add_mem a.1 b.1]
  generalize ⨆ i, W i = U at *
  have step : ∀ j, eigenspaceDim ζ T U (j + m) ≤ eigenspaceDim ζ T U j := fun j =>
    LinearMap.finrank_le_finrank_of_injective (f := Λ.restrict fun v hWitness => ⟨(key v hWitness.1).1,
      End.mem_eigenspace_iff.2 (smul_right_injective V (pow_ne_zero m (h.prim.ne_zero h.pos.ne')) (by
        simp only [← (key v hWitness.1).2.1, End.mem_eigenspace_iff.1 hWitness.2, map_smul, smul_smul, pow_add, mul_comm]))⟩)
      fun v w e => Subtype.ext (by
        rw [← (key _ v.2.1).2.2, ← (key _ w.2.1).2.2, pow_succ, End.mul_apply, End.mul_apply]
        exact congrArg _ (congrArg Subtype.val e))
  have steps : ∀ i j, eigenspaceDim ζ T U (i * m + j) ≤ eigenspaceDim ζ T U j := fun i j => by
    induction i with
    | zero => simp
    | succ i ih => rw [Nat.succ_mul, add_right_comm]; exact (step _).trans ih
  have hPeriodic : ∀ i ∈ range (o + 2), ∀ j, eigenspaceDim ζ T U (i * m + j) = eigenspaceDim ζ T U j := fun i hi j =>
    (steps i j).antisymm (le_of_eq_of_le (by
      rw [← add_assoc, ← add_mul, Nat.sub_add_cancel (mem_range.1 hi).le, eigenspaceDim, eigenspaceDim, pow_add, h.prim.pow_eq_one,
        one_mul]) (steps (o + 2 - i) _))
  have cut : ∀ (f : ℕ → ℝ) n, ∑ j ∈ range (n * m), f j = ∑ i ∈ range n, ∑ a ∈ range m, f (i * m + a) := fun f n => by
    induction n with
    | zero => simp
    | succ n ih => rw [Nat.succ_mul, sum_range_add, ih, sum_range_succ]
  have m0 : (0 : ℝ) < m := Nat.cast_pos.2 (Nat.pos_of_mul_pos_left h.pos)
  have low : ∑ i ∈ range (o + 2), (i : ℝ) * ((∑ a ∈ range m, (eigenspaceDim ζ T U a : ℝ)) / (o + 2)) ≤
      eigenAge ((o + 2) * m) ζ T U := by
    rw [eigenAge, cut]
    refine sum_le_sum fun i hi => ?_
    rw [sum_div, mul_sum]
    refine sum_le_sum fun a _ => ?_
    rw [hPeriodic i hi, ← mul_div_assoc, mul_comm, mul_div_assoc, ← mul_div_mul_right _ _ m0.ne']
    push_cast
    gcongr
    exact le_add_of_nonneg_right (Nat.cast_nonneg a)
  have s1 := congrArg (Nat.cast (R := ℝ)) (sum_range_id_mul_two (o + 2))
  rw [← (hE L V _ ζ T U h).1, Nat.cast_sum, cut, sum_congr rfl fun i hi => sum_congr rfl fun a _ => by rw [hPeriodic i hi],
    sum_const, card_range, nsmul_eq_mul]
  push_cast at s1 ⊢
  rw [← sum_mul, eq_div_of_mul_eq two_ne_zero s1] at low
  have s0 : 0 ≤ ∑ a ∈ range m, (eigenspaceDim ζ T U a : ℝ) := by positivity
  generalize ∑ a ∈ range m, (eigenspaceDim ζ T U a : ℝ) = S at *
  rw [show ((o : ℝ) + 2) * (o + 1) / 2 * (S / (o + 2)) = (o + 1) * S / 2 by field_simp] at low
  linarith [mul_nonneg (Nat.cast_nonneg o) s0]

end ArithmeticCore.ValuedFunctionFields.CurveAutomorphisms
