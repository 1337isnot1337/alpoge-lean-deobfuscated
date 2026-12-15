/- Reading edition
Uses the cone structure to study a set of real values indexed by cone elements and
positive natural multiples.
-/

import P.Arithmetic.B.BoundedFunctionSpacesAndDimensionLemmas
import P.Arithmetic.F.FactorialDimensionLimit

noncomputable section

namespace ArithmeticCore.CurveModuli.ResidueCriterionForApproximation

open ValuedFunctionFields IntermediateField Module Set
open scoped NNReal Classical

theorem real_bound_of_cone_multiples : VolumeGrowthStep := by
  intro G _ C hStruct r l X w P hP N hN c hc he
  have co := w.toAdditiveConePair
  let S : Set ℝ := {x | ∃ A ∈ C, ∃ k : ℕ, 0 < k ∧ k • (P - N) - A ∈ hStruct ∧ x = l A A / k ^ (r + 1)}
  have hb : BddAbove S := ⟨l P P, by
    rintro _ ⟨A, hA, k, hk, h, rfl⟩
    have h1 : k • P - A ∈ hStruct := by convert co.add_mem5 _ h _ (co.nsmul_mem_ordering (co.sub hN) k) using 1; module
    have h2 := w.mono A hA _ (co.nsmul_mem_of_pos hP hk) A hA _ (co.nsmul_mem_of_pos hP hk) h1 h1
    rwa [w.hom P hP P hP k k hk hk, ← pow_succ, ← div_le_iff₀' (by positivity)] at h2⟩
  have hX : l X X / c ^ (r + 1) ∈ S := ⟨X, w.mem, c, hc, he, rfl⟩
  have h0 : 0 < sSup S := (div_pos (w.pos X w.mem X w.mem) (by positivity)).trans_le (le_csSup hb hX)
  refine ⟨sSup S, h0, fun η hη => ?_, fun A hA B hB k hk h => ?_⟩
  · obtain ⟨_, ⟨A, hA, k, hk, h, rfl⟩, h1⟩ := exists_lt_of_lt_csSup ⟨_, hX⟩ (sub_lt_self (sSup S) hη)
    exact ⟨A, hA, k, hk, h, (le_div_iff₀ (by positivity)).1 h1.le⟩
  by_contra! hWitness
  obtain ⟨θ, h1, h2⟩ := exists_between hWitness
  obtain ⟨n₀, h3⟩ := Continuous2.eventually_inv_nat_lt (f := fun x => sSup S * (k + c * x) ^ (r + 1)) (by fun_prop) (θ := θ) (by simpa)
  obtain ⟨n, hn, -, A', hA', h4, h5⟩ := w.determinantNorm A hA B hB θ (le_trans (by positivity) h1.le) h2 n₀
  obtain ⟨hFirstPart, h7⟩ := h3 n hn
  have hLeSup := le_csSup hb ⟨A', hA', n * k + c, by omega,
    by convert co.add_mem5 _ (co.add_mem5 _ (co.nsmul_mem_ordering h n) _ he) _ h4 using 1; module, rfl⟩
  have hDivEq : (k + c * (n : ℝ)⁻¹) = (n * k + c) / n := by field_simp
  rw [hDivEq, div_pow, ← mul_div_assoc, div_lt_iff₀ (pow_pos hFirstPart _)] at h7
  rw [div_le_iff₀ (by positivity)] at hLeSup
  push_cast at hLeSup
  linarith

end ArithmeticCore.CurveModuli.ResidueCriterionForApproximation
