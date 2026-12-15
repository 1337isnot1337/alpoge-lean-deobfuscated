/- Reading edition
Shows that a matrix entrywise within valuation below one of the identity has inverse rows
with integral coefficients, then assembles a conditional bound through shifted vertex
products.
-/

import P.SurfaceInequalities.L.LocalEstimateStatementCatalog

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.Loc

open Module ValuedFunctionFields Val
open scoped NNReal Classical

theorem exists_integral_row_inverse {Ω ι : Type} [Field Ω] [Fintype ι] (b : Valuation Ω ℝ≥0) (m : Matrix ι ι Ω)
    (h : ∀ i j, b (m i j - if j = i then 1 else 0) < 1) (i : ι) :
    ∃ c : ι → Ω, (∀ k, b (c k) ≤ 1) ∧ ∀ j, ∑ k, c k * m k j = if j = i then 1 else 0 := by
  have key : ∀ c : ι → Ω, ∃ j, ∀ k, b (c k) ≤ b (m.vecMulLinear c j) := fun c => by
    obtain ⟨j, -, hj⟩ := Finset.exists_max_image Finset.univ (fun k => b (c k)) ⟨i, Finset.mem_univ _⟩
    refine ⟨j, fun k => (hj k (Finset.mem_univ _)).trans ?_⟩
    by_cases h0 : b (c j) = 0
    · simp [h0]
    refine (b.map_eq_of_sub_lt ?_).ge
    have : m.vecMulLinear c j - c j = ∑ k, c k * (m k j - if j = k then 1 else 0) := by
      simp [mul_sub, Matrix.vecMul, dotProduct]
    rw [this]
    refine b.map_sum_lt h0 fun k _ => ?_
    rw [map_mul]
    exact (mul_le_mul_left (hj k (Finset.mem_univ _)) _).trans_lt
      (mul_lt_of_lt_one_right (pos_iff_ne_zero.mpr h0) (h k j))
  obtain ⟨c, hc⟩ := LinearMap.injective_iff_surjective.mp ((injective_iff_map_eq_zero m.vecMulLinear).mpr
    fun c hc => funext fun k => by
      obtain ⟨j, hj⟩ := key c
      simpa [hc] using hj k) fun j => if j = i then 1 else 0
  obtain ⟨j, hj⟩ := key c
  refine ⟨c, fun k => (hj k).trans ?_, fun j => congrFun hc j⟩
  rw [hc]
  dsimp only
  split_ifs <;> simp

theorem shifted_vertex_product_bound : AdmissibleZetaStep := by
  intro T hb hI h1 h2 L Ω F _ _ _ _ _ _ t₀ hB hg X b S M hM hS n hn E hE β hβ
  have hBase := hb L Ω F t₀ hB X b S M hM.pre n
  choose l l1 hGenEval using fun γ : E => h1 L Ω F t₀ hB X b S M hM.pre γ.1 (Finset.mem_filter.mp (hE.1 γ.2)).1
  choose s s1 s2 using fun γ : E => (h2 L Ω F t₀ hB hg X b S M hM hS n).2.1 hn E hE.1
    (fun β h => (hE.2 β (hE.1 h)).mp h) fun β' => if β' = γ.1 then 1 else 0
  obtain ⟨c, c1, c2⟩ := exists_integral_row_inverse b.1 (fun i j : E => l j (s i * M.gen X j ^ n)) (fun i j => by
    have := (hGenEval j _ ((hBase.1 _).mp (s1 i) j)).1
    rw [show M.ev j (s i * M.gen X j ^ n) = _ from s2 i j j.2] at this
    by_cases h : j = i
    · simpa [h] using this
    · simpa [h, mt Subtype.ext h] using this) ⟨β, hβ⟩
  have m := hBase.2.2.1 (sum_mem_integral_span Finset.univ _ fun k _ => smul_mem_integral_span (c1 k) (subset_integralSpan (s1 k)))
  refine ⟨_, m, fun γ hγ => (hGenEval ⟨γ, hγ⟩ _ ((M.ring T.point_bound_inputs.saturated_of_lift_base γ).sub_mem ((hBase.1 _).mp m γ) (by
    split_ifs <;> simp))).2.mpr ?_⟩
  have := c2 ⟨γ, hγ⟩
  simp only [Finset.sum_mul, map_sub, map_sum, smul_mul_assoc, map_smul, smul_eq_mul, this, Subtype.mk.injEq]
  split_ifs <;> simp [l1]

end ArithmeticCore.BogomolovMiyaokaYauTheory.Loc
