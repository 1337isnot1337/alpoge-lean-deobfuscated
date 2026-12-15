/- Reading edition
An assembly lemma that combines approximation, quadratic form and growth inputs to derive
a packaged block bound for a valued function field configuration.
-/

import P.Arithmetic.D.DependencyStatementsForAutomorphismBounds
import P.Arithmetic.N.NegLogAndOrthonormalSpanLemmas

noncomputable section

namespace ArithmeticCore.ValuedFunctionFields.CurveAutomorphisms

open Module Finset
open scoped NNReal Classical

theorem block_bound_assembly_statement : SectionDropGoal := by
  intro hA hAg pairSumForm hDAux hC hP hD L Ω F _ _ _ _ _ _ t hb hg C r d₀ d a₀ a hs hPowLe e he b
  obtain ⟨hu, ⟨w, hw, hwu⟩, -⟩ := (hA.mean L Ω t hb).exists_local_uniformizer_pow_factorization C.N b
  obtain ⟨q, c, hq⟩ := pairSumForm L Ω F t hb hg C b (r + 1) (by have := hs.card; omega)
  obtain ⟨p0, hδ, ht, hpProp⟩ := hAg L Ω F t hb hg C hPowLe b _ q c hq
  have hdr := hDAux L Ω F t hb hg C b _ q c hq
  have hDInst := hD L Ω F t hb hg C r d₀ d a₀ a hs b q e c hq he
  obtain ⟨hCBound, hCEst, -⟩ := hC L Ω t hb C.N b d₀ hs.scaledDerivation.1 hs.scaledDerivation.2 w hw hwu
  have hSumNonneg : 0 ≤ ∑ j, size2 (b.1 (c j)) := sum_nonneg fun j _ => (hq.size j).1
  have hExpForm : ∀ x : Ω, x ≠ 0 → (b.1 x : ℝ) = Real.exp (-size2 (b.1 x)) := fun x hx => by
    rw [size2, neg_neg, Real.exp_log]
    exact_mod_cast pos_iff_ne_zero.2 ((Valuation.ne_zero_iff _).2 hx)
  have hw0 : w ≠ 0 := by
    rintro rfl
    rw [map_zero, neg_log_zero] at hwu
    exact hu.ne hwu
  have key : ∀ (x : Ω) (s : ℝ), x ≠ 0 → size2 (b.1 x) ≤ s → ∀ y (n : ℝ≥0), b.1 (x / d₀ w * y) ≤ n →
      (b.1 y : ℝ) ≤ Real.exp (heightCorrection C.N b + s) * n := fun x s hx hxs y n h => by
    have e1 : y = d₀ w / x * (x / d₀ w * y) := by field_simp
    rw [e1, map_mul, NNReal.coe_mul]
    refine mul_le_mul ?_ (by exact_mod_cast h) (by positivity) (by positivity)
    rw [map_div₀, NNReal.coe_div, hExpForm _ hCBound, hExpForm _ hx, ← Real.exp_sub, hCEst]
    exact Real.exp_le_exp.2 (by linarith)
  by_cases hG : C.Good b
  · rw [if_pos hG] at hDInst
    refine ⟨p0 _ (by linarith), by linarith, fun y hy => ?_⟩
    have := (hP L Ω F t hb hg C r d₀ d a₀ a hs b w hw hwu y hy).1
    rw [if_pos hG] at this
    rw [add_sub_assoc]
    exact key 1 _ one_ne_zero (by rw [map_one, neg_log_one]; linarith) _ _ this
  · rw [if_neg hG] at hDInst
    obtain ⟨p1, h2⟩ := hpProp hG
    refine ⟨p1 _ hDInst, by linarith, fun y hy => ?_⟩
    have := (hP L Ω F t hb hg C r d₀ d a₀ a hs b w hw hwu y hy).1
    rw [if_neg hG] at this
    rw [add_sub_assoc]
    exact key w _ hw0 (by linarith) _ _ this

end ArithmeticCore.ValuedFunctionFields.CurveAutomorphisms
