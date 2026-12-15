/- Reading edition
Uses the mean property with stability and energy assumptions to derive a positivity-based
bound for an independent family of submodules.
-/

import P.SurfaceInequalities.U.UnitNormsAndMonomialOrderFacts
import P.SurfaceInequalities.I.InputStatementsForUniformityProof

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.budget7

open Module ValuedFunctionFields IntermediateField MvPolynomial
open scoped NNReal Classical Pointwise MonomialOrder

theorem independence_mean_bound : LatticePointFromInputs := by
  intro hB hS hE L Ω K _ _ _ _ _ t x ht hx Y _ _ Λ ν U hI hpos
  obtain ⟨hA, hIn⟩ := hI
  have hM := hB.2.mean L Ω t ht
  have hD := hB.2.degree L Ω t ht Y Y Y
  have hr : finrank Ω U ≠ 0 := by
    intro h0
    have hNormOne : ∀ b : NormalizedPlace L t, determinantNorm Ω (ν b) (base_proof U) = 1 := by
      intro b
      have : IsEmpty (Fin (finrank Ω U)) := by rw [h0]; infer_instance
      simp [determinantNorm]
    have h1 : avgLogCovolume ν U = 0 := by
      simp only [avgLogCovolume, hNormOne, neg_log_one]
      exact hM.linear2.map_zero10
    linarith
  have hNeBot : U ≠ ⊥ := by
    rintro rfl
    exact hr (finrank_bot Ω Y)
  have hRankPos : (0 : ℝ) < finrank Ω U := by exact_mod_cast Nat.pos_of_ne_zero hr
  have hq : 0 < avgLogCovolume ν U / finrank Ω U := div_pos hpos hRankPos
  obtain ⟨v, hvU, hSmallMem, hHeightLe⟩ := hD.small ν U (avgLogCovolume ν U / finrank Ω U / 2) hA hNeBot (by linarith)
  obtain ⟨hLineMem, -⟩ := hD.line ν U v hA hvU hSmallMem
  obtain ⟨a, ha0, hab⟩ :=
    hS L Ω t ht (fun b => size2 (ν b v)) hLineMem (by unfold vectorDegree at hHeightLe; linarith)
  refine ⟨a • v, smul_ne_zero ha0 hSmallMem, fun V hV => ?_⟩
  obtain ⟨b, hb⟩ := hE L Ω t ht (V.comap (algebraMap Ω K)) (fun c => hV c)
  refine hIn b V (fun c hc => hb c hc) (a • v) (U.smul_mem a hvU) ?_
  rw [norm_smul4 (hA.1 b) a hvU]
  have key : 0 ≤ size2 (b.1 a) + size2 (ν b v) := hab b
  by_cases h0 : ν b v = 0
  · simp [h0]
  have ha' : b.1 a ≠ 0 := (Valuation.ne_zero_iff _).2 ha0
  rw [← neg_log_mul ha' h0] at key
  rw [← not_lt]
  intro hlt
  have : 0 < Real.log ((b.1 a * ν b v : ℝ≥0) : ℝ) := Real.log_pos (by exact_mod_cast hlt)
  simp only [size2] at key
  linarith

end ArithmeticCore.BogomolovMiyaokaYauTheory.budget7
