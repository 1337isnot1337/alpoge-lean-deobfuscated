/- Reading edition
Combines embedding, refinement, local and existence hypotheses with the dimension step to
prove a further dimension-counting statement for function-field data.
-/

import P.SurfaceInequalities.H.HeightVolumeStatementsAndReductions
import P.SurfaceInequalities.V.VolumeAndDivisorBasicLemmas

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.budget7

open Module ValuedFunctionFields IntermediateField MvPolynomial
open scoped NNReal Classical Pointwise MonomialOrder

theorem local_degree_bound_of_intersection : DimensionStep := by
  intro ⟨hC, hA⟩ hEmb L Ω K _ _ _ _ _ t x ht hx B hB F _ _ _ _ _ y hy E l hL N hP
  have hd := hL.deg N hP.1
  have hg : 2 * (genus2 Ω F : ℤ) ≤ (E N).indexWeight := by have := hP.2; rw [hd] at this; exact_mod_cast this
  refine ⟨by rw [fiberEulerCharacteristic, hd]; exact_mod_cast hC.weightData Ω F _ (by omega), fun ν U hI => ?_⟩
  have key : ∀ (b : NormalizedPlace L t), ∀ a ∈ U, a ∈ riemannRochSpace2 Ω (E N) ∧
      ∀ P : Place5 Ω F, b.1 (P.val (a * P.uniformizer5 ^ E N P)) ≤ l N P b * ν b a := fun b a ha => by
    by_cases h0 : a = 0
    · refine ⟨h0 ▸ zero_mem _, fun P => ?_⟩
      rw [h0, zero_mul, ← map_zero (algebraMap Ω F), P.valuation_algebraMap_eq_one3 hC.existence3 hC.dualSpan hC.valZero hC.valMul]
      simp
    obtain ⟨c, c0, hc⟩ := exists_scalar_eq_norm (hI.1.1 b) ha h0
    obtain ⟨h1, h2⟩ := hL.val N hP.1 b (c⁻¹ • a) fun V hV => hI.2 b V hV _ (U.smul_mem _ ha) (by
      rw [norm_smul4 (hI.1.1 b) _ ha, ← hc, map_inv₀, inv_mul_cancel₀ (by simpa using c0)])
    refine ⟨by simpa [c0] using (riemannRochSpace2 Ω (E N)).smul_mem c h1, fun P => ?_⟩
    have e : a * P.uniformizer5 ^ E N P = algebraMap Ω F c * (c⁻¹ • a * P.uniformizer5 ^ E N P) := by
      rw [← mul_assoc, ← Algebra.smul_def, smul_inv_smul₀ c0]
    rw [e, P.val_mul50 hC.existence3 hC.dualSpan hC.valZero hC.valMul (P.ordGe_zero_algebraMap hC.valZero c) (order_nonneg_of_mem hC h1 P),
      P.valuation_algebraMap_eq_one3 hC.existence3 hC.dualSpan hC.valZero hC.valMul, map_mul, hc, mul_comm]
    exact mul_le_mul' (h2 P) le_rfl
  obtain ⟨b₀, -⟩ := hEmb L Ω t ht ⊤ fun _ => ValuationSubring.mem_top _
  exact ⟨fun a ha => (key b₀ a ha).1, fun b a ha => (key b a ha).2⟩

theorem dimension_step_assembly : WeightedChartVolumeReduction := by
  intro ⟨hC, hA⟩ hEmb hLocal hExistence2 hUSpec L Ω K _ _ _ _ _ t x ht hx B hB F _ _ _ _ _ y hy Y ι _ _ _ _ Λ p N ν U hG hI
  obtain ⟨E, l, hL⟩ := hExistence2 L Ω K t x ht hx B hB F y hy
  have hD := hUSpec L Ω K t x ht hx B hB F y hy E l hL
  obtain ⟨b₀, -⟩ := hEmb L Ω t ht ⊤ fun _ => ValuationSubring.mem_top _
  obtain ⟨ν', U', e1, e2, h⟩ := hLocal L Ω t ht Y F ι ν U p hI.1 fun φ hφ h0 => by
    by_contra hn
    obtain ⟨c, c0, hc⟩ := exists_scalar_eq_norm (hI.1.1 b₀) hφ hn
    have := hI.2 b₀ ⊤ (fun _ _ => ValuationSubring.mem_top _) _ (U.smul_mem c⁻¹ hφ) (by
      rw [norm_smul4 (hI.1.1 b₀) _ hφ, ← hc, map_inv₀, inv_mul_cancel₀ (by simpa using c0)])
    have := (hG ⊤ over_top _ this).1 fun i => by rw [map_smul, h0, smul_zero]
    exact hn (by simpa [c0] using this)
  have hPhiSpec : ∀ i, NormBallContained (boundedElements F (N i)) (ν' i) (U' i) := fun i => ⟨(h i).1, fun b V hV a ha hn => by
    obtain ⟨φ, m1, hPhiBound, rfl, hMulLe⟩ := (h i).2.2 b a ha
    exact (hG V hV.over φ (hI.2 b V hV φ m1 (hMulLe ▸ hn))).2 i hPhiBound⟩
  refine ⟨ν', U', e1, e2, fun i => ⟨hPhiSpec i, (h i).2.1⟩, fun hP => ?_⟩
  have le : ∀ i, (finrank Ω (U' i) : ℝ) ≤ fiberEulerCharacteristic t y B (N i) := fun i => by
    have := hC.finiteDim Ω F (E (N i))
    rw [← (hD _ (hP i)).1]
    exact_mod_cast Submodule.finrank_mono ((hD _ (hP i)).2 _ _ (hPhiSpec i)).1
  rw [e1]
  push_cast
  exact ⟨Finset.sum_le_sum fun i _ => le i, fun e i =>
    (Finset.sum_eq_sum_iff_of_le fun i _ => le i).mp e i (Finset.mem_univ i)⟩

end ArithmeticCore.BogomolovMiyaokaYauTheory.budget7
