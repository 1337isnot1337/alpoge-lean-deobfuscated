/- Reading edition
Combines several imported hypotheses to prove a statement about valued fields, first
checking that every lifted constant from the base field has valuation at most one at each
place.
-/

import P.Arithmetic.F.FiniteSumAndChartLemmas
import P.Arithmetic.N.NodalVanishingPredicateAlgebra
import P.Arithmetic.F.FrameDerivationAtUniformizer

namespace ArithmeticCore.ValuedFunctionFields.GluingAndGenusBound

open Module Polynomial IntermediateField
open scoped NNReal Classical

theorem constant_lift_valuation_assembly : ClosureToolkitStep := by
  intro hC hP hG hHyp L Ω F _ _ _ _ _ _ b S V hb hV
  have cl : ∀ i (l : L), V.v i (mapConstant Ω l : F) ≤ 1 := fun i l => by rw [hV.ext]; exact hb.algebra_map_le_one l
  have hValRedIff : ∀ i f, IsGaussValuation2 b (V.v i) f ↔ V.v i f ≤ 1 ∧ ∀ l : L, V.red i f ≠ algebraMap L (S.K i) l := fun i f => by
    rw [(hG L Ω F b hb _ f).1 (hV.ext i)]
    refine and_congr_right fun hf => forall_congr' fun l => not_congr ?_
    rw [← hV.regularMem _ _ (hV.val_sub_le_one2 hf (cl i l)), hV.red_sub hf (cl i l), hV.chartRegular, sub_eq_zero]
  have hzValRed : ∀ i, IsGaussValuation2 b (V.v i) (V.z i) := fun i => (hValRedIff i _).2 ⟨(hV.frame i).1, fun l h => by
    have := (S.X i).hD
    rw [← (hV.frame i).2, h] at this
    simp at this⟩
  have ex : ∀ i, IsValueGroupPreservingExtension b (V.v i) := fun i => by
    have := (hC.poleDegree Ω F _ ((hG L Ω F b hb _ _).2 (hzValRed i)).2.2.1).1
    exact (hHyp L Ω F b hb _ _ (hzValRed i)).2.2 inferInstance
  have scale : ∀ i a, a ≠ 0 → ∃ c : Ω, V.v i (c • a) = 1 := fun i a ha => by
    obtain ⟨c, hc⟩ := (ex i).2 a
    exact ⟨c⁻¹, by rw [hV.val_smul3, map_inv₀, ← hc, inv_mul_cancel₀ (by simpa using ha)]⟩
  have const : ∀ i (c : Ω) (l : L), b (c - algebraMap L Ω l) < 1 →
      V.red i (algebraMap Ω F c) = algebraMap L (S.K i) l := fun i c l h => hV.reduce_algebraMap_of_close (hb.algebra_map_le_one l) h
  have hRedSmul : ∀ i (c : Ω) (l : L) a, b (c - algebraMap L Ω l) < 1 → V.v i a ≤ 1 → V.red i (c • a) = l • V.red i a :=
    fun i c l a h ha => by
      rw [Algebra.smul_def, hV.addLe _ _ _ (by rw [hV.ext]; exact hb.le_one_of_sub_algebra_map_lt_one h) ha, const i c l h,
        Algebra.smul_def]
  have sl : ∀ (β : S.ComponentPlace) a (c : Ω), V.v β.1 (c • a) = 1 → V.normalizedReductionOrder Ω β a = β.2.order3 (V.red β.1 (c • a)) := fun β a c h => by
    have h' := Classical.epsilon_spec (p := fun c : Ω => V.v β.1 (c • a) = 1) ⟨c, h⟩
    unfold ReductionData5.normalizedReductionOrder
    generalize Classical.epsilon (α := Ω) _ = e at h' ⊢
    have c0 : c ≠ 0 := by rintro rfl; simp at h
    have e1 : e • a = (e / c) • c • a := by rw [smul_smul, div_mul_cancel₀ _ c0]
    have h1 : b (e / c) = 1 := by rwa [e1, hV.val_smul3, h, mul_one] at h'
    obtain ⟨l, hl⟩ := hb.residue _ h1.le
    rw [e1, hRedSmul _ _ l _ hl h.le, Algebra.smul_def, β.2.order_const_mul hC.existence3 hC.valZero ((hb.val_eq_one_iff_residue_ne_zero hl).1 h1)]
  refine ⟨ex, hV.val_smul3, scale, hV.reduce_zero5, hV.red_one, fun i a => hV.reduce_neg2, fun i a a' => hV.red_sub,
    fun i a n h => hV.red_pow h n, fun i a => hV.red_inv, fun i J s a h => (hV.red_sum s a h).1,
    fun i J s a h => (hV.reduce_prod3 s a h).1, const, hRedSmul, fun i f p p' hf h => ?_, hValRedIff, hzValRed, sl, fun β a a' ha ha' => ?_,
    fun β c hc => ?_⟩
  · have hp : ∀ n : ℕ, V.v i (f ^ n) ≤ 1 := fun n => by rw [map_pow]; exact pow_le_one₀ zero_le hf
    rw [aeval_eq_sum_range' (Nat.lt_succ_of_le (le_max_left p.natDegree p'.natDegree)),
      aeval_eq_sum_range' (Nat.lt_succ_of_le (le_max_right p.natDegree p'.natDegree)), (hV.red_sum _ _ fun n _ => by
        rw [hV.val_smul3]; exact mul_le_one' (hb.le_one_of_sub_algebra_map_lt_one   (h n)) (hp n)).1]
    exact Finset.sum_congr rfl fun n _ => by rw [hRedSmul _ _ _ _ (h n) (hp n), hV.red_pow hf]
  · obtain ⟨c, h⟩ := scale β.1 a ha
    obtain ⟨c', h'⟩ := scale β.1 a' ha'
    have e : (c * c') • (a * a') = c • a * c' • a' := (smul_mul_smul_comm c a c' a').symm
    rw [sl β _ (c * c') (by rw [e, map_mul, h, h', one_mul]), e, sl β a c h, sl β a' c' h', hV.addLe _ _ _ h.le h'.le,
      hC.existence3 _ _ _ _ _ ((hV.val_eq_one_iff_reduce_ne_zero h.le).1 h) ((hV.val_eq_one_iff_reduce_ne_zero h'.le).1 h')]
  · have e : c⁻¹ • algebraMap Ω F c = 1 := by rw [Algebra.smul_def, ← map_mul, inv_mul_cancel₀ hc, map_one]
    rw [sl β _ c⁻¹ (by simp [e]), e, hV.red_one, β.2.order_one13 hC.existence3]

end ArithmeticCore.ValuedFunctionFields.GluingAndGenusBound
