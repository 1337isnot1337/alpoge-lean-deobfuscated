/- Reading edition
Proves that the ray norm relation between ideals modulo m is reflexive, symmetric,
transitive, multiplicative and cancellative, and that nonzero ideals coprime to m are
closed under products.
-/

import Mathlib
import P.Analytic.H.HeckeCharactersAndAnalyticHypotheses
import P.Analytic.R.RayNormQuotientsAndReciprocity

namespace Deduction2

namespace RayNormReciprocity

namespace ResidueRing

open NumberField NumberField.InfinitePlace Filter Topology

variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M] {m : Ideal (𝓞 K)}

theorem satisfiesRayCondition_one (m : Ideal (𝓞 K)) : satisfiesRayCondition K M m 1 := by
  refine ⟨one_ne_zero, by simp, fun v _ => ?_⟩
  simp

theorem satisfiesRayCondition.mul {a b : 𝓞 K} (ha : satisfiesRayCondition K M m a) (hb : satisfiesRayCondition K M m b) :
    satisfiesRayCondition K M m (a * b) := by
  obtain ⟨ha0, haOne, haLower⟩ := ha
  obtain ⟨hbNeZero, hb1, hbLower⟩ := hb
  refine ⟨mul_ne_zero ha0 hbNeZero, ?_, fun v hvPlace => ?_⟩
  · have e : a * b - 1 = (a - 1) * b + (b - 1) := by ring
    rw [e]
    exact add_mem (Ideal.mul_mem_right _ _ haOne) hb1
  · have := mul_pos (haLower v hvPlace) (hbLower v hvPlace)
    simpa [map_mul] using this

theorem rayNormRelation_refl (I : Ideal (𝓞 K)) : rayNormRelation K M m I I := by
  refine ⟨1, 1, ⊤, ⊤, satisfiesRayCondition_one m, satisfiesRayCondition_one m, top_ne_bot, top_ne_bot, ?_, ?_, rfl⟩ <;>
  · rw [← Ideal.one_eq_top]; exact isCoprime_one_left

theorem rayNormRelation_symm {I J : Ideal (𝓞 K)} (h : rayNormRelation K M m I J) : rayNormRelation K M m J I := by
  obtain ⟨a, b, A, B, ha, hb, hA, hB, hLeftRel2, hRightRel, he⟩ := h
  exact ⟨b, a, B, A, hb, ha, hB, hA, hRightRel, hLeftRel2, he.symm⟩

theorem rayNormRelation_trans {I J L : Ideal (𝓞 K)} (h₁ : rayNormRelation K M m I J)
    (h₂ : rayNormRelation K M m J L) : rayNormRelation K M m I L := by
  obtain ⟨a, b, A, B, ha, hb, hA, hB, hLeftRel2, hRightRel, he⟩ := h₁
  obtain ⟨c, d, C, D, hc, hd, hC, hD, hLeftRel, hRightRel2, hEq27⟩ := h₂
  refine ⟨a * c, b * d, A * C, B * D, satisfiesRayCondition.mul ha hc, satisfiesRayCondition.mul hb hd, mul_ne_zero hA hC, mul_ne_zero hB hD,
    hLeftRel2.mul_left hLeftRel, hRightRel.mul_left hRightRel2, ?_⟩
  rw [← Ideal.span_singleton_mul_span_singleton, ← Ideal.span_singleton_mul_span_singleton,
    map_mul, map_mul]
  calc Ideal.span {a} * Ideal.span {c} * (Ideal.relNorm (𝓞 K) A * Ideal.relNorm (𝓞 K) C) * I
      = (Ideal.span {a} * Ideal.relNorm (𝓞 K) A * I) * (Ideal.span {c} * Ideal.relNorm (𝓞 K) C) := by
        ring
    _ = (Ideal.span {b} * Ideal.relNorm (𝓞 K) B * J) * (Ideal.span {c} * Ideal.relNorm (𝓞 K) C) := by
        rw [he]
    _ = (Ideal.span {b} * Ideal.relNorm (𝓞 K) B) * (Ideal.span {c} * Ideal.relNorm (𝓞 K) C * J) := by
        ring
    _ = (Ideal.span {b} * Ideal.relNorm (𝓞 K) B) * (Ideal.span {d} * Ideal.relNorm (𝓞 K) D * L) := by
        rw [hEq27]
    _ = Ideal.span {b} * Ideal.span {d} * (Ideal.relNorm (𝓞 K) B * Ideal.relNorm (𝓞 K) D) * L := by
        ring

theorem rayNormRelation_mul {I J I' J' : Ideal (𝓞 K)} (h : rayNormRelation K M m I J)
    (h' : rayNormRelation K M m I' J') : rayNormRelation K M m (I * I') (J * J') := by
  obtain ⟨a, b, A, B, ha, hb, hA, hB, hLeftRel2, hRightRel, he⟩ := h
  obtain ⟨c, d, C, D, hc, hd, hC, hD, hLeftRel, hRightRel2, hEq27⟩ := h'
  refine ⟨a * c, b * d, A * C, B * D, satisfiesRayCondition.mul ha hc, satisfiesRayCondition.mul hb hd, mul_ne_zero hA hC, mul_ne_zero hB hD,
    hLeftRel2.mul_left hLeftRel, hRightRel.mul_left hRightRel2, ?_⟩
  rw [← Ideal.span_singleton_mul_span_singleton, ← Ideal.span_singleton_mul_span_singleton,
    map_mul, map_mul]
  calc Ideal.span {a} * Ideal.span {c} * (Ideal.relNorm (𝓞 K) A * Ideal.relNorm (𝓞 K) C) * (I * I')
      = (Ideal.span {a} * Ideal.relNorm (𝓞 K) A * I) * (Ideal.span {c} * Ideal.relNorm (𝓞 K) C * I') := by
        ring
    _ = (Ideal.span {b} * Ideal.relNorm (𝓞 K) B * J) * (Ideal.span {d} * Ideal.relNorm (𝓞 K) D * J') := by
        rw [he, hEq27]
    _ = Ideal.span {b} * Ideal.span {d} * (Ideal.relNorm (𝓞 K) B * Ideal.relNorm (𝓞 K) D) * (J * J') := by
        ring

theorem rayNormRelation_cancel_right {I J L : Ideal (𝓞 K)} (hL : L ≠ ⊥)
    (h : rayNormRelation K M m (I * L) (J * L)) : rayNormRelation K M m I J := by
  obtain ⟨a, b, A, B, ha, hb, hA, hB, hLeftRel2, hRightRel, he⟩ := h
  refine ⟨a, b, A, B, ha, hb, hA, hB, hLeftRel2, hRightRel, ?_⟩
  rw [← mul_assoc, ← mul_assoc] at he
  exact mul_right_cancel₀ hL he

theorem coprime_nonzero_mul {I J : Ideal (𝓞 K)} (hI : I ≠ ⊥ ∧ IsCoprime I m) (hIndexJ : J ≠ ⊥ ∧ IsCoprime J m) :
    I * J ≠ ⊥ ∧ IsCoprime (I * J) m :=
  ⟨mul_ne_zero hI.1 hIndexJ.1, hI.2.mul_left hIndexJ.2⟩

theorem top_nonzero_coprime (m : Ideal (𝓞 K)) : (⊤ : Ideal (𝓞 K)) ≠ ⊥ ∧ IsCoprime (⊤ : Ideal (𝓞 K)) m := by
  refine ⟨top_ne_bot, ?_⟩
  rw [← Ideal.one_eq_top]
  exact isCoprime_one_left

theorem span_nonzero_coprime_of_sub_one_mem {a : 𝓞 K} (ha : a ≠ 0) (h1 : a - 1 ∈ m) :
    Ideal.span {a} ≠ ⊥ ∧ IsCoprime (Ideal.span {a}) m := by
  refine ⟨by simpa [Ideal.span_singleton_eq_bot] using ha, ?_⟩
  rw [Ideal.isCoprime_iff_sup_eq, Ideal.eq_top_iff_one]
  have e : (1 : 𝓞 K) = a + -(a - 1) := by ring
  rw [e]
  exact Submodule.mem_sup.mpr ⟨a, Ideal.mem_span_singleton_self a, -(a - 1), m.neg_mem h1, rfl⟩

end ResidueRing

end RayNormReciprocity

end Deduction2
