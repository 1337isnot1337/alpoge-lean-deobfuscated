/- Reading edition
Shows that comparing logarithmic sizes of positive reals reverses the order. This is used
with closure of an intermediate field under a derivation to establish a statement about
log-derivative coordinates.
-/

import P.Arithmetic.D.DependencyStatementsForAutomorphismBounds
import P.Arithmetic.F.FrameDerivationAtUniformizer
import P.Arithmetic.N.NegLogAndOrthonormalSpanLemmas

noncomputable section

namespace ArithmeticCore.ValuedFunctionFields.CurveAutomorphisms

open Module Finset IntermediateField
open scoped NNReal Classical

namespace DimComparison

theorem le_of_dim_le2 {x y : ℝ≥0} (hx : 0 < x) (hy : 0 < y) (h : size2 y ≤ size2 x) : x ≤ y := by
  simp only [size2, neg_le_neg_iff] at h
  exact_mod_cast (Real.log_le_log_iff (by exact_mod_cast hx) (by exact_mod_cast hy)).1 h

end DimComparison

theorem log_derivative_coords_statement : UniformizerDerivativeGoal := by
  intro hC hA hK L Ω _ _ _ t hb N b d hd hdAux w hw hwProp
  have hN : ∀ c ∈ N.1, d c ∈ N.1 :=
    ((hK L Ω t hb N).2 d (Or.inr hd) fun c => ⟨0, by rw [hdAux c, map_zero]⟩).1
  obtain ⟨slotLabels, π, -, -, hUniformizerOrder, -, hSlotCard⟩ := (hA.mean L Ω t hb).slot_optional_label_card_le N
  have hu : 0 < b.positiveOrderInf N := ((hA.mean L Ω t hb).exists_local_uniformizer_pow_factorization N b).1
  have htMem : t ∈ N.1 := N.1.algebraMap_mem ⟨t, IntermediateField.mem_adjoin_simple_self L t⟩
  have hs : ∀ (c : L) (x : N.1), ((c • x : N.1) : Ω) = algebraMap L Ω c * x := fun c x => by
    rw [← Algebra.smul_def]; rfl
  let D : Derivation L N.1 N.1 := Derivation.mk' ⟨⟨fun a => ⟨d a, hN a a.2⟩, fun a a' =>
    Subtype.ext (map_add d (a : Ω) a')⟩, fun c a => Subtype.ext (by
      change d ((c • a : N.1) : Ω) = ((c • (⟨d a, hN a a.2⟩ : N.1) : N.1) : Ω)
      rw [hs, hs, d.leibniz, hdAux, smul_zero, add_zero, smul_eq_mul])⟩ fun a a' => Subtype.ext (by
      change d ((a : Ω) * a') = (a : Ω) * d a' + (a' : Ω) * d a
      rw [d.leibniz, smul_eq_mul, smul_eq_mul])
  let X : Frame L N.1 := ⟨⟨t, htMem⟩, D, Subtype.ext hd⟩
  have hXD : ∀ a : N.1, ((X.D a : N.1) : Ω) = d a := fun a => rfl
  obtain ⟨P, hP⟩ : ∃ P, π b = P := ⟨_, rfl⟩
  let w' : N.1 := ⟨w, hw⟩
  have hValOne : P.order3 w' = 1 := by
    have h1 := hUniformizerOrder b w'
    rw [hP] at h1
    rw [show ((w' : N.1) : Ω) = w from rfl, hwProp] at h1
    have h2 : ((P.order3 w' : ℝ) - 1) * b.positiveOrderInf N = 0 := by linarith
    have h3 := (mul_eq_zero.1 h2).resolve_right hu.ne'
    exact_mod_cast (sub_eq_zero.1 h3)
  obtain ⟨hPDegree, hKP⟩ := X.canonical_order_eq_neg_order_deriv hC.valZero hC.valMul2 hC.valInv hC.valSub2 P hValOne
  have hdNeZero2 : d w ≠ 0 := fun h => hPDegree (Subtype.ext (by rw [hXD]; exact h))
  have hpos : ∀ x : Ω, x ≠ 0 → 0 < b.1 x := fun x hx => pos_iff_ne_zero.2 ((Valuation.ne_zero_iff _).2 hx)
  refine ⟨hdNeZero2, ?_, ?_⟩
  · have h1 := hUniformizerOrder b (X.D w')
    have h2 := hSlotCard X rfl b
    rw [hP] at h1 h2
    rw [hXD] at h1
    rw [h1, heightCorrection, ← h2, hKP]
    push_cast; ring
  · intro c hc hc1
    by_cases hc0 : c = 0
    · rw [hc0, map_zero, map_zero]; exact zero_le
    let c' : N.1 := ⟨c, hc⟩
    have hnc : ∀ c0 : L, w' ≠ algebraMap L N.1 c0 := by
      intro c0 h
      by_cases h0 : c0 = 0
      · rw [h, h0, map_zero, P.valuation_order_zero] at hValOne
        exact absurd hValOne (by norm_num)
      · rw [h, hC.valZero L N.1 P c0 h0] at hValOne
        exact absurd hValOne (by norm_num)
    obtain ⟨hRegular, hInfty⟩ := hC.valMul2 L N.1 w' hnc
    have hX := DFunLike.congr_fun (hC.valInv L N.1 hRegular X.D w' hInfty) c'
    rw [Derivation.smul_apply, smul_eq_mul] at hX
    have hcNeZero : c' ≠ 0 := fun h => hc0 (congrArg Subtype.val h)
    have hValNonneg : P.OrderAtLeast3 0 c' := by
      have h1 := hUniformizerOrder b c'
      rw [hP] at h1
      have h2 : size2 1 ≤ size2 (b.1 c) := neg_log_le_of_le (hpos c hc0) hc1
      rw [neg_log_one] at h2
      change size2 (b.1 c) = _ at h1
      rw [h1] at h2
      refine Or.inr ?_
      have : (0 : ℝ) ≤ P.order3 c' := by
        by_contra h; nlinarith [not_le.1 h]
      exact_mod_cast this
    have hmem : hRegular c' ∈ P.R := by
      have := (hC.latticeFrame L N.1 P w' (hRegular.restrictScalars ℤ) 0 hValOne fun c0 => by
        change hRegular (algebraMap L N.1 c0) = _
        rw [hRegular.map_algebraMap, Derivation.zero_apply, map_zero]).1
      refine this.2 ?_ c' ((hC.hMemIff L N.1 P c').2 hValNonneg)
      change hRegular w' ∈ P.R
      rw [hInfty]; exact P.R.one_mem
    by_cases hz : hRegular c' = 0
    · rw [hz, mul_zero] at hX
      have : d c = 0 := by rw [← hXD c']; exact congrArg Subtype.val hX
      rw [this, map_zero]; exact zero_le
    have hMemEval := (hC.hMemIff L N.1 P (hRegular c')).1 hmem
    rw [P.upperTail_iff_of_ne_zero hz] at hMemEval
    have hDNeZero : X.D c' ≠ 0 := by rw [hX]; exact mul_ne_zero hPDegree hz
    have hdc : d c ≠ 0 := fun h => hDNeZero (Subtype.ext (by rw [hXD]; exact h))
    apply DimComparison.le_of_dim_le2 (hpos _ hdc) (hpos _ hdNeZero2)
    have h1 := hUniformizerOrder b (X.D c')
    have h2 := hUniformizerOrder b (X.D w')
    rw [hP] at h1 h2
    rw [hXD] at h1 h2
    rw [h1, h2, hX, hC.existence3 L N.1 P _ _ hPDegree hz]
    push_cast
    have h3 : (0 : ℝ) ≤ (P.order3 (hRegular c') : ℝ) := by exact_mod_cast hMemEval
    nlinarith

end ArithmeticCore.ValuedFunctionFields.CurveAutomorphisms
