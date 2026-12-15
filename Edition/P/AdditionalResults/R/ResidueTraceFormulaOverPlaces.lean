/- Reading edition
Proves that summing local residues over all places above a base place equals the residue
of the trace, via a linear functional vanishing on exact forms, logarithmic forms, and
Cartier images, with induction on pole order.
-/

module
public import P.AdditionalResults.T.TraceCommutesWithCartier
public import P.AdditionalResults.S.SimplePoleLogDerivativeCorrection
public import P.AdditionalResults.P.PoleOrderReductionByExactForms
public import P.AdditionalResults.T.TraceCommutesWithDerivation
public import P.AdditionalResults.T.TraceIntegralAtPlaceBelow
public import P.AdditionalResults.C.CartierOperatorResidueCompatibility

@[expose] public section

noncomputable section

open coordinateData.V IntermediateField
open scoped WithZero

namespace FunctionFields

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [hasGraphSizeBound k F]

theorem cartier_lowers_pole_bound (p : ℕ) [Fact p.Prime] [CharP F p] {w : F} (hw : isSeparatingParameter k w)
    (Q : Place2 k F) {h : F} {M : ℕ} (hM : 2 ≤ M)
    (hh : Q.1 (h * derivWithRespectTo k Q.u w) ≤ WithZero.exp (M : ℤ)) :
    Q.1 (cartier p w h * derivWithRespectTo k Q.u w) ≤ WithZero.exp ((M : ℤ) - 1) := by
  have hd : derivWithRespectTo k Q.u w ≠ 0 := (separating_iff_deriv_ne_zero (uniformizer_is_separating Q)).1 hw
  have hp := (Fact.out : p.Prime).two_le
  by_cases h0 : h = 0
  · have : cartier p w h = 0 := by
      have e := cartier_add p hw 0 0
      rw [add_zero] at e
      rw [h0]
      linear_combination -e
    rw [this, zero_mul, map_zero]
    exact zero_le
  by_cases hc : cartier p w h = 0
  · rw [hc, zero_mul, map_zero]
    exact zero_le
  have key := differential_order_div_le_cartier p hw Q h0 hc
  rw [differentialOrder] at key
  rw [Q.v_eq_sum_V (mul_ne_zero h0 hd), Q.order_mul3 h0 hd] at hh
  rw [Q.v_eq_sum_V (mul_ne_zero hc hd), Q.order_mul3 hc hd, WithZero.exp_le_exp]
  rw [WithZero.exp_le_exp] at hh
  have hp0 : (0 : ℤ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have e1 : (-(M : ℤ)) / p ≤ (Q.ord2 h + Q.ord2 (derivWithRespectTo k Q.u w)) / p := Int.ediv_le_ediv hp0 (by omega)
  have e2 : -((M : ℤ) - 1) ≤ (-(M : ℤ)) / p := by
    rw [Int.le_ediv_iff_mul_le hp0]
    have : (2 : ℤ) ≤ M := by exact_mod_cast hM
    have : (2 : ℤ) ≤ p := by exact_mod_cast hp
    nlinarith
  omega

section FurtherResults

variable {x : F} [hasGraphSizeBound k k⟮x⟯] {w : k⟮x⟯} (hwK : isSeparatingParameter k w) (hIntegral35 : isSeparatingParameter k (w : F))
  (b : Place2 k k⟮x⟯)

def traceResidueDefect : F →ₗ[k] k where
  toFun h := ∑ Q ∈ ((FunctionFieldMorphism.baseChange3 (IntermediateField.val k⟮x⟯)).finite_preimage b).toFinset,
      localBallFamily k (w : F) Q h - localBallFamily k w b (Algebra.trace k⟮x⟯ F h)
  map_add' h h' := by
    simp only [localBallFamily_add hIntegral35, Finset.sum_add_distrib, map_add, localBallFamily_add hwK]
    ring
  map_smul' a h := by
    rw [← algebraMap_smul k⟮x⟯ a h, map_smul, smul_eq_mul, residue_const_mul hwK, algebraMap_smul,
      Algebra.smul_def]
    simp only [residue_const_mul hIntegral35, ← Finset.mul_sum, RingHom.id_apply, smul_eq_mul]
    ring

theorem trace_residue_defect_apply (h : F) : traceResidueDefect hwK hIntegral35 b h =
    ∑ Q ∈ ((FunctionFieldMorphism.baseChange3 (IntermediateField.val k⟮x⟯)).finite_preimage b).toFinset,
      localBallFamily k (w : F) Q h - localBallFamily k w b (Algebra.trace k⟮x⟯ F h) := rfl

theorem trace_residue_defect_regular (hb : b.ord2 w = 1) {h : F}
    (hh : ∀ Q : Place2 k F, (FunctionFieldMorphism.baseChange3 (IntermediateField.val k⟮x⟯)).upper_companion Q = b →
      Q.1 (h * derivWithRespectTo k Q.u (w : F)) ≤ 1) : traceResidueDefect hwK hIntegral35 b h = 0 := by
  rw [trace_residue_defect_apply]
  rw [Finset.sum_eq_zero fun Q hQ => residue_zero_of_regular hIntegral35 Q
    (hh Q ((FunctionFieldMorphism.finite_preimage _ b).mem_toFinset.1 hQ)), zero_sub, neg_eq_zero]
  refine residue_zero_of_regular hwK b ?_
  rw [map_mul]
  exact mul_le_one' (trace_integral_of_regular_above w hwK hIntegral35 b hb h hh)
    (uniformizer_deriv_preserves_integral b ((b.order_nonneg_iff_valuation_le_one2 w).1 (by omega)))

theorem trace_residue_defect_deriv (G : F) : traceResidueDefect hwK hIntegral35 b (derivWithRespectTo k (w : F) G) = 0 := by
  rw [trace_residue_defect_apply]
  rw [Finset.sum_eq_zero fun Q _ => residue_deriv_eq_zero hIntegral35 Q G, trace_normalized_deriv w hwK hIntegral35,
    residue_deriv_eq_zero hwK, sub_zero]

theorem trace_residue_defect_log_deriv {f : F} (hf : f ≠ 0) :
    traceResidueDefect hwK hIntegral35 b (derivWithRespectTo k (w : F) f / f) = 0 := by
  rw [trace_residue_defect_apply]
  have hN : Algebra.norm k⟮x⟯ f ≠ 0 := norm_ne_zero (FunctionFieldMorphism.baseChange3 (IntermediateField.val k⟮x⟯)) hf
  have hNormValEq : b.ord2 (Algebra.norm k⟮x⟯ f) = _ := order_norm_eq_sum_fiber (FunctionFieldMorphism.baseChange3 (IntermediateField.val k⟮x⟯)) b f
  rw [Finset.sum_congr rfl fun Q _ => residue_log_deriv_eq_order hIntegral35 Q hf, trace_log_deriv_eq_log_deriv_norm w hwK hIntegral35 hf,
    residue_log_deriv_eq_order hwK b hN, sub_eq_zero, hNormValEq]
  push_cast
  rfl

theorem trace_residue_defect_cartier_pow (p : ℕ) [Fact p.Prime] [CharP F p] (hx : isSeparatingParameter k x) (h : F) :
    traceResidueDefect hwK hIntegral35 b h = traceResidueDefect hwK hIntegral35 b (cartier p (w : F) h) ^ p := by
  have : CharP k⟮x⟯ p := (algebraMap k⟮x⟯ F).charP (algebraMap k⟮x⟯ F).injective p
  have : CharP k p := (algebraMap k F).charP (algebraMap k F).injective p
  rw [trace_residue_defect_apply, trace_residue_defect_apply]
  rw [sub_pow_char, sum_pow_char, trace_cartier p hx w hwK hIntegral35,
    residue_cartier_pow p hwK]
  simp only [residue_cartier_pow p hIntegral35]

theorem trace_residue_defect_zero_of_bound (hx : isSeparatingParameter k x) (hb : b.ord2 w = 1) :
    ∀ (M : ℕ) (h : F), (∀ Q : Place2 k F, (FunctionFieldMorphism.baseChange3 (IntermediateField.val k⟮x⟯)).upper_companion Q = b →
      Q.1 (h * derivWithRespectTo k Q.u (w : F)) ≤ WithZero.exp (M : ℤ)) → traceResidueDefect hwK hIntegral35 b h = 0
  | 0, h, hh => trace_residue_defect_regular hwK hIntegral35 b hb fun Q hQ => by
      simpa using hh Q hQ
  | 1, h, hh => by
      have hS := fun Q => ((FunctionFieldMorphism.baseChange3 (IntermediateField.val k⟮x⟯)).finite_preimage b).mem_toFinset (a := Q)
      obtain ⟨f, a, hf, hreg⟩ := exists_log_derivs_cancel_simple_poles hIntegral35
        ((FunctionFieldMorphism.baseChange3 (IntermediateField.val k⟮x⟯)).finite_preimage b).toFinset (h := h) fun Q hQ => by
          simpa using hh Q ((hS Q).1 hQ)
      have := trace_residue_defect_regular hwK hIntegral35 b hb fun Q hQ => hreg Q ((hS Q).2 hQ)
      rw [map_sub, map_sum, sub_eq_zero] at this
      rw [this]
      refine Finset.sum_eq_zero fun Q hQ => ?_
      rw [← Algebra.smul_def, map_smul, trace_residue_defect_log_deriv hwK hIntegral35 b (hf Q hQ), smul_zero]
  | M + 2, h, hh => by
      have hS := fun Q => ((FunctionFieldMorphism.baseChange3 (IntermediateField.val k⟮x⟯)).finite_preimage b).mem_toFinset (a := Q)
      have e : ((M + 2 : ℕ) : ℤ) - 1 = ((M + 1 : ℕ) : ℤ) := by push_cast; ring
      by_cases hk : ((M + 2 - 1 : ℕ) : k) ≠ 0
      · obtain ⟨G, hG⟩ := exists_deriv_lowering_pole_bound hIntegral35
          ((FunctionFieldMorphism.baseChange3 (IntermediateField.val k⟮x⟯)).finite_preimage b).toFinset (M := M + 2) (by omega)
          hk fun Q hQ => hh Q ((hS Q).1 hQ)
        have := trace_residue_defect_zero_of_bound hx hb (M + 1) (h - derivWithRespectTo k (w : F) G)
          fun Q hQ => e ▸ hG Q ((hS Q).2 hQ)
        rwa [map_sub, trace_residue_defect_deriv, sub_zero] at this
      · push Not at hk
        have hp0 : ringChar k ≠ 0 := fun e0 => by
          have := (CharP.cast_eq_zero_iff k (ringChar k) (M + 2 - 1)).1 hk
          rw [e0, zero_dvd_iff] at this
          omega
        have hpp : (ringChar k).Prime := (CharP.char_is_prime_or_zero k _).resolve_right hp0
        have : Fact (ringChar k).Prime := ⟨hpp⟩
        have : CharP F (ringChar k) := charP_of_injective_algebraMap (algebraMap k F).injective _
        rw [trace_residue_defect_cartier_pow hwK hIntegral35 b (ringChar k) hx h,
          trace_residue_defect_zero_of_bound hx hb (M + 1) _ fun Q hQ =>
            e ▸ cartier_lowers_pole_bound (ringChar k) hIntegral35 Q (M := M + 2) (by omega) (hh Q hQ),
          zero_pow hpp.ne_zero]

end FurtherResults

theorem sum_residues_eq_residue_trace {x : F} (hx : isSeparatingParameter k x)
    [hasGraphSizeBound k k⟮x⟯] (w : k⟮x⟯) (hwK : isSeparatingParameter k w) (hIntegral35 : isSeparatingParameter k (w : F)) (b : Place2 k k⟮x⟯)
    (hb : b.ord2 w = 1) (h : F) :
    ∑ᶠ (Q : Place2 k F) (_ : (FunctionFieldMorphism.baseChange3 (IntermediateField.val k⟮x⟯)).upper_companion Q = b),
      localBallFamily k (w : F) Q h = localBallFamily k w b (Algebra.trace k⟮x⟯ F h) := by
  rw [finsum_fiber_eq_finset_sum (FunctionFieldMorphism.baseChange3 (IntermediateField.val k⟮x⟯)) b fun Q => localBallFamily k (w : F) Q h]
  obtain ⟨M, hM⟩ : ∃ M : ℕ, ∀ Q ∈ ((FunctionFieldMorphism.baseChange3 (IntermediateField.val k⟮x⟯)).finite_preimage b).toFinset,
      Q.1 (h * derivWithRespectTo k Q.u (w : F)) ≤ WithZero.exp (M : ℤ) := by
    refine ⟨((FunctionFieldMorphism.baseChange3 (IntermediateField.val k⟮x⟯)).finite_preimage b).toFinset.sup
      fun Q => (-Q.ord2 (h * derivWithRespectTo k Q.u (w : F))).toNat, fun Q hQ => ?_⟩
    by_cases h0 : h * derivWithRespectTo k Q.u (w : F) = 0
    · rw [h0, map_zero]
      exact zero_le
    rw [Q.v_eq_sum_V h0, WithZero.exp_le_exp]
    have h1 := Finset.le_sup (f := fun Q : Place2 k F => (-Q.ord2 (h * derivWithRespectTo k Q.u (w : F))).toNat) hQ
    have h2 := Int.self_le_toNat (-Q.ord2 (h * derivWithRespectTo k Q.u (w : F)))
    omega
  have := trace_residue_defect_zero_of_bound hwK hIntegral35 b hx hb M h fun Q hQ =>
    hM Q (((FunctionFieldMorphism.baseChange3 (IntermediateField.val k⟮x⟯)).finite_preimage b).mem_toFinset.2 hQ)
  rwa [trace_residue_defect_apply, sub_eq_zero] at this

end FunctionFields
