/- Reading edition
Proves coefficients vanish below the valuation, Laurent series coefficients match the
coefficient functions, uniformizers are nonzero, and assembles the full Laurent expansion
axioms for function field places.
-/

import P.Arithmetic.F.FunctionFieldTraceProgramStatements

namespace ArithmeticCore.ValuedFunctionFields.Conjugation

open scoped Classical

namespace LaurentExpansionProof

variable {k F : Type} [Field k] [Field F] [Algebra k F] [IsCurveFunctionField k F]

theorem laurent_coeff_eq_zero_of_lt_order (P : Place5 k F) (z : F) {i : ℤ} {f : F} (h : i < P.order3 f) : P.laurentCoeff z i f = 0 := by
  unfold Place5.laurentCoeff; rw [if_pos h]

theorem coeff_expansion_eq_laurent_coeff (P : Place5 k F) (z f : F) (i : ℤ) : (P.laurentExpansion z f).coeff i = P.laurentCoeff z i f := by
  have hb : BddBelow (Function.support fun i => P.laurentCoeff z i f) := by
    refine ⟨P.order3 f, fun l hl => ?_⟩
    by_contra h
    exact hl (laurent_coeff_eq_zero_of_lt_order P z (lt_of_not_ge h))
  unfold Place5.laurentExpansion
  rw [dif_pos hb.isWF.isPWO]

theorem ne_zero_of_order_eq_one4 (P : Place5 k F) {z : F} (hz : P.order3 z = 1) : z ≠ 0 := by
  rintro rfl; rw [P.valuation_order_zero] at hz; exact absurd hz (by norm_num)

end LaurentExpansionProof

open LaurentExpansionProof in
theorem laurent_expansion_axioms_hold : LaurentExpansionStep := by
  intro hC k F _ _ _ _ X P z hz
  have hM := hC.existence3; have hA := hC.dualSpan; have hK := hC.valZero; have hV := hC.valMul
  obtain ⟨φ, hφ, hPhiCoeff⟩ := hC.latticeCount k F P z hz
  have hc : ∀ i f, P.laurentCoeff z i f = (φ f).coeff i := fun i f => by rw [hφ, coeff_expansion_eq_laurent_coeff]
  have z0 := ne_zero_of_order_eq_one4 P hz
  have hA' : ∀ c : k, algebraMap k (LaurentSeries k) c = HahnSeries.single 0 c := fun c => by
    first
    | rw [LaurentSeries.algebraMap_apply, HahnSeries.C_apply]
    | rw [HahnSeries.algebraMap_apply, HahnSeries.C_apply]; rfl
    | simp [HahnSeries.C_apply]
  have c1 : ∀ i f g, P.laurentCoeff z i (f + g) = P.laurentCoeff z i f + P.laurentCoeff z i g := by
    intro i f g; simp only [hc, map_add, HahnSeries.coeff_add]
  have c2 : ∀ i (c : k) f, P.laurentCoeff z i (c • f) = c * P.laurentCoeff z i f := by
    intro i c f
    rw [hc, hc, Algebra.smul_def, map_mul, AlgHom.commutes, hA', HahnSeries.coeff_single_mul, sub_zero]
  have hShiftCoeff : ∀ (i j : ℤ) f, P.laurentCoeff z i (z ^ j * f) = P.laurentCoeff z (i - j) f := by
    intro i j f
    rw [hc, hc, map_mul, map_zpow₀, hPhiCoeff, ← RatFunc.single_zpow, HahnSeries.coeff_single_mul, one_mul]
  have hConstCoeff : ∀ i c, P.laurentCoeff z i (algebraMap k F c) = if i = 0 then c else 0 := by
    intro i c
    rw [hc, AlgHom.commutes]
    rw [hA', HahnSeries.coeff_single]
    by_cases h : i = 0 <;> simp [h]
  have hUpperTailIff : ∀ i f, P.OrderAtLeast3 i f ↔ ∀ l < i, P.laurentCoeff z l f = 0 := by
    intro i f
    by_cases hf : f = 0
    · subst hf
      simp only [P.upperTail_zero2, true_iff]
      intro l _
      rw [hc, map_zero, HahnSeries.coeff_zero]
    · rw [P.upperTail_iff_of_ne_zero hf]
      obtain ⟨h1, h2⟩ := hC.latticeWitness k F P z f hz hf
      constructor
      · intro h l hl; exact h1 l (by omega)
      · intro h; by_contra h'; exact h2 (h _ (by omega))
  have hValEq : ∀ f, P.OrderAtLeast3 0 f → P.val f = P.laurentCoeff z 0 f := by
    intro f hf
    have h1 := P.sub_val_upperTail hV hf
    have hg : P.OrderAtLeast3 0 ((f - algebraMap k F (P.val f)) * z⁻¹) := by
      have hi : P.OrderAtLeast3 (-1) z⁻¹ := Or.inr (by rw [P.valuation_order_inv hM z0, hz])
      simpa using P.bounded_mul67 hM h1 hi
    have he : f = (∑ i ∈ Finset.Ico (0 : ℤ) 1, algebraMap k F ((fun _ => P.val f) i) * z ^ i) +
        z ^ (1 : ℤ) * ((f - algebraMap k F (P.val f)) * z⁻¹) := by
      simp only [show Finset.Ico (0 : ℤ) 1 = {0} from rfl, Finset.sum_singleton, zpow_zero,
        mul_one, zpow_one]
      field_simp
      ring
    have := (hC.latticeSpec k F P z f _ 0 1 _ hz hg (by norm_num) he).2 0 (by simp)
    exact this.symm
  refine ⟨c1, c2, hShiftCoeff, hConstCoeff, hUpperTailIff, ?_, hValEq, ?_, ?_, ?_⟩
  · intro i f
    have hD := (X.canonical_order_eq_neg_order_deriv hK hC.valMul2 hC.valInv hC.valSub2 P hz).1
    let a : Derivation ℤ F F := scaledDerivation2 X (X.D z)⁻¹
    have ha : ∀ c : k, a (algebraMap k F c) = algebraMap k F ((0 : Derivation ℤ k k) c) := by
      intro c; simp [a, scaledDerivation2]
    have h := (hC.latticeFrame k F P z a 0 hz ha).2 f i
    have haz : a z = 1 := by simp [a, scaledDerivation2, hD]
    have haf : a f = X.D f / X.D z := by simp [a, scaledDerivation2, div_eq_inv_mul]
    rw [haf, haz, P.order_one13 hM] at h
    rw [h]
    simp only [Derivation.zero_apply, zero_add]
    have hCoeffOne2 : ∀ j : ℤ, P.laurentCoeff z j (1 : F) = if j = 0 then 1 else 0 := fun j => by
      simpa using hConstCoeff j 1
    simp only [hCoeffOne2, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_Icc]
    split_ifs with hh
    · simp
    · rw [laurent_coeff_eq_zero_of_lt_order P z (show i + 1 < P.order3 f by omega), mul_zero]
  · intro i j f g hf hg
    have hzi : ∀ m : ℤ, P.OrderAtLeast3 (-m) (z ^ (-m)) := fun m => Or.inr (by rw [P.order_zpow2 hM z0, hz]; ring_nf; rfl)
    have e1 : ∀ (m : ℤ) h, P.laurentCoeff z m h = P.laurentCoeff z 0 (z ^ (-m) * h) := fun m h => by
      rw [hShiftCoeff]; ring_nf
    have hf' : P.OrderAtLeast3 0 (z ^ (-i) * f) := by simpa using P.bounded_mul67 hM (hzi i) hf
    have hg' : P.OrderAtLeast3 0 (z ^ (-j) * g) := by simpa using P.bounded_mul67 hM (hzi j) hg
    have hfg : z ^ (-(i + j)) * (f * g) = (z ^ (-i) * f) * (z ^ (-j) * g) := by
      rw [neg_add, zpow_add₀ z0]; ring
    rw [e1 (i + j), e1 i, e1 j, hfg, ← hValEq _ hf', ← hValEq _ hg', ← hValEq _ (by simpa using P.bounded_mul67 hM hf' hg'),
      P.val_mul50 hM hA hK hV hf' hg']
  · intro n i q
    obtain ⟨hD, hKP⟩ := X.canonical_order_eq_neg_order_deriv hK hC.valMul2 hC.valInv hC.valSub2 P hz
    by_cases hq : q = 0
    · subst hq; simp [P.upperTail_zero2]
    · have hq' : q / X.D z ^ n ≠ 0 := div_ne_zero hq (zpow_ne_zero _ hD)
      rw [P.upperTail_iff_of_ne_zero hq, P.upperTail_iff_of_ne_zero hq', P.order_div9 hM hq (zpow_ne_zero _ hD), P.order_zpow2 hM hD, hKP]
      constructor <;> intro h <;> linarith
  · intro f
    exact hC.latticeDual k F X P P.uniformizer5 z f (P.order_uniformizer hC.valNeZero) hz
