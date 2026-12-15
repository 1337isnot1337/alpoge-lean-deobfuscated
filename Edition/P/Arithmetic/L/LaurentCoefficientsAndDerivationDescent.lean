/- Reading edition
Proves vanishing and order criteria for Laurent coefficients, linearity under subtraction,
the derivative of an inverse, descends derivations preserving a subfield, and establishes
the logarithmic derivative congruence statement.
-/

import P.Arithmetic.F.FunctionFieldTraceProgramStatements

namespace ArithmeticCore.ValuedFunctionFields.Conjugation

open IntermediateField Polynomial
open scoped NNReal Classical

namespace LogDerivModProof

section PlaneCurveData
variable {k F : Type} [Field k] [Field F] [Algebra k F] [IsCurveFunctionField k F]

theorem val_zero2 (hFiltration11 : FunctionFieldInputs) (P : Place5 k F) : P.val 0 = 0 := by
  unfold Place5.val
  split_ifs with h
  · have hs := Classical.choose_spec h
    by_contra hNonzero
    rcases hs with hs | hs
    · rw [zero_sub, neg_eq_zero] at hs
      exact hNonzero ((algebraMap k F).injective (hs.trans (map_zero _).symm))
    · rw [zero_sub, ← map_neg] at hs
      have h2 := hFiltration11.valZero k F P _ (neg_ne_zero.mpr hNonzero)
      omega
  · rfl

theorem laurent_remainder_zero (hFiltration11 : FunctionFieldInputs) (P : Place5 k F) (z : F) : ∀ n, P.normalizedTail z 0 n = 0
  | 0 => by simp [Place5.normalizedTail]
  | n + 1 => by simp [Place5.normalizedTail, laurent_remainder_zero hFiltration11 P z n, val_zero2 hFiltration11 P]

theorem laurent_coeff_zero4 (hFiltration11 : FunctionFieldInputs) (P : Place5 k F) (z : F) (i : ℤ) : P.laurentCoeff z i 0 = 0 := by
  unfold Place5.laurentCoeff
  split_ifs
  · rfl
  · rw [laurent_remainder_zero hFiltration11 P z, val_zero2 hFiltration11 P]

theorem coeff_eq_zero_below_order (hFiltration11 : FunctionFieldInputs) (P : Place5 k F) {z : F} (hz : P.order3 z = 1) {f : F} {n : ℤ}
    (hf : P.OrderAtLeast3 n f) {i : ℤ} (hi : i < n) : P.laurentCoeff z i f = 0 := by
  by_cases h0 : f = 0
  · subst h0; exact laurent_coeff_zero4 hFiltration11 P z i
  · rcases hf with h | h
    · exact absurd h h0
    · exact (hFiltration11.latticeWitness k F P z f hz h0).1 i (by omega)

theorem order_ge_of_coeffs_zero (hFiltration11 : FunctionFieldInputs) (P : Place5 k F) {z : F} (hz : P.order3 z = 1) {f : F} {n : ℤ}
    (h : ∀ i < n, P.laurentCoeff z i f = 0) : P.OrderAtLeast3 n f := by
  by_cases h0 : f = 0
  · exact Or.inl h0
  · right
    by_contra hlt
    push_neg at hlt
    exact (hFiltration11.latticeWitness k F P z f hz h0).2 (h _ hlt)

theorem coeff_expansion_eq_laurent_coeff2 (hFiltration11 : FunctionFieldInputs) (P : Place5 k F) {z : F} (hz : P.order3 z = 1) (f : F) (i : ℤ) :
    (P.laurentExpansion z f).coeff i = P.laurentCoeff z i f := by
  have hSupportPWO : (Function.support fun i => P.laurentCoeff z i f).IsPWO := by
    by_cases h0 : f = 0
    · subst h0; simp [laurent_coeff_zero4 hFiltration11 P z]
    · refine Set.isPWO_iff_isWF.mpr (BddBelow.isWF ⟨P.order3 f, fun i hi => ?_⟩)
      by_contra h
      exact hi ((hFiltration11.latticeWitness k F P z f hz h0).1 i (not_le.mp h))
  unfold Place5.laurentExpansion
  rw [dif_pos hSupportPWO]

theorem coeff_sub_smul (hFiltration11 : FunctionFieldInputs) (P : Place5 k F) {z : F} (hz : P.order3 z = 1) (f g : F) (c : k)
    (i : ℤ) : P.laurentCoeff z i (f - algebraMap k F c * g) = P.laurentCoeff z i f - c * P.laurentCoeff z i g := by
  obtain ⟨φ, hφ, -⟩ := hFiltration11.latticeCount k F P z hz
  have hs : ∀ x : LaurentSeries k, (algebraMap k (LaurentSeries k) c * x).coeff i = c * x.coeff i := fun x => by
    simp [HahnSeries.algebraMap_apply']
  rw [← coeff_expansion_eq_laurent_coeff2 hFiltration11 P hz, ← hφ, map_sub, map_mul, AlgHom.commutes, HahnSeries.coeff_sub, hs, hφ, hφ,
    coeff_expansion_eq_laurent_coeff2 hFiltration11 P hz, coeff_expansion_eq_laurent_coeff2 hFiltration11 P hz]

end PlaneCurveData

theorem derivation_inv {Ω : Type} [Field Ω] (d : Derivation ℤ Ω Ω) (x : Ω) : d x⁻¹ = -(x⁻¹ ^ 2 * d x) := by
  rw [Derivation.leibniz_inv, smul_eq_mul, neg_mul]

def restrictDerivation6 {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (N : IntermediateField K Ω) (d : Derivation ℤ Ω Ω)
    (h : ∀ x ∈ N, d x ∈ N) : Derivation ℤ N N :=
  Derivation.mk'
    { toFun := fun x => ⟨d x, h x x.2⟩
      map_add' := fun x y => Subtype.ext (by simp)
      map_smul' := fun n x => Subtype.ext (by simp) }
    fun x y => Subtype.ext (by simp [Derivation.leibniz, smul_eq_mul])

theorem coe_restrict_derivation_apply3 {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (N : IntermediateField K Ω)
    (d : Derivation ℤ Ω Ω) (h : ∀ x ∈ N, d x ∈ N) (x : N) : (restrictDerivation6 N d h x : Ω) = d x := rfl

noncomputable def descendDerivation2 {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] (d : Derivation ℤ Ω Ω)
    (h : ∀ c : L, ∃ c', d (algebraMap L Ω c) = algebraMap L Ω c') : Derivation ℤ L L :=
  Derivation.mk'
    { toFun := fun c => Classical.choose (h c)
      map_add' := fun x y => (algebraMap L Ω).injective (by
        have e1 := (Classical.choose_spec (h x)).symm
        have e2 := (Classical.choose_spec (h y)).symm
        have hChoose4 := (Classical.choose_spec (h (x + y))).symm
        rw [hChoose4]; simp only [e1, e2, map_add])
      map_smul' := fun n x => (algebraMap L Ω).injective (by
        have e1 := (Classical.choose_spec (h x)).symm
        have hChoose4 := (Classical.choose_spec (h (n • x))).symm
        rw [hChoose4]; simp only [RingHom.id_apply, e1, map_zsmul]) }
    fun x y => (algebraMap L Ω).injective (by
      have e1 := (Classical.choose_spec (h x)).symm
      have e2 := (Classical.choose_spec (h y)).symm
      have hChoose4 := (Classical.choose_spec (h (x * y))).symm
      show algebraMap L Ω (Classical.choose (h (x * y))) =
        algebraMap L Ω (x • Classical.choose (h y) + y • Classical.choose (h x))
      rw [hChoose4]; simp only [e1, e2, map_add, map_mul, smul_eq_mul, Derivation.leibniz])

theorem algebraMap_descendDerivation {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] (d : Derivation ℤ Ω Ω)
    (h : ∀ c : L, ∃ c', d (algebraMap L Ω c) = algebraMap L Ω c') (c : L) :
    algebraMap L Ω (descendDerivation2 d h c) = d (algebraMap L Ω c) := (Classical.choose_spec (h c)).symm

theorem stability_of_bounds {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] {t : Ω} (hB : FunctionFieldBase L t)
    (d : Derivation ℤ Ω Ω) (hDerivStable2 : ∀ c : L, ∃ c', d (algebraMap L Ω c) = algebraMap L Ω c')
    (N : IntermediateField L⟮t⟯ Ω) (ht : d t ∈ N) : ∀ x ∈ N, d x ∈ N := by
  haveI := hB.char
  have hsub : ∀ y : Ω, y ∈ L⟮t⟯ → y ∈ N := fun y hy => N.algebraMap_mem ⟨y, hy⟩
  let T : Subfield Ω :=
    { carrier := {x | x ∈ N ∧ d x ∈ N}
      mul_mem' := fun {x y} hx hy => ⟨mul_mem hx.1 hy.1, by
        rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
        exact add_mem (mul_mem hx.1 hy.2) (mul_mem hy.1 hx.2)⟩
      one_mem' := ⟨one_mem N, by rw [Derivation.map_one_eq_zero]; exact zero_mem N⟩
      add_mem' := fun {x y} hx hy => ⟨add_mem hx.1 hy.1, by rw [map_add]; exact add_mem hx.2 hy.2⟩
      zero_mem' := ⟨zero_mem N, by rw [map_zero]; exact zero_mem N⟩
      neg_mem' := fun {x} hx => ⟨neg_mem hx.1, by rw [map_neg]; exact neg_mem hx.2⟩
      inv_mem' := fun x hx => ⟨inv_mem hx.1, by
        rw [derivation_inv d x]
        exact neg_mem (mul_mem (pow_mem (inv_mem hx.1) 2) hx.2)⟩ }
  have hAlgebraMem : ∀ c : L, algebraMap L Ω c ∈ T := fun c => by
    obtain ⟨c', hc'⟩ := hDerivStable2 c
    exact ⟨hsub _ (IntermediateField.algebraMap_mem _ c), by
      rw [hc']; exact hsub _ (IntermediateField.algebraMap_mem _ c')⟩
  have hle : L⟮t⟯ ≤ T.toIntermediateField hAlgebraMem :=
    IntermediateField.adjoin_simple_le_iff.mpr ⟨hsub _ (IntermediateField.mem_adjoin_simple_self L t), ht⟩
  have h1 : ∀ y ∈ L⟮t⟯, d y ∈ N := fun y hy => (hle hy).2
  intro x hx
  have key : ∀ p : (L⟮t⟯)[X], d (aeval x p) - aeval x (derivative p) * d x ∈ N := by
    intro p
    induction p using Polynomial.induction_on' with
    | add p q hp hq =>
      have e : d (aeval x (p + q)) - aeval x (derivative (p + q)) * d x =
          (d (aeval x p) - aeval x (derivative p) * d x) + (d (aeval x q) - aeval x (derivative q) * d x) := by
        simp only [map_add, Polynomial.derivative_add]; ring
      rw [e]; exact add_mem hp hq
    | monomial n a =>
      have e : d (aeval x (monomial n a)) - aeval x (derivative (monomial n a)) * d x =
          x ^ n * d (algebraMap L⟮t⟯ Ω a) := by
        rw [Polynomial.aeval_monomial, Polynomial.derivative_monomial, Polynomial.aeval_monomial,
          Derivation.leibniz, Derivation.leibniz_pow]
        simp only [smul_eq_mul, nsmul_eq_mul, map_mul, map_natCast]
        ring
      rw [e]; exact mul_mem (pow_mem hx n) (h1 _ a.2)
  have halg : IsIntegral L⟮t⟯ x := (hB.alg.isAlgebraic x).isIntegral
  haveI : CharZero L⟮t⟯ := charZero_of_injective_algebraMap (algebraMap L L⟮t⟯).injective
  have hsep : (minpoly L⟮t⟯ x).Separable := (minpoly.irreducible halg).separable
  have h0 := key (minpoly L⟮t⟯ x)
  rw [minpoly.aeval, map_zero, zero_sub] at h0
  have hNonzero := hsep.aeval_derivative_ne_zero (minpoly.aeval L⟮t⟯ x)
  have hmem : aeval x (derivative (minpoly L⟮t⟯ x)) ∈ N := by
    have := Polynomial.aeval_algebraMap_apply Ω (⟨x, hx⟩ : N) (derivative (minpoly L⟮t⟯ x))
    rw [show algebraMap N Ω ⟨x, hx⟩ = x from rfl] at this
    rw [this]; exact SetLike.coe_mem _
  have := mul_mem (inv_mem hmem) (neg_mem h0)
  rwa [neg_neg, ← mul_assoc, inv_mul_cancel₀ hNonzero, one_mul] at this

end LogDerivModProof

set_option maxHeartbeats 2000000 in
open LogDerivModProof in
theorem log_deriv_mod_holds : LogDerivModStep := by
  intro hFiltration11 growthProp2 L Ω _ _ _ t hB b d u hDerivStable2 hu0 hu1 hdu
  have hMean := growthProp2.mean L Ω t hB
  haveI := hB.char
  have core : ∀ c : Ω, b.1 (d c) ≤ b.1 c ∧ ((∀ c, d (algebraMap L Ω c) = 0) → d u = u → c ≠ 0 →
      ∃ ρ : ℚ, size2 (b.1 c) = ρ * size2 (b.1 u) ∧ b.1 (d c / c - ρ) < 1) := by
    intro c
    obtain ⟨N, -, hs, -⟩ := hMean.level ⟨⊥, inferInstance⟩ {d t, u, c}
    have hdt : d t ∈ N.1 := hs _ (by simp)
    have hu : u ∈ N.1 := hs _ (by simp)
    have hc : c ∈ N.1 := hs _ (by simp)
    have hst := stability_of_bounds hB d hDerivStable2 N.1 hdt
    obtain ⟨hGrowth, π, -, -, hlg, -⟩ := hMean.slot_optional_label_card_le N
    obtain ⟨hunit, -, -⟩ := hMean.exists_local_uniformizer_pow_factorization N b
    letI := hGrowth
    set P := π b with hP
    obtain ⟨z, hz⟩ := hFiltration11.valNeZero L N.1 P
    set a := restrictDerivation6 N.1 d hst with ha
    set bL := descendDerivation2 d hDerivStable2 with hbL
    have hcomp : ∀ c : L, a (algebraMap L N.1 c) = algebraMap L N.1 (bL c) := fun c =>
      Subtype.ext ((algebraMap_descendDerivation d hDerivStable2 c).symm)
    obtain ⟨-, hValEq⟩ := hFiltration11.latticeFrame L N.1 P z a bL hz hcomp
    have hValExp : ∀ y : N.1, y ≠ 0 → (b.1 (y : Ω) : ℝ) = Real.exp (-(P.order3 y * b.positiveOrderInf N)) := by
      intro y hy
      have hpos : (0 : ℝ) < b.1 (y : Ω) := by
        have : b.1 (y : Ω) ≠ 0 := (Valuation.ne_zero_iff _).mpr (fun h => hy (Subtype.ext h))
        exact_mod_cast pos_iff_ne_zero.mpr this
      have h := hlg b y
      unfold size2 at h
      rw [← Real.exp_log hpos]
      congr 1
      linarith
    have valuation_le_of_upper_tail : ∀ y y' : N.1, y' ≠ 0 → P.OrderAtLeast3 (P.order3 y') y → b.1 (y : Ω) ≤ b.1 (y' : Ω) := by
      intro y y' hy' h
      by_cases hy : y = 0
      · rw [hy]; simp
      · rcases h with h | h
        · exact absurd h hy
        · rw [← NNReal.coe_le_coe, hValExp y hy, hValExp y' hy', Real.exp_le_exp]
          have : (P.order3 y' : ℝ) ≤ P.order3 y := by exact_mod_cast h
          nlinarith
    have hValLtOfSucc : ∀ y y' : N.1, y' ≠ 0 → P.OrderAtLeast3 (P.order3 y' + 1) y → b.1 (y : Ω) < b.1 (y' : Ω) := by
      intro y y' hy' h
      by_cases hy : y = 0
      · rw [hy]
        have : b.1 (y' : Ω) ≠ 0 := (Valuation.ne_zero_iff _).mpr (fun h => hy' (Subtype.ext h))
        simpa using pos_iff_ne_zero.mpr this
      · rcases h with h | h
        · exact absurd h hy
        · rw [← NNReal.coe_lt_coe, hValExp y hy, hValExp y' hy', Real.exp_lt_exp]
          have : (P.order3 y' : ℝ) + 1 ≤ P.order3 y := by exact_mod_cast h
          nlinarith
    have hTailOfValLe : ∀ y y' : N.1, y' ≠ 0 → b.1 (y : Ω) ≤ b.1 (y' : Ω) → P.OrderAtLeast3 (P.order3 y') y := by
      intro y y' hy' h
      by_cases hy : y = 0
      · exact Or.inl hy
      · right
        rw [← NNReal.coe_le_coe, hValExp y hy, hValExp y' hy', Real.exp_le_exp] at h
        have : (P.order3 y' : ℝ) ≤ P.order3 y := by nlinarith
        exact_mod_cast this
    set unitElem : N.1 := ⟨u, hu⟩ with hLocU
    have hLocalUNeZero : unitElem ≠ 0 := fun h => hu0 (congrArg Subtype.val h)
    set e := P.order3 unitElem with he
    have he1 : 1 ≤ e := by
      have h := NNReal.coe_lt_coe.mpr hu1
      rw [show (u : Ω) = (unitElem : Ω) from rfl, hValExp unitElem hLocalUNeZero, NNReal.coe_one, ← Real.exp_zero, Real.exp_lt_exp] at h
      by_contra hh
      have : (e : ℝ) ≤ 0 := by exact_mod_cast (by omega : e ≤ 0)
      nlinarith
    have hau : P.OrderAtLeast3 e (a unitElem) := hTailOfValLe (a unitElem) unitElem hLocalUNeZero hdu
    have hLocalUTail : P.OrderAtLeast3 e unitElem := Or.inr le_rfl
    have hce : P.laurentCoeff z e unitElem ≠ 0 := (hFiltration11.latticeWitness L N.1 P z unitElem hz hLocalUNeZero).2
    have hENeZero : (e : L) ≠ 0 := Int.cast_ne_zero.mpr (by omega)
    have hUpperOne : P.OrderAtLeast3 1 (a z) := by
      by_contra hcon
      have hazNeZero : a z ≠ 0 := fun h => hcon (Or.inl h)
      have hm : P.order3 (a z) ≤ 0 := by
        by_contra h'; exact hcon (Or.inr (by omega))
      set m := P.order3 (a z) with hm'
      have h := hValEq unitElem (e + m - 1)
      rw [show e + m - 1 + 1 - P.order3 unitElem = m by omega, Finset.Icc_self, Finset.sum_singleton,
        show e + m - 1 - m + 1 = e by ring, coeff_eq_zero_below_order hFiltration11 P hz hau (by omega : e + m - 1 < e),
        coeff_eq_zero_below_order hFiltration11 P hz hLocalUTail (by omega : e + m - 1 < e), map_zero, zero_add] at h
      have hScalarNeZero : P.laurentCoeff z m (a z) ≠ 0 := (hFiltration11.latticeWitness L N.1 P z (a z) hz hazNeZero).2
      exact mul_ne_zero (mul_ne_zero hScalarNeZero hENeZero) hce h.symm
    have hImageTail : ∀ y : N.1, y ≠ 0 → P.OrderAtLeast3 (P.order3 y) (a y) := by
      intro y hy
      by_contra hcon
      have hayNeZero : a y ≠ 0 := fun h => hcon (Or.inl h)
      have hlt : P.order3 (a y) < P.order3 y := by
        by_contra h'; exact hcon (Or.inr (by omega))
      have h := (hFiltration11.latticeWitness L N.1 P z (a y) hz hayNeZero).2
      apply h
      rw [hValEq y, coeff_eq_zero_below_order hFiltration11 P hz (Or.inr le_rfl : P.OrderAtLeast3 (P.order3 y) y) hlt, map_zero, zero_add]
      refine Finset.sum_eq_zero fun j hj => ?_
      by_cases haZero3 : a z = 0
      · rw [haZero3, laurent_coeff_zero4 hFiltration11 P z, zero_mul, zero_mul]
      · rcases hUpperOne with h1 | h1
        · exact absurd h1 haZero3
        · rw [Finset.mem_Icc] at hj; omega
    refine ⟨?_, fun h0 h1 hc0 => ?_⟩
    · by_cases hc0 : c = 0
      · simp [hc0]
      · have hy : (⟨c, hc⟩ : N.1) ≠ 0 := fun h => hc0 (congrArg Subtype.val h)
        exact valuation_le_of_upper_tail (a ⟨c, hc⟩) ⟨c, hc⟩ hy (hImageTail _ hy)
    · have hbLZero : ∀ x, bL x = 0 := fun x => (algebraMap L Ω).injective (by
        rw [map_zero, hbL, algebraMap_descendDerivation, h0])
      have haU : a unitElem = unitElem := Subtype.ext h1
      have hazNeZero : a z ≠ 0 := by
        intro hFresh
        have h := hValEq unitElem e
        rw [haU, hbLZero, zero_add, Finset.sum_eq_zero (fun j _ => by rw [hFresh, laurent_coeff_zero4 hFiltration11 P z, zero_mul, zero_mul])]
          at h
        exact hce h
      have hm1 : P.order3 (a z) = 1 := by
        rcases hUpperOne with h | h
        · exact absurd h hazNeZero
        · by_contra hNonzero
          have h2 := hValEq unitElem e
          rw [haU, hbLZero, zero_add, Finset.Icc_eq_empty (by omega), Finset.sum_empty] at h2
          exact hce h2
      have hγ : P.laurentCoeff z 1 (a z) * (e : L) = 1 := by
        have h2 := hValEq unitElem e
        rw [haU, hbLZero, zero_add, hm1, show e + 1 - P.order3 unitElem = 1 by omega, Finset.Icc_self, Finset.sum_singleton,
          show e - 1 + 1 = e by ring] at h2
        have : P.laurentCoeff z e unitElem * (P.laurentCoeff z 1 (a z) * (e : L)) = P.laurentCoeff z e unitElem * 1 := by
          rw [mul_one]; nth_rewrite 2 [h2]; ring
        exact mul_left_cancel₀ hce this
      set y : N.1 := ⟨c, hc⟩ with hy'
      have hy : y ≠ 0 := fun h => hc0 (congrArg Subtype.val h)
      set r := P.order3 y with hr
      refine ⟨(r : ℚ) / e, ?_, ?_⟩
      · rw [show (c : Ω) = (y : Ω) from rfl, show (u : Ω) = (unitElem : Ω) from rfl, hlg b y, hlg b unitElem]
        have : (e : ℝ) ≠ 0 := by exact_mod_cast (by omega : e ≠ 0)
        rw [Rat.cast_div, Rat.cast_intCast, Rat.cast_intCast]
        field_simp
        try ring
      · set ρ : ℚ := (r : ℚ) / e with hρ
        set g : N.1 := a y - algebraMap L N.1 (ρ : L) * y with hg
        have hRhoEq : (ρ : L) = (r : L) / (e : L) := by rw [hρ]; push_cast; ring
        have hcg : ∀ i < r + 1, P.laurentCoeff z i g = 0 := by
          intro i hi
          rw [hg, coeff_sub_smul hFiltration11 P hz]
          rcases lt_or_eq_of_le (Int.lt_add_one_iff.mp hi) with hi | hi
          · rw [coeff_eq_zero_below_order hFiltration11 P hz (hImageTail y hy) hi, coeff_eq_zero_below_order hFiltration11 P hz (Or.inr le_rfl : P.OrderAtLeast3 r y) hi, mul_zero,
              sub_zero]
          · subst hi
            rw [hValEq y, hbLZero, zero_add, hm1, show P.order3 y + 1 - P.order3 y = 1 by ring, Finset.Icc_self,
              Finset.sum_singleton, show P.order3 y - 1 + 1 = P.order3 y by ring, hRhoEq,
              eq_inv_of_mul_eq_one_left hγ]
            field_simp
            ring
        have hgb : b.1 (g : Ω) < b.1 (y : Ω) := hValLtOfSucc g y hy (order_ge_of_coeffs_zero hFiltration11 P hz hcg)
        have hGEq : (g : Ω) = d c - (ρ : Ω) * c := by
          rw [hg, ← map_ratCast (algebraMap L Ω)]
          rfl
        have : d c / c - (ρ : Ω) = (d c - (ρ : Ω) * c) / c := by field_simp
        rw [this, map_div₀, ← hGEq]
        have hpos : 0 < b.1 (y : Ω) := by
          have : b.1 (y : Ω) ≠ 0 := (Valuation.ne_zero_iff _).mpr (fun h => hy (Subtype.ext h))
          exact pos_iff_ne_zero.mpr this
        exact (div_lt_one hpos).mpr hgb
  exact ⟨fun c => (core c).1, fun h0 h1 c hc => (core c).2 h0 h1 hc⟩

end ArithmeticCore.ValuedFunctionFields.Conjugation
