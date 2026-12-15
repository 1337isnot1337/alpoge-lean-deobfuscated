/- Reading edition
Proves chart properties by producing, for given functions, a Gauss-normalised polynomial
clearing poles whose roots locate the remaining poles.
-/

import P.Arithmetic.F.FiniteSumAndChartLemmas
import P.Arithmetic.N.NodalVanishingPredicateAlgebra
import P.Arithmetic.F.FrameDerivationAtUniformizer

namespace ArithmeticCore.ValuedFunctionFields.GluingAndGenusBound

open Module Polynomial IntermediateField
open scoped NNReal Classical

private theorem clear {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] [IsCurveFunctionField Ω F]
    {b : Valuation Ω ℝ≥0} (hC : FunctionFieldInputs) (hValuation14 : GaussNormAxioms L b) (f a : F) :
    ∃ p : Polynomial Ω, gaussNorm2 b p = 1 ∧ (∀ x : Place5 Ω F, x.OrderAtLeast3 0 f → x.OrderAtLeast3 0 (aeval f p * a)) ∧
      ∀ c, p.IsRoot c → ∃ x : Place5 Ω F, x.OrderAtLeast3 0 f ∧ x.val f = c ∧ ¬x.OrderAtLeast3 0 a := by
  have fin : {x : Place5 Ω F | x.OrderAtLeast3 0 f ∧ ¬x.OrderAtLeast3 0 a}.Finite := by
    by_cases ha : a = 0
    · simp [ha, Place5.OrderAtLeast3]
    · exact (hC.finiteSupport2 Ω F a ha).subset fun x h h0 => h.2 (Or.inr h0.ge)
  let q : Polynomial Ω := ∏ x ∈ fin.toFinset, (X - C (x.val f)) ^ (-x.order3 a).toNat
  have q0 : q ≠ 0 := Finset.prod_ne_zero_iff.2 fun x _ => pow_ne_zero _ (X_sub_C_ne_zero _)
  obtain ⟨k, hk⟩ := hValuation14.exists_gauss_norm_eq_weighted_coeff q
  have hValNeZero : gaussNorm2 b q ≠ 0 := fun h => q0 ((hValuation14.zero q).1 h)
  refine ⟨C (q.coeff k)⁻¹ * q, by rw [hValuation14.mul, hValuation14.const, map_inv₀, ← hk, inv_mul_cancel₀ hValNeZero], fun x hx => ?_,
    fun c hc => ?_⟩
  · have reg : ∀ p : Polynomial Ω, x.OrderAtLeast3 0 (aeval f p) := fun p => by
      rw [aeval_eq_sum_range]
      exact x.bounded_sum27 hC.dualSpan _ _ _ fun n _ => by
        simpa [Algebra.smul_def] using x.bounded_mul67 hC.existence3 (x.ordGe_zero_algebraMap hC.valZero _) (x.regular_pow3 hC hx n)
    by_cases h : x.OrderAtLeast3 0 a
    · simpa using x.bounded_mul67 hC.existence3 (reg (C (q.coeff k)⁻¹ * q)) h
    · obtain ⟨r, hr⟩ : (X - C (x.val f)) ^ (-x.order3 a).toNat ∣ C (q.coeff k)⁻¹ * q :=
        (Finset.dvd_prod_of_mem _ (fin.mem_toFinset.2 ⟨hx, h⟩)).mul_left _
      have h1 : ∀ n : ℕ, x.OrderAtLeast3 n ((f - algebraMap Ω F (x.val f)) ^ n) := fun n => by
        induction n with
        | zero => simpa using x.ordGe_zero_algebraMap hC.valZero 1
        | succ n ih => simpa [pow_succ] using x.bounded_mul67 hC.existence3 ih (x.sub_val_upperTail_one hC hx)
      rw [hr, map_mul, map_pow, map_sub, aeval_X, aeval_C]
      exact x.bounded_mono232 (by omega) (x.bounded_mul67 hC.existence3 (x.bounded_mul67 hC.existence3 (h1 _) (reg r)) (Or.inr le_rfl))
  · have hCoeffNe : q.coeff k ≠ 0 := fun h => hValNeZero (by simp [hk, h])
    simp only [IsRoot.def, eval_mul, eval_C, mul_eq_zero, inv_eq_zero, hCoeffNe, false_or] at hc
    simp only [q, eval_prod, Finset.prod_eq_zero_iff, eval_pow, eval_sub, eval_X, eval_C] at hc
    obtain ⟨x, hx, h⟩ := hc
    exact ⟨x, (fin.mem_toFinset.1 hx).1, (sub_eq_zero.1 (pow_eq_zero_iff'.1 h).1).symm, (fin.mem_toFinset.1 hx).2⟩

theorem chart_properties_from_equiv_holds : EnumerationRegularityReduction := by
  intro hC hP hG hK hI L Ω F _ _ _ _ _ _ b S V hb hV f hf
  have k := hK L Ω F b S V hb hV
  have hSpanSpec := hI L Ω F b S V hb hV f hf
  have g : ∀ i, IsGaussValuation2 b (V.v i) f := fun i => (hf _).2 ⟨i, rfl⟩
  have self : f ∈ V.A Ω f := ⟨fun _ h => h, fun i => ((k.taylorGaussNorm i f).1 (g i)).1⟩
  have fib : ∀ l : L, {β : S.ComponentPlace | V.IsRegular3 f β ∧ V.ev β f = l}.Finite := fun l => by
    refine (Set.finite_iUnion fun i => (hC.finiteSupport2 L (S.K i) _
      (sub_ne_zero.2 (((k.taylorGaussNorm i f).1 (g i)).2 l))).image (Sigma.mk i)).subset ?_
    rintro ⟨i, P⟩ ⟨h1, rfl⟩
    have := (P.upperTail_iff_of_ne_zero (sub_ne_zero.2 (((k.taylorGaussNorm i f).1 (g i)).2 _))).1 (P.sub_val_upperTail_one hC h1)
    exact Set.mem_iUnion.2 ⟨i, P, fun h => absurd (this.trans h.le) (by norm_num), rfl⟩
  refine ⟨g, ((hG L Ω F b hb _ f).2 (g S.pos.some)).2.2.1, ⟨{
      carrier := V.A Ω f
      mul_mem' ha hb := ⟨fun x hx => by simpa using x.bounded_mul67 hC.existence3 (ha.1 x hx) (hb.1 x hx),
        fun i => hV.val_mul_le_one2 (ha.2 i) (hb.2 i)⟩
      one_mem' := ⟨fun x _ => by simpa using x.ordGe_zero_algebraMap hC.valZero 1, by simp⟩
      add_mem' ha hb := ⟨fun x hx => hC.dualSpan _ _ x 0 _ _ (ha.1 x hx) (hb.1 x hx),
        fun i => hV.val_add_le_one2 (ha.2 i) (hb.2 i)⟩
      zero_mem' := ⟨fun _ _ => Or.inl rfl, by simp⟩
      neg_mem' ha := ⟨fun x hx => x.bounded_neg7 hC.existence3 (ha.1 x hx), by simpa using ha.2⟩ }, rfl⟩, self,
    fun c hc => ⟨fun x _ => x.ordGe_zero_algebraMap hC.valZero c, fun i => by rwa [hV.ext]⟩, fun a ha => (hSpanSpec a ha).1,
    fun a ha => (hSpanSpec a ha).2.1, fun a ha => (hSpanSpec a ha).2.2, fun β hβ a ha a' ha' => ?_, fun β hβ a ha a' ha' => ?_,
    fun β c l h => ?_, fun l => ⟨fib l, fun i => ?_⟩, fun β => (fib (V.ev β f)).subset fun β' h => ⟨h.2.1,
      (h.2.2 f self).symm⟩, fun β β' x h => ⟨fun h' => ⟨h.1, h'.1, fun a ha => hb.eq_of_sub_algebra_map_lt_one (h.2.2 a ha)
      (h'.2.2 a ha)⟩, fun h' => ⟨h'.2.1, h.2.1, fun a ha => h'.2.2 a ha ▸ h.2.2 a ha⟩⟩, clear hC (hP L Ω b hb) f⟩
  · unfold ReductionData5.ev
    rw [hV.mulLe _ _ _ (ha.2 _) (ha'.2 _)]
    exact β.2.val_add16 hC.existence3 hC.dualSpan hC.valZero hC.valMul ((hSpanSpec a ha).1 β hβ) ((hSpanSpec a' ha').1 β hβ)
  · unfold ReductionData5.ev
    rw [hV.addLe _ _ _ (ha.2 _) (ha'.2 _)]
    exact β.2.val_mul50 hC.existence3 hC.dualSpan hC.valZero hC.valMul ((hSpanSpec a ha).1 β hβ) ((hSpanSpec a' ha').1 β hβ)
  · unfold ReductionData5.ev
    rw [k.const _ c l h, β.2.valuation_algebraMap_eq_one3 hC.existence3 hC.dualSpan hC.valZero hC.valMul]
  · have n := ((k.taylorGaussNorm i f).1 (g i)).2
    obtain ⟨P, hP⟩ := exists_pole_of_nonconstant (k := L) hC (a := (V.red i f - algebraMap L _ l)⁻¹) fun c hc =>
      n (c⁻¹ + l) (by rw [map_add, map_inv₀, ← hc, inv_inv, sub_add_cancel])
    have h1 : P.OrderAtLeast3 1 (V.red i f - algebraMap L _ l) := Or.inr (by
      have := P.valuation_order_inv hC.existence3 (sub_ne_zero.2 (n l))
      have : ¬0 ≤ P.order3 (V.red i f - algebraMap L _ l)⁻¹ := fun h => hP (Or.inr h)
      omega)
    have h2 : P.OrderAtLeast3 0 (V.red i f) := by
      simpa using hC.dualSpan _ _ P 0 _ _ (P.bounded_mono232 (by norm_num) h1) (P.ordGe_zero_algebraMap hC.valZero l)
    have h3 := (P.val_eq_zero_iff hC (P.bounded_mono232 (by norm_num) h1)).2 h1
    rw [P.val_sub18 hC h2 (P.ordGe_zero_algebraMap hC.valZero l), P.valuation_algebraMap_eq_one3 hC.existence3 hC.dualSpan hC.valZero hC.valMul] at h3
    exact ⟨P, h2, sub_eq_zero.1 h3⟩

end ArithmeticCore.ValuedFunctionFields.GluingAndGenusBound
