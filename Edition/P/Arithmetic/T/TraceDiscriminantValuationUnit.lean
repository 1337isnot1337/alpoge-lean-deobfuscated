/- Reading edition
Shows that the trace-form discriminant of an integral basis over a simple transcendental
subfield has valuation one at every extension, using dual bases and stability of
coordinates.
-/

import P.Arithmetic.T.TraceCriterionForSmallValuation

noncomputable section
namespace ArithmeticCore.Pipeline.TraceDiscriminantUnit
open coordinateData.V IsLocalRing Polynomial IntermediateField Module

theorem det_mem_of_entries_mem8 {ι R : Type} [Fintype ι] [DecidableEq ι] [CommRing R] (S : Subring R) (M : Matrix ι ι R)
    (hM : ∀ i j, M i j ∈ S) : M.det ∈ S := by
  rw [Matrix.det_apply]
  exact sum_mem fun σ _ => by rw [Units.smul_def]; exact zsmul_mem (prod_mem fun i _ => hM _ _) _

variable {K L : Type} [Field K] [Field L] [Algebra K L] {W : ValuationSubring K} {f : L}
  {ι : Type} [Fintype ι] [DecidableEq ι]

theorem trace_dualBasis_mul (β : Basis ι K⟮f⟯ L) (hB : (Algebra.traceForm K⟮f⟯ L).Nondegenerate) (a : ι) (w : L) :
    Algebra.trace K⟮f⟯ L ((Algebra.traceForm K⟮f⟯ L).dualBasis hB β a * w) = β.repr w a := by
  conv_lhs => rw [← β.sum_repr w]
  rw [Finset.mul_sum, map_sum]
  simp_rw [mul_smul_comm, LinearMap.map_smul, ← Algebra.traceForm_apply, LinearMap.BilinForm.apply_dualBasis_left]
  simp

variable [IsAlgClosed K] [CharZero K] [hasGraphSizeBound K L] (h : HypClosure) (hW : ∀ q : ℚ, (q : K) ∈ W)
include h hW

theorem dualBasis_mem_of_repr_mem (hf : Transcendental K f) (β : Basis ι K⟮f⟯ L) (β' : ι → L)
    (hDual : ∀ a w, Algebra.trace K⟮f⟯ L (β' a * w) = β.repr w a)
    (hReprInt2 : ∀ x, (∀ V ∈ residualTranscendenceLocus W f, x ∈ V.V) → ∀ a, ∀ V ∈ residualTranscendenceLocus W f, (β.repr x a : L) ∈ V.V)
    (a : ι) :
    ∀ V ∈ residualTranscendenceLocus W f, β' a ∈ V.V := by
  classical
  have cl := h.closure K L W hW f hf
  by_contra hc
  push_neg at hc
  obtain ⟨valPlace, hV1, hy1⟩ := hc
  have hBetaNe : β' a ≠ 0 := fun e => hy1 (e ▸ valPlace.V.zero_mem)
  obtain ⟨t, t0, ht, htMem, hV0, h1⟩ := exists_normalizing_scalar h hW cl.1 cl.2.1 hBetaNe
  have hInvValLt : W.valuation t⁻¹ < 1 := by
    refine (valuation_lt_one_iff_inv_not_mem5 W (inv_ne_zero t0)).2 ?_
    rw [inv_inv]; intro hMem; apply hy1
    have := valPlace.V.mul_mem _ _ (ht valPlace hV1) ((algebraMap_mem_iff valPlace t).2 hMem)
    rwa [div_mul_cancel₀ _ ((_root_.map_ne_zero (algebraMap K L)).2 t0)] at this
  obtain ⟨p, hp1, hpSpec⟩ := cl.2.2.2.2.2.2.1 (β' a / algebraMap K L t) ht
  set y' := aeval f p * (β' a / algebraMap K L t) with hYDef9
  have hValYOne : htMem.V.valuation y' = 1 := by rw [hYDef9, Valuation.map_mul, hp1 htMem hV0, h1, one_mul]
  refine (val_lt_one_of_trace_coeffs_small h hW hf y' hpSpec ?_ htMem hV0).ne hValYOne
  intro b hb q n hq
  obtain ⟨q', hq', hqSpec⟩ := cl.2.2.2.2.2.1 _ (mul_mem hpSpec hb)
  have qq : q = q' :=
    (transcendental_iff_injective.1 hf) ((trace_eq_aeval_of_hasPolynomialTrace h hW hf hq).symm.trans (trace_eq_aeval_of_hasPolynomialTrace h hW hf hq'))
  subst qq
  refine (val_aeval_lt_one_iff h hW hf hV0 hqSpec).1 ?_ n
  rw [← trace_eq_aeval_of_hasPolynomialTrace h hW hf hq]
  have e0 : y' * b = (aeval (AdjoinSimple.gen K f) p * algebraMap K K⟮f⟯ t⁻¹) • (β' a * b) := by
    rw [Algebra.smul_def, IntermediateField.algebraMap_apply, IntermediateField.coe_mul,
      AdjoinSimple.coe_aeval_gen_apply, IntermediateField.coe_algebraMap_apply, hYDef9, map_inv₀]
    ring
  rw [e0, LinearMap.map_smul, hDual, smul_eq_mul, IntermediateField.coe_mul, IntermediateField.coe_mul,
    AdjoinSimple.coe_aeval_gen_apply, IntermediateField.coe_algebraMap_apply, mul_comm (aeval f p), mul_assoc]
  exact valuation_mul_lt_one6 htMem.V ((valuation_algebraMap_lt_one_iff htMem _).2 hInvValLt) (htMem.V.mul_mem _ _
    ((htMem.V.valuation_le_one_iff _).1 (hp1 htMem hV0).le) (hReprInt2 b (integral_mem_cover h hW hf hb) a htMem hV0))

theorem trace_discriminant_valuation_eq_one (hf : Transcendental K f) (β : Basis ι K⟮f⟯ L) (hBasisMem12 : ∀ a, β a ∈ hScaleBound10 W.toSubring f)
    (hReprInt2 : ∀ x, (∀ V ∈ residualTranscendenceLocus W f, x ∈ V.V) → ∀ a, ∀ V ∈ residualTranscendenceLocus W f, (β.repr x a : L) ∈ V.V) :
    ∀ V ∈ residualTranscendenceLocus W f,
      V.V.valuation ((Matrix.of fun a c => Algebra.trace K⟮f⟯ L (β a * β c)).det : L) = 1 := by
  classical
  haveI : FiniteDimensional K⟮f⟯ L := finite_dimensional_over_parameter hf
  have hB := traceForm_nondegenerate K⟮f⟯ L
  obtain ⟨β', hDual⟩ : ∃ β' : ι → L, ∀ a w, Algebra.trace K⟮f⟯ L (β' a * w) = β.repr w a :=
    ⟨_, trace_dualBasis_mul β hB⟩
  have hTraceMat : (Matrix.of fun a c => Algebra.trace K⟮f⟯ L (β a * β c)) *
      (Matrix.of fun a c => Algebra.trace K⟮f⟯ L (β' a * β' c)) = 1 := by
    refine Matrix.ext fun a c => ?_
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [Matrix.of_apply]
    have hDualExpand : β' c = ∑ b, Algebra.trace K⟮f⟯ L (β' b * β' c) • β b := by
      simp_rw [hDual]; exact (β.sum_repr (β' c)).symm
    calc ∑ b, Algebra.trace K⟮f⟯ L (β a * β b) * Algebra.trace K⟮f⟯ L (β' b * β' c) =
        Algebra.trace K⟮f⟯ L (β a * β' c) := by
          conv_rhs => rw [hDualExpand]
          rw [Finset.mul_sum, map_sum]
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [mul_smul_comm, LinearMap.map_smul, smul_eq_mul, mul_comm]
      _ = if a = c then 1 else 0 := by rw [mul_comm, hDual, β.repr_self, Finsupp.single_apply]
  intro V hV
  have hDualMem : ∀ a, β' a ∈ V.V := fun a => dualBasis_mem_of_repr_mem h hW hf β β' hDual hReprInt2 a V hV
  have bV : ∀ a, β a ∈ V.V := fun a => integral_mem_cover h hW hf (hBasisMem12 a) V hV
  have mem : ∀ y : ι → L, (∀ a, ∀ V ∈ residualTranscendenceLocus W f, y a ∈ V.V) →
      (((Matrix.of fun a c => Algebra.trace K⟮f⟯ L (y a * y c)).det : K⟮f⟯) : L) ∈ V.V := by
    intro y hy
    rw [← IntermediateField.algebraMap_apply, RingHom.map_det]
    exact det_mem_of_entries_mem8 V.V.toSubring _ fun a c => trace_mem_of_forall_mem h hW hf
      (fun V' hV' => V'.V.mul_mem _ _ (hy a V' hV') (hy c V' hV')) hV
  have h1 := congrArg (fun x : K⟮f⟯ => V.V.valuation (x : L)) (congrArg Matrix.det hTraceMat)
  simp only [Matrix.det_mul, Matrix.det_one, IntermediateField.coe_mul, IntermediateField.coe_one,
    Valuation.map_mul, Valuation.map_one] at h1
  have mG := mem β fun a V' hV' => integral_mem_cover h hW hf (hBasisMem12 a) V' hV'
  have hDualMemAll := mem β' fun a V' hV' => dualBasis_mem_of_repr_mem h hW hf β β' hDual hReprInt2 a V' hV'
  refine le_antisymm ((V.V.valuation_le_one_iff _).2 mG) ?_
  calc (1 : _) = _ := h1.symm
    _ ≤ _ := mul_le_of_le_one_right' ((V.V.valuation_le_one_iff _).2 hDualMemAll)

end ArithmeticCore.Pipeline.TraceDiscriminantUnit
