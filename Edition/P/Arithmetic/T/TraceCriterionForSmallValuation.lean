/- Reading edition
Proves an integral element has valuation below one at every cover member when all trace
polynomials of its products with integral elements have small coefficients, and that
lifted bases span.
-/

import P.Arithmetic.R.ResidueBasisLiftsOverCover

noncomputable section
namespace ArithmeticCore.Pipeline.TraceDiscriminantUnit
open coordinateData.V IsLocalRing Polynomial IntermediateField Module

variable {K L : Type} [Field K] [Field L] [Algebra K L] {W : ValuationSubring K} [IsAlgClosed K] [CharZero K]
  [hasGraphSizeBound K L] (h : HypClosure) (hW : ∀ q : ℚ, (q : K) ∈ W) {f : L}
include h hW

theorem trace_eq_aeval_of_hasPolynomialTrace (hf : Transcendental K f) {y : L} {p : K[X]} (hp : HasPolynomialTrace f y p) :
    (Algebra.trace K⟮f⟯ L y : L) = aeval f p := hp

theorem val_lt_one_of_trace_coeffs_small (hf : Transcendental K f) : ∀ y ∈ hScaleBound10 W.toSubring f, (∀ β ∈ hScaleBound10 W.toSubring f, ∀ p n,
    HasPolynomialTrace f (y * β) p → W.valuation (p.coeff n) < 1) → ∀ V ∈ residualTranscendenceLocus W f, V.V.valuation y < 1 := by
  intro y hy ht V hV
  haveI : FiniteDimensional K⟮f⟯ L := finite_dimensional_over_parameter hf
  have cl := h.closure K L W hW f hf
  refine val_lt_one_of_trace_powers (F := K⟮f⟯) V.V (fun q => by
    rw [← map_ratCast (algebraMap K L)]; exact (algebraMap_mem_iff V _).2 (hW q)) (integral_mem_cover h hW hf hy V hV) fun k hk => ?_
  have hA : y ^ (k - 1) ∈ hScaleBound10 W.toSubring f := pow_mem hy _
  obtain ⟨p, hp, hpW⟩ := cl.2.2.2.2.2.1 _ (mul_mem hy hA)
  have e : y * y ^ (k - 1) = y ^ k := by rw [← pow_succ', Nat.sub_add_cancel hk]
  rw [IntermediateField.algebraMap_apply, ← e, trace_eq_aeval_of_hasPolynomialTrace h hW hf hp]
  exact (val_aeval_lt_one_iff h hW hf hV hpW).2 fun n => ht _ hA p n hp

theorem span_residueBasisLift_eq_top (hf : Transcendental K f) (Λ : ResidueBasisLift W f) [Fintype (residualTranscendenceLocus W f)] :
    Submodule.span K⟮f⟯ (Set.range Λ.b) = ⊤ := by
  classical
  haveI : FiniteDimensional K⟮f⟯ L := finite_dimensional_over_parameter hf
  have cl := h.closure K L W hW f hf
  by_contra hS
  obtain ⟨φ, hSpanLe, hφ⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 hS)
  have hB := traceForm_nondegenerate K⟮f⟯ L
  set x := ((Algebra.traceForm K⟮f⟯ L).toDual hB).symm φ with hxDef
  have hx : ∀ z, Algebra.trace K⟮f⟯ L (x * z) = φ z := fun z => by
    rw [← Algebra.traceForm_apply, ← LinearMap.BilinForm.toDual_def hB, hxDef, LinearEquiv.apply_symm_apply]
  have x0 : x ≠ 0 := fun e => hSpanLe (by
    ext z; rw [LinearMap.zero_apply, ← hx z, e, zero_mul, map_zero])
  have hPhiBasisZero : ∀ i, φ (Λ.b i) = 0 := fun i => hφ (Submodule.subset_span ⟨i, rfl⟩)
  obtain ⟨t, t0, ht, hTMem, hV0, h1⟩ := exists_normalizing_scalar h hW cl.1 cl.2.1 x0
  obtain ⟨p, hp1, hPMem⟩ := cl.2.2.2.2.2.2.1 (x / algebraMap K L t) ht
  set x' := aeval f p * (x / algebraMap K L t) with hxEq6
  let g : K⟮f⟯ := aeval (AdjoinSimple.gen K f) p * (algebraMap K K⟮f⟯ t)⁻¹
  have hg : ∀ z, x' * z = g • (x * z) := fun z => by
    rw [Algebra.smul_def, IntermediateField.algebraMap_apply, IntermediateField.coe_mul,
      AdjoinSimple.coe_aeval_gen_apply, IntermediateField.coe_inv, IntermediateField.coe_algebraMap_apply, hxEq6]
    ring
  have hx' : ∀ z, Algebra.trace K⟮f⟯ L (x' * z) = g * φ z := fun z => by
    rw [hg, LinearMap.map_smul, smul_eq_mul, hx]
  have hXPrimeValOne : hTMem.V.valuation x' = 1 := by rw [hxEq6, Valuation.map_mul, hp1 hTMem hV0, h1, one_mul]
  refine (val_lt_one_of_trace_coeffs_small h hW hf x' hPMem ?_ hTMem hV0).ne hXPrimeValOne
  intro β hβ q n hq
  have hBetaMem9 : ∀ V ∈ residualTranscendenceLocus W f, β ∈ V.V := integral_mem_cover h hW hf hβ
  have hμ : ∀ i : (Σ V : residualTranscendenceLocus W f, Fin (Λ.d V)), (((Λ.c i.1).repr (i.1.1.reduce2 β) i.2 : _) : i.1.1.residueField4) ∈
      (ResidueField W)⟮i.1.1.reduce2 f⟯ := fun i => ((Λ.c i.1).repr (i.1.1.reduce2 β) i.2).2
  choose r hCoeffMem64 hrMem5 hrSq using fun i => exists_lift_of_mem_adjoin h hW i.1.2 (hμ i)
  set z := β - ∑ i, r i * Λ.b i with hzDef
  have hRMem : ∀ i, ∀ V ∈ residualTranscendenceLocus W f, r i ∈ V.V := fun i V hV => mem_cover_of_mem_cover h hW hf (hCoeffMem64 i) i.1.2 hV (hrMem5 i)
  have bV : ∀ i, ∀ V ∈ residualTranscendenceLocus W f, Λ.b i ∈ V.V := fun i => integral_mem_cover h hW hf (Λ.mem i)
  have hz : ∀ V ∈ residualTranscendenceLocus W f, V.V.valuation z < 1 := by
    intro V hV
    have sV : ∑ i, r i * Λ.b i ∈ V.V := sum_mem fun i _ => V.V.mul_mem _ _ (hRMem i V hV) (bV i V hV)
    refine (V.reduce_eq_zero_iff2 (sub_mem (hBetaMem9 V hV) sV)).1 ?_
    rw [V.reduce_sub5 (hBetaMem9 V hV) sV, residue_sum _ _ _ fun i _ => V.V.mul_mem _ _ (hRMem i V hV) (bV i V hV),
      Fintype.sum_sigma, Finset.sum_eq_single (⟨V, hV⟩ : residualTranscendenceLocus W f), sub_eq_zero]
    · conv_lhs => rw [← (Λ.c ⟨V, hV⟩).sum_repr (V.reduce2 β)]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [V.residue_mul2 (hRMem _ V hV) (bV _ V hV), hrSq ⟨⟨V, hV⟩, j⟩, Algebra.smul_def]
      exact congrArg _ (Λ.self ⟨⟨V, hV⟩, j⟩).symm
    · intro V' _ hV'
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [V.residue_mul2 (hRMem _ V hV) (bV _ V hV), Λ.other ⟨V', j⟩ ⟨V, hV⟩ (Ne.symm hV'), mul_zero]
    · simp
  have hXPrimeMem5 : ∀ V ∈ residualTranscendenceLocus W f, x' ∈ V.V := fun V hV => by
    rw [hxEq6]; exact V.V.mul_mem _ _ ((V.V.valuation_le_one_iff _).1 (hp1 V hV).le) (ht V hV)
  have hTraceEq := trace_val_lt_one h hW hf (x := x' * z) (fun V hV => val_mul_lt_one_of_mem_left V.V (hXPrimeMem5 V hV) (hz V hV)) hV0
  have hTraceMulEq : Algebra.trace K⟮f⟯ L (x' * β) = Algebra.trace K⟮f⟯ L (x' * z) := by
    have e : x' * β = x' * z + ∑ i, (⟨r i, hCoeffMem64 i⟩ : K⟮f⟯) • (x' * Λ.b i) := by
      simp only [hzDef, Algebra.smul_def, IntermediateField.algebraMap_apply, mul_sub, Finset.mul_sum]
      have e2 : ∀ i, r i * (x' * Λ.b i) = x' * (r i * Λ.b i) := fun i => by ring
      simp only [e2, sub_add_cancel]
    rw [e, map_add, map_sum, add_eq_left]
    exact Finset.sum_eq_zero fun i _ => by rw [LinearMap.map_smul, hx', hPhiBasisZero, mul_zero, smul_zero]
  obtain ⟨q', hq', hQMem⟩ := cl.2.2.2.2.2.1 _ (mul_mem hPMem hβ)
  have qq : q = q' := (transcendental_iff_injective.1 hf) ((trace_eq_aeval_of_hasPolynomialTrace h hW hf hq).symm.trans (trace_eq_aeval_of_hasPolynomialTrace h hW hf hq'))
  subst qq
  refine (val_aeval_lt_one_iff h hW hf hV0 hQMem).1 ?_ n
  rw [← trace_eq_aeval_of_hasPolynomialTrace h hW hf hq, hTraceMulEq]; exact hTraceEq

theorem card_residueBasisLift_eq_finrank (hf : Transcendental K f) (Λ : ResidueBasisLift W f) [Fintype (residualTranscendenceLocus W f)] :
    Fintype.card (Σ V : residualTranscendenceLocus W f, Fin (Λ.d V)) = finrank K⟮f⟯ L := by
  haveI : FiniteDimensional K⟮f⟯ L := finite_dimensional_over_parameter hf
  exact (finrank_eq_card_basis (Basis.mk (linear_independent_of_cover h hW hf Λ) (span_residueBasisLift_eq_top h hW hf Λ).ge)).symm

end ArithmeticCore.Pipeline.TraceDiscriminantUnit
