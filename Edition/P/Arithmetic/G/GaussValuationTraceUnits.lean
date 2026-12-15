/- Reading edition
Shows valuations on the cover of a transcendental function act like Gauss norms on
polynomials in it, transferring membership and smallness between cover members and through
field traces.
-/

import P.Arithmetic.H.HypothesisBundleChainFirstHalf
import P.Arithmetic.T.TracePowerValuationCriterion

set_option linter.unusedSectionVars false

noncomputable section
namespace ArithmeticCore.Pipeline.TraceDiscriminantUnit
open coordinateData.V IsLocalRing Polynomial IntermediateField Module

section gen
variable {E : Type} [Field E] (A : ValuationSubring E)

theorem valuation_lt_one_iff_inv_not_mem5 {x : E} (hx : x ≠ 0) : A.valuation x < 1 ↔ x⁻¹ ∉ A := by
  rw [← A.valuation_le_one_iff, not_le, Valuation.one_lt_val_iff _ (inv_ne_zero hx), inv_inv]

theorem valuation_le_iff_div_mem4 {x y : E} (hy : y ≠ 0) : A.valuation x ≤ A.valuation y ↔ x / y ∈ A := by
  rw [← A.valuation_le_one_iff, map_div₀, div_le_one₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hy))]

theorem valuation_eq_one_iff_mem_inv_mem {x : E} (hx : x ≠ 0) : A.valuation x = 1 ↔ x ∈ A ∧ x⁻¹ ∈ A := by
  constructor
  · intro h
    exact ⟨(A.valuation_le_one_iff _).1 h.le, (A.valuation_le_one_iff _).1 (by rw [map_inv₀, h, inv_one])⟩
  · rintro ⟨h1, h2⟩
    exact le_antisymm ((A.valuation_le_one_iff _).2 h1) (not_lt.1 fun h => ((valuation_lt_one_iff_inv_not_mem5 A hx).1 h) h2)

theorem mem_of_mul_unit_mem2 {x u : E} (hu : A.valuation u = 1) (h : x * u ∈ A) : x ∈ A := by
  have u0 : u ≠ 0 := fun z => by rw [z, map_zero] at hu; exact zero_ne_one hu
  have := A.mul_mem _ _ h ((valuation_eq_one_iff_mem_inv_mem A u0).1 hu).2
  rwa [mul_assoc, mul_inv_cancel₀ u0, mul_one] at this

end gen

variable {K L : Type} [Field K] [Field L] [Algebra K L] {W : ValuationSubring K}

theorem algebraMap_mem_iff (V : ResidualTranscendentalValuation L W) (a : K) : algebraMap K L a ∈ V.V ↔ a ∈ W := V.above a

theorem valuation_algebraMap_lt_one_iff (V : ResidualTranscendentalValuation L W) (a : K) : V.V.valuation (algebraMap K L a) < 1 ↔ W.valuation a < 1 := by
  by_cases ha : a = 0
  · simp [ha]
  rw [valuation_lt_one_iff_inv_not_mem5 _ ((_root_.map_ne_zero _).2 ha), valuation_lt_one_iff_inv_not_mem5 _ ha, ← map_inv₀, algebraMap_mem_iff]

theorem exists_normalized_polynomial {q : K[X]} (hq : q ≠ 0) :
    ∃ c : K, c ≠ 0 ∧ (∀ n, (C c * q).coeff n ∈ W) ∧ ∃ n, W.valuation ((C c * q).coeff n) = 1 := by
  obtain ⟨n0, hn0Mem, hmax⟩ := q.support.exists_max_image (fun n => W.valuation (q.coeff n))
    (nonempty_support_iff.2 hq)
  have q0 : q.coeff n0 ≠ 0 := mem_support_iff.1 hn0Mem
  refine ⟨(q.coeff n0)⁻¹, inv_ne_zero q0, fun n => ?_, n0, ?_⟩
  · by_cases hn : q.coeff n = 0
    · simp [hn]
    rw [coeff_C_mul, inv_mul_eq_div]; exact (valuation_le_iff_div_mem4 W q0).1 (hmax n (mem_support_iff.2 hn))
  · rw [coeff_C_mul, inv_mul_cancel₀ q0, map_one]

variable [IsAlgClosed K] [CharZero K] [hasGraphSizeBound K L] (h : HypClosure) (hW : ∀ q : ℚ, (q : K) ∈ W) {f : L}
include h hW

theorem exists_valuation_eq_algebraMap (V : ResidualTranscendentalValuation L W) (x : L) : ∃ a : K, V.V.valuation x = V.V.valuation (algebraMap K L a) :=
  ((h.basic K L W hW).2.2.1 V).2.1 x

theorem aeval_mem_iff_coeff_mem2 {V : ResidualTranscendentalValuation L W} (hV : V ∈ residualTranscendenceLocus W f) (p : K[X]) : aeval f p ∈ V.V ↔ ∀ n, p.coeff n ∈ W :=
  (((h.basic K L W hW).2.2.1 V).2.2.2 f hV).2 p

theorem mem_of_mem_cover {V : ResidualTranscendentalValuation L W} (hV : V ∈ residualTranscendenceLocus W f) : f ∈ V.V := by
  have := (aeval_mem_iff_coeff_mem2 h hW hV X).2 fun n => by rw [coeff_X]; split_ifs <;> simp
  simpa using this

theorem val_aeval_lt_one_iff (hf : Transcendental K f) {V : ResidualTranscendentalValuation L W} (hV : V ∈ residualTranscendenceLocus W f) {p : K[X]}
    (hp : ∀ n, p.coeff n ∈ W) : V.V.valuation (aeval f p) < 1 ↔ ∀ n, W.valuation (p.coeff n) < 1 := by
  constructor
  · intro hlt n
    by_cases p0 : p = 0
    · simp [p0]
    have ne : aeval f p ≠ 0 := fun e => hf ⟨p, p0, e⟩
    obtain ⟨t, ht⟩ := exists_valuation_eq_algebraMap h hW V (aeval f p)
    have t0 : t ≠ 0 := by
      rintro rfl; simp only [map_zero, Valuation.zero_iff] at ht; exact ne ht
    have htLt2 : W.valuation t < 1 := (valuation_algebraMap_lt_one_iff V t).1 (ht ▸ hlt)
    have hq := (aeval_mem_iff_coeff_mem2 h hW hV (C t⁻¹ * p)).1 (by
      rw [map_mul, aeval_C, ← V.V.valuation_le_one_iff, Valuation.map_mul, ht, ← Valuation.map_mul, ← map_mul,
        inv_mul_cancel₀ t0, map_one, Valuation.map_one])
    have := hq n
    rw [coeff_C_mul] at this
    calc W.valuation (p.coeff n) = W.valuation t * W.valuation (t⁻¹ * p.coeff n) := by
          rw [← Valuation.map_mul, ← mul_assoc, mul_inv_cancel₀ t0, one_mul]
      _ ≤ W.valuation t := mul_le_of_le_one_right' ((W.valuation_le_one_iff _).2 this)
      _ < 1 := htLt2
  · intro hs
    rw [aeval_eq_sum_range]
    refine Valuation.map_sum_lt _ one_ne_zero fun i _ => ?_
    rw [Algebra.smul_def]
    exact valuation_mul_lt_one6 V.V ((valuation_algebraMap_lt_one_iff V _).2 (hs i)) (V.V.pow_mem (mem_of_mem_cover h hW hV) i)

theorem val_aeval_eq_one_of_primitive (hf : Transcendental K f) {V : ResidualTranscendentalValuation L W} (hV : V ∈ residualTranscendenceLocus W f) {u : K[X]}
    (hu : ∀ n, u.coeff n ∈ W) (h1 : ∃ n, W.valuation (u.coeff n) = 1) : V.V.valuation (aeval f u) = 1 := by
  obtain ⟨n, hn⟩ := h1
  refine le_antisymm ((V.V.valuation_le_one_iff _).2 ((aeval_mem_iff_coeff_mem2 h hW hV u).2 hu)) (not_lt.1 fun hlt => ?_)
  have := (val_aeval_lt_one_iff h hW hf hV hu).1 hlt n
  rw [hn] at this; exact lt_irrefl _ this

theorem exists_primitive_denominator (hf : Transcendental K f) {x : L} (hx : x ∈ K⟮f⟯) : ∃ p u : K[X], (∀ n, u.coeff n ∈ W) ∧
    (∃ n, W.valuation (u.coeff n) = 1) ∧ x * aeval f u = aeval f p := by
  obtain ⟨r, s, rfl⟩ := (mem_adjoin_simple_iff K x).1 hx
  by_cases s0 : s = 0
  · exact ⟨0, 1, fun n => by rw [coeff_one]; split_ifs <;> simp, ⟨0, by simp⟩, by simp [s0]⟩
  obtain ⟨c, c0, hc, hc1⟩ := exists_normalized_polynomial s0
  refine ⟨C c * r, C c * s, hc, hc1, ?_⟩
  have : aeval f s ≠ 0 := fun e => hf ⟨s, s0, e⟩
  rw [map_mul, map_mul, aeval_C]; field_simp

theorem mem_cover_of_mem_cover (hf : Transcendental K f) {x : L} (hx : x ∈ K⟮f⟯) {V V' : ResidualTranscendentalValuation L W} (hV : V ∈ residualTranscendenceLocus W f)
    (hV' : V' ∈ residualTranscendenceLocus W f) (h1 : x ∈ V.V) : x ∈ V'.V := by
  obtain ⟨p, u, hu, hu1, e⟩ := exists_primitive_denominator h hW hf hx
  have hp := (aeval_mem_iff_coeff_mem2 h hW hV p).1
    (e ▸ V.V.mul_mem _ _ h1 ((V.V.valuation_le_one_iff _).1 (val_aeval_eq_one_of_primitive h hW hf hV hu hu1).le))
  have := (aeval_mem_iff_coeff_mem2 h hW hV' p).2 hp
  rw [← e] at this
  exact mem_of_mul_unit_mem2 _ (val_aeval_eq_one_of_primitive h hW hf hV' hu hu1) this

theorem val_lt_one_transfer_cover (hf : Transcendental K f) {x : L} (hx : x ∈ K⟮f⟯) {V V' : ResidualTranscendentalValuation L W} (hV : V ∈ residualTranscendenceLocus W f)
    (hV' : V' ∈ residualTranscendenceLocus W f) (h1 : V.V.valuation x < 1) : V'.V.valuation x < 1 := by
  obtain ⟨p, u, hu, hu1, e⟩ := exists_primitive_denominator h hW hf hx
  have hFirstEst := val_aeval_eq_one_of_primitive h hW hf hV hu hu1
  have hSecondEst := val_aeval_eq_one_of_primitive h hW hf hV' hu hu1
  have hp := (aeval_mem_iff_coeff_mem2 h hW hV p).1 (e ▸ V.V.mul_mem _ _ (mem_of_val_lt_one _ h1) ((V.V.valuation_le_one_iff _).1 hFirstEst.le))
  have hs := (val_aeval_lt_one_iff h hW hf hV hp).1 (by rw [← e, Valuation.map_mul, hFirstEst, mul_one]; exact h1)
  have := (val_aeval_lt_one_iff h hW hf hV' hp).2 hs
  rwa [← e, Valuation.map_mul, hSecondEst, mul_one] at this

theorem exists_normalizing_scalar {x : L} (hc : (residualTranscendenceLocus W f).Finite) (hNonzero : (residualTranscendenceLocus W f).Nonempty) (hx : x ≠ 0) :
    ∃ t : K, t ≠ 0 ∧ (∀ V ∈ residualTranscendenceLocus W f, x / algebraMap K L t ∈ V.V) ∧
      ∃ V ∈ residualTranscendenceLocus W f, V.V.valuation (x / algebraMap K L t) = 1 := by
  choose a ha using exists_valuation_eq_algebraMap (L := L) h hW
  obtain ⟨hValSub5, hV0, hmax⟩ := Set.exists_max_image (residualTranscendenceLocus W f) (fun V => W.valuation (a V x)) hc hNonzero
  have a0 : ∀ V, a V x ≠ 0 := fun V z => by
    have := ha V x; simp only [z, map_zero, Valuation.zero_iff] at this; exact hx this
  refine ⟨a hValSub5 x, a0 hValSub5, fun V hV => ?_, hValSub5, hV0, ?_⟩
  · rw [← V.V.valuation_le_one_iff, map_div₀, ha V x, ← map_div₀, ← map_div₀, V.V.valuation_le_one_iff,
      algebraMap_mem_iff, ← valuation_le_iff_div_mem4 W (a0 hValSub5)]
    exact hmax V hV
  · rw [map_div₀, ha hValSub5 x, div_self ((Valuation.ne_zero_iff _).2 ((_root_.map_ne_zero _).2 (a0 hValSub5)))]

theorem trace_aeval_mul (p : K[X]) (x : L) :
    (Algebra.trace K⟮f⟯ L (aeval f p * x) : L) = aeval f p * (Algebra.trace K⟮f⟯ L x : L) := by
  have e : aeval f p * x = (aeval (AdjoinSimple.gen K f) p) • x := by
    rw [Algebra.smul_def, IntermediateField.algebraMap_apply, AdjoinSimple.coe_aeval_gen_apply]
  rw [e, LinearMap.map_smul, smul_eq_mul, IntermediateField.coe_mul, AdjoinSimple.coe_aeval_gen_apply]

theorem trace_mem_of_forall_mem (hf : Transcendental K f) {x : L} (hx : ∀ V ∈ residualTranscendenceLocus W f, x ∈ V.V) {V : ResidualTranscendentalValuation L W}
    (hV : V ∈ residualTranscendenceLocus W f) : (Algebra.trace K⟮f⟯ L x : L) ∈ V.V := by
  obtain ⟨p, hp1, hpx⟩ := (h.closure K L W hW f hf).2.2.2.2.2.2.1 x hx
  obtain ⟨q, hq, hqW⟩ := (h.closure K L W hW f hf).2.2.2.2.2.1 _ hpx
  have e : (Algebra.trace K⟮f⟯ L x : L) * aeval f p = aeval f q := by
    rw [mul_comm, ← trace_aeval_mul h hW, ← hq]
  exact mem_of_mul_unit_mem2 _ (hp1 V hV) (e ▸ (aeval_mem_iff_coeff_mem2 h hW hV q).2 hqW)

theorem trace_val_lt_one (hf : Transcendental K f) {x : L} (hx : ∀ V ∈ residualTranscendenceLocus W f, V.V.valuation x < 1)
    {V : ResidualTranscendentalValuation L W} (hV : V ∈ residualTranscendenceLocus W f) : V.V.valuation (Algebra.trace K⟮f⟯ L x : L) < 1 := by
  by_cases x0 : x = 0
  · simp [x0]
  have cl := h.closure K L W hW f hf
  obtain ⟨t, t0, ht, hValSub5, hV0, h1⟩ := exists_normalizing_scalar h hW cl.1 cl.2.1 x0
  have htLt2 : W.valuation t < 1 := by
    rw [← valuation_algebraMap_lt_one_iff hValSub5]
    have := hx hValSub5 hV0
    rwa [← mul_div_cancel₀ x ((_root_.map_ne_zero (algebraMap K L)).2 t0), Valuation.map_mul, h1, mul_one] at this
  have e : x = t • (x / algebraMap K L t) := by
    rw [Algebra.smul_def, mul_div_cancel₀ _ ((_root_.map_ne_zero (algebraMap K L)).2 t0)]
  rw [e, LinearMap.map_smul_of_tower, IntermediateField.coe_smul, Algebra.smul_def]
  exact valuation_mul_lt_one6 V.V ((valuation_algebraMap_lt_one_iff V t).2 htLt2) (trace_mem_of_forall_mem h hW hf ht hV)

end ArithmeticCore.Pipeline.TraceDiscriminantUnit
