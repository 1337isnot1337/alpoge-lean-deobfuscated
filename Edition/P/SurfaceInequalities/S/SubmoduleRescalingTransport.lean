/- Reading edition
Proves that rescaling by a nonzero scalar transports valuation-bounded lattice membership
and valuation inequalities, then derives a subquotient transport statement from the
submodule input.
-/

import P.SurfaceInequalities.V.VolumeAndDivisorBasicLemmas
import P.SurfaceInequalities.F.FlagFiltrationReductionChain

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.budget7

open Module ValuedFunctionFields IntermediateField MvPolynomial
open scoped NNReal Classical Pointwise MonomialOrder

namespace subquotient_transport

variable {K W W' : Type} [Field K] [AddCommGroup W] [Module K W] [AddCommGroup W'] [Module K W']

theorem mem_boundedSpan_iff_inv_smul {V : ValuationSubring K} {G : Set W} {c : K} (hc : c ≠ 0) {s : V.ValueGroup}
    (hs : V.valuation c = s) (y : W) : y ∈ boundedSpan V s G ↔ c⁻¹ • y ∈ boundedSpan V 1 G := by
  have h0 : V.valuation c ≠ 0 := by simpa using hc
  constructor
  · intro h
    exact smul_mem_boundedSpan c⁻¹ (by rw [map_inv₀, hs, ← hs, inv_mul_cancel₀ h0]) h
  · intro h
    have := smul_mem_boundedSpan (γ' := s) c (by rw [mul_one, hs]) h
    rwa [smul_smul, mul_inv_cancel₀ hc, one_smul] at this

theorem valuation_inv_mul_le_iff {V : ValuationSubring K} {c : K} (hc : c ≠ 0) {s m : V.ValueGroup}
    (hs : V.valuation c = s) (a : K) : V.valuation (c⁻¹ * a) ≤ m ↔ V.valuation a ≤ m * s := by
  have h0 : V.valuation c ≠ 0 := by simpa using hc
  rw [map_mul, map_inv₀, hs]
  subst hs
  constructor
  · intro h
    calc V.valuation a = V.valuation c * ((V.valuation c)⁻¹ * V.valuation a) := by
          rw [mul_inv_cancel_left₀ h0]
      _ ≤ V.valuation c * m := mul_le_mul_right h _
      _ = m * V.valuation c := mul_comm _ _
  · intro h
    calc (V.valuation c)⁻¹ * V.valuation a ≤ (V.valuation c)⁻¹ * (m * V.valuation c) :=
          mul_le_mul_right h _
      _ = m := by rw [mul_comm m, inv_mul_cancel_left₀ h0]

end subquotient_transport

theorem subquotient_transport : ProjectionTransportReduction := by
  intro hSub L Ω K _ _ _ _ _ t x ht hx W W' _ _ _ _ _ G A' π
  have := hx.closed
  obtain ⟨G₀, S, hS, hG₀⟩ := hSub L Ω K t x ht hx W G A'
  have hA' : ∀ V γ y, y ∈ boundedSpan V γ (G₀ : Set W) → y ∈ A' := fun V γ y h => ((hG₀ V γ y).mp h).1
  refine ⟨G₀.image π, finsetDivisor K S, fun hG => ?_, fun A w hw M hk hA => ?_⟩
  · rw [Finset.coe_image, Submodule.span_image]
    congr 1
    apply le_antisymm
    · rw [Submodule.span_le]
      intro g hg
      exact hA' ⊤ 1 g (mem_closure_one_of_mem hg)
    · intro y hy
      have hyMemSpan : y ∈ Submodule.span K (G : Set W) := hG ▸ Submodule.mem_top
      obtain ⟨f, hf⟩ := (Submodule.mem_span_finset).mp hyMemSpan
      have h1 : y ∈ boundedSpan (⊤ : ValuationSubring K) 1 (G : Set W) :=
        mem_boundedSpan_finset_iff.mpr ⟨f, fun g _ => (⊤ : ValuationSubring K).valuation_le_one ⟨f g, trivial⟩,
          hf.2.symm⟩
      have h2 : y ∈ boundedSpan (⊤ : ValuationSubring K) ((divisorValue (finsetDivisor K S) ⊤)⁻¹ * divisorValue (finsetDivisor K S) ⊤)
          (G : Set W) := by
        rwa [inv_mul_cancel₀ (budget_ne_zero _ _)]
      exact mem_span_of ((hG₀ ⊤ _ y).mpr ⟨hy, h2⟩)
  · unfold IsLeadingDivisor
    have hNotMemMapIff : w ∉ A ↔ π w ∉ A.map π := by
      refine not_congr ⟨fun h => ⟨w, h, rfl⟩, fun ⟨z, hz, e⟩ => ?_⟩
      have hd : w - z ∈ A' ⊓ LinearMap.ker π :=
        ⟨sub_mem hw (hA hz), by simp [LinearMap.mem_ker, e]⟩
      simpa using add_mem (hk hd) hz
    have key : ∀ V (a : K) (c : K), c ≠ 0 → V.valuation c = divisorValue (finsetDivisor K S) V →
        ((∃ z ∈ A.map π, a • π w + z ∈ boundedSpan V 1 ((G₀.image π : Finset W') : Set W')) ↔
          ∃ z ∈ A, (c⁻¹ * a) • w + z ∈ boundedSpan V 1 (G : Set W)) := by
      intro V a c hc hValEq47
      rw [Finset.coe_image]
      constructor
      · rintro ⟨_, ⟨z, hz, rfl⟩, h⟩
        obtain ⟨y, hy, e⟩ := exists_preimage_mem_boundedSpan π h
        have hd : y - (a • w + z) ∈ A' ⊓ LinearMap.ker π :=
          ⟨sub_mem (hA' V 1 y hy) (add_mem (A'.smul_mem a hw) (hA hz)), by
            simp [LinearMap.mem_ker, e]⟩
        have hy' := ((hG₀ V 1 y).mp hy).2
        rw [one_mul, ArithmeticCore.BogomolovMiyaokaYauTheory.budget7.subquotient_transport.mem_boundedSpan_iff_inv_smul hc hValEq47] at hy'
        refine ⟨c⁻¹ • (z + (y - (a • w + z))), A.smul_mem _ (add_mem hz (hk hd)), ?_⟩
        convert hy' using 1
        simp only [smul_add, smul_sub, mul_smul]
        abel
      · rintro ⟨z, hz, h⟩
        refine ⟨π (c • z), ⟨c • z, A.smul_mem c hz, rfl⟩, ?_⟩
        have hy : a • w + c • z ∈ boundedSpan V 1 (G₀ : Set W) := by
          refine (hG₀ V 1 _).mpr ⟨add_mem (A'.smul_mem a hw) (hA (A.smul_mem c hz)), ?_⟩
          rw [one_mul, ArithmeticCore.BogomolovMiyaokaYauTheory.budget7.subquotient_transport.mem_boundedSpan_iff_inv_smul hc hValEq47]
          convert h using 1
          simp only [smul_add, smul_smul, inv_mul_cancel₀ hc, one_smul]
        have := map_mem_of_mem π hy
        rw [map_add, map_smul] at this
        exact this
    constructor
    · rintro ⟨hValANeZero, hst⟩
      refine ⟨hNotMemMapIff.mp hValANeZero, fun V hV a => ?_⟩
      obtain ⟨c, hc, hValEq47⟩ := exists_ne_zero_valuation_eq_budget (finsetDivisor K S) V
      rw [key V a c hc hValEq47, hst V hV, divisorValue_add, ArithmeticCore.BogomolovMiyaokaYauTheory.budget7.subquotient_transport.valuation_inv_mul_le_iff hc hValEq47]
    · rintro ⟨hValANeZero, hst⟩
      refine ⟨hNotMemMapIff.mpr hValANeZero, fun V hV a => ?_⟩
      obtain ⟨c, hc, hValEq47⟩ := exists_ne_zero_valuation_eq_budget (finsetDivisor K S) V
      have := hst V hV (c * a)
      rw [key V _ c hc hValEq47, inv_mul_cancel_left₀ hc, divisorValue_add,
        ← ArithmeticCore.BogomolovMiyaokaYauTheory.budget7.subquotient_transport.valuation_inv_mul_le_iff hc hValEq47 (c * a), inv_mul_cancel_left₀ hc] at this
      exact this

end ArithmeticCore.BogomolovMiyaokaYauTheory.budget7
