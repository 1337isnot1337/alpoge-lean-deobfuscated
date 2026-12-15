/- Reading edition
Compares ratios of maximal derivative valuations to local parameter valuations, constructs
nonzero curve derivations in characteristic zero, and combines uniform bounds to establish
compatibility.
-/

import P.Arithmetic.H.HeightComparisonHypothesisLadder

noncomputable section
namespace ArithmeticCore.Pipeline.Localization5
open CategoryTheory AlgebraicGeometry Module IntermediateField KaehlerDifferential
open SmoothCurveData SmoothCurveData.WeightedCopyFamily SmoothCurveData.MainAssembly

namespace DerivationRatioComparison
variable {K L : Type} [Field K] [Field L] [Algebra K L]

theorem le {O : ValuationSubring L} {d : Derivation K L L} {κ a a' : L} (hRatioNe3 : κ ≠ 0)
    (h : ∀ f ∈ O, O.valuation (d f) ≤ O.valuation κ) (ha : O.valuation (d a) = O.valuation κ)
    (h' : O.valuation a' < 1) : O.valuation a' ≤ O.valuation a := by
  by_contra n
  rw [not_le] at n
  have p : 0 < O.valuation a' := zero_le.trans_lt n
  have a0 : a' ≠ 0 := fun e => by simp [e] at p
  have hValPos : 0 < O.valuation κ := (Valuation.pos_iff _).2 hRatioNe3
  have hw : O.valuation (a / a') < 1 := by rwa [map_div₀, div_lt_one₀ p]
  have small : ∀ x y : L, O.valuation x < 1 → O.valuation y < 1 → O.valuation (x • d y) < O.valuation κ := by
    intro x y hx hy
    rw [smul_eq_mul, map_mul]
    exact (mul_le_mul_right (h y ((O.valuation_le_one_iff y).1 hy.le)) _).trans_lt (mul_lt_of_lt_one_left hValPos hx)
  have e : d a = a' • d (a / a') + (a / a') • d a' := by rw [← d.leibniz, mul_div_cancel₀ _ a0]
  exact (e ▸ ha).not_lt (Valuation.map_add_lt _ (small _ _ h' hw) (small _ _ hw h'))

theorem target_matches {O : ValuationSubring L} {d : Derivation K L L} {κ κ' a a' : L} (hRatioNe3 : κ / a ≠ 0) (m : a ∈ O) (m' : a' ∈ O)
    (h₁ : ∀ f ∈ O, O.valuation (d f) ≤ O.valuation κ) (h₂ : ∃ f ∈ O, O.valuation (d f) = O.valuation κ)
    (h₃ : O.valuation a < 1 → O.valuation (d a) = O.valuation κ)
    (h₁' : ∀ f ∈ O, O.valuation (d f) ≤ O.valuation κ') (h₂' : ∃ f ∈ O, O.valuation (d f) = O.valuation κ')
    (h₃' : O.valuation a' < 1 → O.valuation (d a') = O.valuation κ') (i : O.valuation a < 1 ↔ O.valuation a' < 1) :
    O.valuation (κ / a) = O.valuation (κ' / a') := by
  obtain ⟨f, hf, e⟩ := h₂
  obtain ⟨f', hf', e'⟩ := h₂'
  have hValEq : O.valuation κ = O.valuation κ' := le_antisymm (e ▸ h₁' f hf) (e' ▸ h₁ f' hf')
  have hNumNe := (div_ne_zero_iff.1 hRatioNe3).1
  rw [map_div₀, map_div₀, hValEq]
  congr 1
  by_cases c : O.valuation a < 1
  · exact le_antisymm (le hNumNe h₁ ((h₃' (i.1 c)).trans hValEq.symm) c) (le hNumNe h₁ (h₃ c) (i.1 c))
  · rw [((O.valuation_le_one_iff a).2 m).antisymm (not_lt.1 c),
      ((O.valuation_le_one_iff a').2 m').antisymm (not_lt.1 (mt i.2 c))]

theorem derivation4 [CharZero K] (C : SmoothCurveData K) : ∃ d : Derivation K C.field C.field, d ≠ 0 := by
  obtain ⟨-, ⟨t, ht⟩, h⟩ := copy_family_assembly.hExtension12 K C.field (copy_family_assembly.hKernelInput K C).1
  have n : D K C.field t ≠ 0 := fun e => one_ne_zero (α := C.field) ((h t ht).1 (by simp [e]))
  rw [Ne, ← Module.forall_dual_apply_eq_zero_iff C.field, not_forall] at n
  obtain ⟨l, hl⟩ := n
  exact ⟨LinearMap.compDer l (D K C.field), fun e => hl (Derivation.congr_fun e t)⟩

theorem ne_zero6 {E : Type} [Field E] {σ : E →+* K} {n : ℕ} {a : Fin n → E} (h : σ ∘ a ≠ 0) : a ≠ 0 := by
  rintro rfl
  exact h (funext fun _ => map_zero σ)

end DerivationRatioComparison
open DerivationRatioComparison

theorem compatibility_of_uniform_bounds (h : FullHypotheses2) : DiscsHypothesis := by
  intro Φ Φ' g m _
  obtain ⟨N, hN⟩ := h.commonBound2 Φ Φ'
  obtain ⟨c, hc⟩ := h.commonConstant Φ.k Φ'.k N Φ.pos Φ'.pos
  refine ⟨c, fun F _ _ P w w' _ hw hw' => ?_⟩
  let K := AlgebraicClosure F
  have : Algebra.IsAlgebraic ℚ K := Algebra.IsAlgebraic.trans ℚ F K
  obtain ⟨⟨C, p, hp⟩, -⟩ := copy_family_assembly.curve_base_change_properties F K P.C
  obtain ⟨x, hx⟩ : ∃ x : C.RationalPoint2, p x.centre2 = P.x.centre2 := ⟨_, curve_base_change_from_expansions.base_change_point_centre hp P.x⟩
  obtain ⟨t, i, hi, hIndexMem, E, _, _, σ, a, b, ha, hb, rfl⟩ := h.specializationData2 Φ m F K P w C p x hw hp hx
  obtain ⟨t', i', hi', hZ', E', _, _, σ', a', b', ha', hb', rfl⟩ := h.specializationData2 Φ' m F K P w' C p x hw' hp hx
  obtain ⟨d, hd⟩ := derivation4 C
  have off : x.centre2 ∉ p ⁻¹' P.Δ := fun e => P.off (hx ▸ e)
  obtain ⟨S, hq, hS⟩ := h.exists_support Φ K ⟨C, t, i, hi⟩ x d hd (fun e => off (hIndexMem ▸ e))
  obtain ⟨S', hq', hS'⟩ := h.exists_support Φ' K ⟨C, t', i', hi'⟩ x d hd (fun e => off (hZ' ▸ e))
  have both : ∀ O : ValuationSubring C.field, Over K O → S.Le S' O ∧ S'.Le S O := fun O hO => by
    obtain ⟨-, e, he⟩ := copy_family_assembly.hKernelInput K C
    obtain ⟨z, hz⟩ := e.surjective ⟨O, hO⟩
    have hz' : O.toSubring = localRing2 z := by rw [← (he z).1, hz]
    obtain ⟨κ, α, m₁, s, h₁, h₂, h₃, h₄⟩ := hS z O hz'
    obtain ⟨κ', α', m₁', s', h₁', h₂', h₃', hFourth⟩ := hS' z O hz'
    have e := target_matches s.1 m₁ m₁' h₁ h₂ h₃ h₁' h₂' h₃' (h₄.trans ((Set.ext_iff.1 (hIndexMem.trans hZ'.symm) z).trans hFourth.symm))
    exact ⟨((h.sizeBound8 _ O _ _ _ _ _ _ Φ.pos S.hBNeZero4 s).2 _ _ _ _ _ _ Φ'.pos S'.hBNeZero4 s').2 e.le,
      ((h.sizeBound8 _ O _ _ _ _ _ _ Φ'.pos S'.hBNeZero4 s').2 _ _ _ _ _ _ Φ.pos S.hBNeZero4 s).2 e.ge⟩
  have all := hN K C.field d S S' (hq ▸ (valuation_ring_comparison copy_family_assembly _ K ⟨C, t, i, hi⟩).1.2.1)
    (hq' ▸ (valuation_ring_comparison copy_family_assembly _ K ⟨C, t', i', hi'⟩).1.2.1) fun O hO => (both O hO).1
  obtain ⟨e, he⟩ := copy_family_assembly.hSections7 K C
  obtain ⟨r₁, r₂⟩ := h.remainder_split Φ K ⟨C, t, i, hi⟩ x d S _ _ _ hq (he x) ha hb
  obtain ⟨r₃, r₄⟩ := h.remainder_split Φ' K ⟨C, t', i', hi'⟩ x d S' _ _ _ hq' (he x) ha' hb'
  obtain ⟨l, hlMem, hl⟩ := h.existsLevel K C.field _ _ _ _ _ _ N _ _ _ _ _ _ _ _ _ (e x).2 r₁ r₂ r₃ r₄ (both _ (e x).2.1).1
    (both _ (e x).2.1).2 all
  exact hc K E E' σ σ' _ _ _ _ a b a' b' l (ne_zero6 ha.1) (ne_zero6 hb.1) (ne_zero6 ha'.1) (ne_zero6 hb'.1) hlMem hl

end ArithmeticCore.Pipeline.Localization5
