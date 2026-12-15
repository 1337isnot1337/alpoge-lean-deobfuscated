/- Reading edition
Proves the affine shift from base statement by unpacking the standing context into
vanishing order multiplicativity, additive valuation, and value at zero facts about
places.
-/

import P.Arithmetic.D.DerivedImageProgramStatements
import P.Arithmetic.T.TensorBoxesOrthonormalFramesAndDivisorWeights

namespace ArithmeticCore.ValuedFunctionFields.riemannRoch

open Module TensorProduct
open scoped NNReal Classical

theorem unique_diagonal_place_of_inputs : UniqueDiagonalPlaceOfInputs := by
  intro hc hK hSK hHyp k F _ _ _ _ X hg Q
  have hM := hc.existence3
  have hA := hc.dualSpan
  have hC := hc.valZero
  have hV := hc.valMul
  have hK0 : ∀ P', Q.IsRegularOnSecondFactor P' → Q.Y.K P' = 0 := fun P' hm => ((hSK k F X hg Q).2 P' hm).1
  have uniq : ∀ Δ₁ Δ₂ : Place5 Q.Φ Q.G, Q.IsDiagonalPlace Δ₁ → Q.IsDiagonalPlace Δ₂ → Δ₁ = Δ₂ := by
    intro Δ₁ Δ₂ h₁ h₂
    by_contra hNonzero
    have hm₁ : ∀ f, Δ₁.OrderAtLeast3 0 (Q.j f) := h₁.1
    have hm₂ : ∀ f, Δ₂.OrderAtLeast3 0 (Q.j f) := h₂.1
    obtain ⟨E, hE⟩ : ∃ E : Divisor2 Q.Φ Q.G, E = (3 : ℤ) • Q.Y.K - Finsupp.single Δ₂ 1 := ⟨_, rfl⟩
    have hg' : (2 : ℤ) ≤ genus2 Q.Φ Q.G := by rw [Q.genus_eq]; exact_mod_cast hg
    have hGenusLe : 2 * (genus2 Q.Φ Q.G : ℤ) ≤ E.indexWeight := by
      rw [hE, degree_sub, degree_zsmul2, degree_single7, hc.degreeAdd _ _ Q.Y]
      linarith
    obtain ⟨q, hqAux, hqTail, hqSpec⟩ := ((hK Q.Φ Q.G Q.Y).2 E).2.2.2.2.1 hGenusLe Δ₁
    have hEDelta2 : E Δ₂ = -1 := by
      rw [hE, Finsupp.sub_apply, Finsupp.smul_apply, hK0 Δ₂ h₂.1, Finsupp.single_eq_same]
      norm_num
    have hEDelta1 : E Δ₁ = 0 := by
      rw [hE, Finsupp.sub_apply, Finsupp.smul_apply, hK0 Δ₁ h₁.1, Finsupp.single_eq_of_ne hNonzero]
      norm_num
    have hq3 : q ∈ Q.Y.R 3 0 := by
      refine riemann_roch_space_mono hc.spaceMono ?_ hqAux
      rw [Finsupp.le_def]
      intro P
      have h0 : (0 : ℤ) ≤ Finsupp.single Δ₂ 1 P := by
        rw [Finsupp.single_apply]; split_ifs <;> norm_num
      rw [hE, Finsupp.sub_apply, Finsupp.add_apply, Finsupp.coe_zero, Pi.zero_apply, add_zero]
      linarith
    rw [(hHyp k F X hg Q).2.2 3 (by norm_num)] at hq3
    have hSpanVal : ∀ g ∈ Submodule.span Q.Φ (Q.j '' X.R 3 0), Δ₁.OrderAtLeast3 0 g ∧ Δ₂.OrderAtLeast3 0 g ∧ Δ₁.val g = Δ₂.val g := by
      intro g hgs
      induction hgs using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨f, -, rfl⟩ := hx
        exact ⟨hm₁ f, hm₂ f, by rw [h₁.2 f, h₂.2 f]⟩
      | zero =>
        have e₁ := Δ₁.valuation_algebraMap_eq_one3 hM hA hC hV 0
        have e₂ := Δ₂.valuation_algebraMap_eq_one3 hM hA hC hV 0
        rw [map_zero] at e₁ e₂
        exact ⟨Δ₁.upperTail_zero2 0, Δ₂.upperTail_zero2 0, by rw [e₁, e₂]⟩
      | add x y _ _ hx hy =>
        exact ⟨hA _ _ Δ₁ 0 _ _ hx.1 hy.1, hA _ _ Δ₂ 0 _ _ hx.2.1 hy.2.1, by
          rw [Δ₁.val_add16 hM hA hC hV hx.1 hy.1, Δ₂.val_add16 hM hA hC hV hx.2.1 hy.2.1, hx.2.2, hy.2.2]⟩
      | smul c x _ hx =>
        rw [Algebra.smul_def]
        have g₁ := Δ₁.ordGe_zero_algebraMap hC c
        have g₂ := Δ₂.ordGe_zero_algebraMap hC c
        refine ⟨by simpa using Δ₁.bounded_mul67 hM g₁ hx.1, by simpa using Δ₂.bounded_mul67 hM g₂ hx.2.1, ?_⟩
        rw [Δ₁.val_mul50 hM hA hC hV g₁ hx.1, Δ₂.val_mul50 hM hA hC hV g₂ hx.2.1, Δ₁.valuation_algebraMap_eq_one3 hM hA hC hV,
          Δ₂.valuation_algebraMap_eq_one3 hM hA hC hV, hx.2.2]
    have key := hSpanVal q hq3
    have hTailQ := (hc.spaceMono _ _ E q).1 hqAux
    have h2 : Δ₂.OrderAtLeast3 1 q := by have := hTailQ Δ₂; rwa [hEDelta2, neg_neg] at this
    have hValZero : Δ₂.val q = 0 := Δ₂.val_eq_measure hM hA hC hV (by rwa [map_zero, sub_zero])
    have h1 := Δ₁.sub_val_upperTail hV key.1
    rw [key.2.2, hValZero, map_zero, sub_zero, Δ₁.upperTail_iff_of_ne_zero hqTail] at h1
    rw [hEDelta1, add_zero] at hqSpec
    omega
  let φ := Algebra.TensorProduct.productMap (IsScalarTower.toAlgHom k Q.Φ Q.G) Q.j
  let ev := Algebra.TensorProduct.productMap (AlgHom.id k Q.Φ) Q.i
  let ψ := AlgEquiv.ofInjective φ Q.inj
  let evalHom : φ.range.toSubring →+* Q.Φ := ev.toRingHom.comp (ψ.symm : φ.range →+* Q.Φ ⊗[k] F)
  have hφ : ∀ (c : Q.Φ) (f : F), φ (c ⊗ₜ f) = algebraMap Q.Φ Q.G c * Q.j f := fun c f => by
    simp [φ, Algebra.TensorProduct.productMap_apply_tmul]
  have hEvTmul : ∀ (c : Q.Φ) (f : F), ev (c ⊗ₜ f) = c * Q.i f := fun c f => by
    simp [ev, Algebra.TensorProduct.productMap_apply_tmul]
  have hI : RingHom.ker evalHom ≠ ⊤ := by
    rw [Ne, Ideal.eq_top_iff_one, RingHom.mem_ker, map_one]
    exact one_ne_zero
  obtain ⟨B, hAB, hIB⟩ := Ideal.image_subset_nonunits_valuationSubring _ hI
  have hRangeMem : ∀ x, φ x ∈ φ.range.toSubring := fun x => AlgHom.mem_range_self φ x
  have hdiff : ∀ f : F, Q.j f - algebraMap Q.Φ Q.G (Q.i f) ∈ B.nonunits := by
    intro f
    refine hIB ⟨ψ (1 ⊗ₜ f - Q.i f ⊗ₜ 1), ?_, ?_⟩
    · show ev (ψ.symm (ψ (1 ⊗ₜ f - Q.i f ⊗ₜ 1))) = 0
      rw [AlgEquiv.symm_apply_apply, map_sub, hEvTmul, hEvTmul, one_mul, map_one, mul_one, sub_self]
    · show ((ψ (1 ⊗ₜ f - Q.i f ⊗ₜ 1) : φ.range) : Q.G) = _
      rw [AlgEquiv.ofInjective_apply, map_sub, hφ, hφ, map_one, one_mul, map_one, mul_one]
  have hjMem : ∀ f : F, Q.j f ∈ B := fun f => by
    have := hAB (hRangeMem (1 ⊗ₜ f))
    rwa [hφ, map_one, one_mul] at this
  have hAlgMem : ∀ c : Q.Φ, algebraMap Q.Φ Q.G c ∈ B := fun c => by
    have := hAB (hRangeMem (c ⊗ₜ 1))
    rwa [hφ, map_one, mul_one] at this
  have hNonzero : B ≠ ⊤ := by
    intro htop
    have h := (B.mem_nonunits_iff_or).1 (hdiff X.x)
    rw [htop] at h
    rcases h with h | h
    · have := congrArg Q.Y.D h
      rw [map_sub, ← Q.frame.1, Q.Y.hD, Derivation.map_algebraMap, sub_zero, map_zero] at this
      exact one_ne_zero this
    · exact h (ValuationSubring.mem_top _)
  let Δ : Place5 Q.Φ Q.G := ⟨B, hAlgMem, hNonzero⟩
  have hNonunitsTail : ∀ x ∈ B.nonunits, Δ.OrderAtLeast3 1 x := by
    intro x hx
    by_cases hx0 : x = 0
    · exact Or.inl hx0
    have hxB : x ∈ B := (B.valuation_le_one_iff x).1 ((B.mem_nonunits_iff.1 hx).le)
    have hinv : x⁻¹ ∉ B := ((B.mem_nonunits_iff_or).1 hx).resolve_left hx0
    have h0 : 0 ≤ Δ.order3 x := (Δ.upperTail_iff_of_ne_zero hx0).1 ((hc.hMemIff _ _ Δ x).1 hxB)
    right
    by_contra hlt
    have hx1 : Δ.order3 x⁻¹ = 0 := by rw [Δ.valuation_order_inv hM hx0]; omega
    exact hinv ((hc.hMemIff _ _ Δ x⁻¹).2 (Or.inr hx1.symm.le))
  have hΔ : Q.IsDiagonalPlace Δ := by
    refine ⟨fun f => (hc.hMemIff _ _ Δ (Q.j f)).1 (hjMem f), fun f => Δ.val_eq_measure hM hA hC hV (hNonunitsTail _ (hdiff f))⟩
  exact ⟨Δ, hΔ, fun Δ' h' => uniq Δ' Δ h' hΔ⟩

end ArithmeticCore.ValuedFunctionFields.riemannRoch
