/- Reading edition
Proves an interpolation step for expansion data by extracting square-root and auxiliary
bounds and combining them with finite-rank trace axioms.
-/

import P.Arithmetic.I.IndexShiftOfGradedFiltrations

noncomputable section

open scoped Classical

namespace ArithmeticCore.ValuedFunctionFields.Conjugation

open Finset FiltrationShift

theorem interpolation_step : InterpolationStep := by
  intro hFAux hB hSp k A B ι _ _ _ Y n boxTensor Γ π D e r q T α N τ hG hT hα hτ
  obtain ⟨s, hs1, hsProp, hAuxBound, hsAux⟩ := hSp k A B ι Y n boxTensor Γ π D e r q hG
  obtain ⟨m, hm1, hmProp⟩ := hτ
  beta_reduce at hm1 hmProp
  obtain ⟨supportSet, hSupportMem, hSupportProp⟩ := hT.hExistsBound6
  have hoff : ∀ β ∈ boxTensor, β ∉ D.image π := fun β hβ h => by
    obtain ⟨x, hx, rfl⟩ := mem_image.1 h
    exact hG.off x hx hβ
  have hAlphaVanish : ∀ x ∈ D, ∀ i < 1 - (N : ℤ), α (π x) i = 0 := fun x hx i hi =>
    hα _ _ (by simp only [mem_image_of_mem π hx, ↓reduceIte]; exact hi)
  have hnd : ∀ β ∈ boxTensor, ∀ i < 1, α β i = 0 := fun β hβ i hi =>
    hα _ _ (by simp only [hoff β hβ, hβ, ↓reduceIte]; exact hi)
  have hAlphaOff : ∀ β, β ∉ D.image π → β ∉ boxTensor → ∀ i < 0, α β i = 0 := fun β hb hβ i hi =>
    hα _ _ (by simp only [hb, hβ, ↓reduceIte]; exact hi)
  have hTShiftD : ∀ x ∈ D, ∀ f, Y.G (π x) 0 f → Y.G (π x) (-N) (T f) := fun x hx f hf =>
    order_bound_apply_of_coeff_vanishing hB hT hf (hAlphaVanish x hx) (by omega)
  have hTShiftBox : ∀ β ∈ boxTensor, ∀ f, Y.G β (-n) f → Y.G β (1 - n) (T f) := fun β hβ f hf =>
    order_bound_apply_of_leading_term_cancel hB hT hf (hnd β hβ) (by ring) (by omega)
  have hTPreserve : ∀ β ∉ D.image π, ∀ f, Y.G β 0 f → Y.G β 0 (T f) := fun β hb f hf => by
    by_cases hβ : β ∈ boxTensor
    · exact order_bound_apply_of_coeff_vanishing hB hT hf (hnd β hβ) (by omega)
    · exact order_bound_apply_of_leading_term_cancel hB hT hf (hAlphaOff β hb hβ) (by ring) (by omega)
  set S : Finset (B × ℕ) := D.image π ×ˢ range N ∪ boxTensor ×ˢ range (n - 1).toNat
  have hdisj : Disjoint (D.image π ×ˢ range N) (boxTensor ×ˢ range (n - 1).toNat) :=
    disjoint_left.2 fun y h1 h2 => hoff y.1 (mem_product.1 h2).1 (mem_product.1 h1).1
  have hsum : ∀ {M : Type} [AddCommMonoid M] (g : B × ℕ → M), ∑ y ∈ S, g y =
      ∑ x ∈ D, ∑ j ∈ range N, g (π x, j) + ∑ β ∈ boxTensor, ∑ j ∈ range (n - 1).toNat, g (β, j) :=
    fun g => by
    rw [sum_union hdisj, sum_product, sum_image hG.inj, sum_product]
  have hSupportSubset6 : ∀ g, (∀ y ∈ (Y.coordinateForm g).support, y ∈ S) →
      s (Y.coordinateForm g) = ∑ x ∈ D, ∑ j ∈ range N, Y.c (π x) (negativeSucc j) g • e x j := fun g hg => by
    have h1 : Y.coordinateForm g = ∑ y ∈ S, Finsupp.single y (Y.coordinateForm g y) := by
      conv_lhs => rw [← Finsupp.sum_single (Y.coordinateForm g)]
      exact Finsupp.sum_of_support_subset _ hg _ fun _ _ => Finsupp.single_zero _
    rw [h1, map_sum, hsum]
    have h2 : ∑ β ∈ boxTensor, ∑ j ∈ range (n - 1).toNat, s (Finsupp.single (β, j) (Y.coordinateForm g (β, j))) = 0 :=
      sum_eq_zero fun β hβ => sum_eq_zero fun j hj => by
        rw [← Finsupp.smul_single_one, map_smul, hsAux β hβ j (by have := mem_range.1 hj; omega), smul_zero]
    rw [h2, add_zero]
    refine sum_congr rfl fun x hx => sum_congr rfl fun j _ => ?_
    rw [← Finsupp.smul_single_one, map_smul, hAuxBound x hx j, Y.polarPart_apply]
  have hBoxFiltration : ∀ f, (∀ β ∉ boxTensor, Y.G β 0 f) → (∀ β ∈ boxTensor, Y.G β (-n) f) →
      ∀ y ∈ (Y.coordinateForm (T f)).support, y ∈ S := by
    rintro f h0 hn ⟨β, i⟩ hy
    rw [Finsupp.mem_support_iff, Y.polarPart_apply] at hy
    by_cases hb : β ∈ D.image π
    · refine mem_union_left _ (mem_product.2 ⟨hb, mem_range.2 ?_⟩)
      obtain ⟨x, hx, rfl⟩ := mem_image.1 hb
      by_contra hi
      exact hy (hTShiftD x hx f (h0 _ (hG.off x hx)) (negativeSucc i) (by unfold negativeSucc; omega))
    · by_cases hβ : β ∈ boxTensor
      · refine mem_union_right _ (mem_product.2 ⟨hβ, mem_range.2 ?_⟩)
        by_contra hi
        exact hy (hTShiftBox β hβ f (hn β hβ) (negativeSucc i) (by unfold negativeSucc; omega))
      · exact absurd (hTPreserve β hb f (h0 β hβ) (negativeSucc i) (by unfold negativeSucc; omega)) hy
  have hq : ∀ i, q i ∈ Γ ∧ ∀ β ∉ boxTensor, Y.G β 0 (q i) := fun i =>
    (hG.span (q i)).1 (Submodule.subset_span ⟨i, rfl⟩)
  have hSplitApp := (hFAux k A A).2.2.2.2.1 r q m ((LinearMap.id - s ∘ₗ Y.coordinateForm) ∘ₗ T) hG.free (fun f => hs1 (T f))
    fun i => by
      change T (q i) - s (Y.coordinateForm (T (q i))) = _
      rw [hSupportSubset6 _ (hBoxFiltration _ (hq i).2 (hG.up _ (hq i).1))]
      exact sub_eq_of_eq_add (hm1 i)
  have hdiag : ∀ β j, Y.blockDiagonalEndomorphism T (Finsupp.single (β, j) 1) (β, j) = α β 1 * ((negativeSucc j + n : ℤ) : k) := by
    intro β j
    simp only [Scheme2.blockDiagonalEndomorphism, Finsupp.linearCombination_single, one_smul, Finsupp.filter_apply, Scheme2.polarPart_apply,
      ↓reduceIte]
    change Y.m T β (negativeSucc j) (negativeSucc j) = _
    rw [hT.entry, sub_self, zero_add, mul_one]
  have hF := (hFAux k A A).2.2.2.2.2 (B × ℕ) S (Y.coordinateForm ∘ₗ T ∘ₗ s - Y.blockDiagonalEndomorphism T) fun v => by
    rintro ⟨β, i⟩ hy
    by_contra hyS
    apply Finsupp.mem_support_iff.1 hy
    have hloc : ∀ f', Y.G β 0 f' → Y.c β (negativeSucc i) (T f') = 0 := by
      intro f' hf'
      by_cases hb : β ∈ D.image π
      · obtain ⟨x, hx, rfl⟩ := mem_image.1 hb
        have hNLe : N ≤ i := by
          by_contra h
          exact hyS (mem_union_left _ (mem_product.2 ⟨hb, mem_range.2 (by omega)⟩))
        exact hTShiftD x hx f' hf' (negativeSucc i) (by unfold negativeSucc; omega)
      · exact hTPreserve β hb f' hf' (negativeSucc i) (by unfold negativeSucc; omega)
    have h1 := ((hB k A B Y).2.2 T supportSet hSupportMem hSupportProp).2.2.2 (s v) β i hloc
    change Y.coordinateForm (T (s v)) (β, i) - Y.blockDiagonalEndomorphism T v (β, i) = 0
    rw [h1, show Y.blockDiagonalEndomorphism T (Y.coordinateForm (s v)) (β, i) - Y.blockDiagonalEndomorphism T v (β, i) = -Y.blockDiagonalEndomorphism T (v - Y.coordinateForm (s v)) (β, i) by
      rw [map_sub, Finsupp.sub_apply]; ring, neg_eq_zero, Scheme2.blockDiagonalEndomorphism, Finsupp.linearCombination_apply,
      Finsupp.sum_apply]
    refine sum_eq_zero fun ⟨β', j⟩ hx => ?_
    obtain ⟨hx1, hx2⟩ := hsProp v _ hx
    dsimp only
    rw [Finsupp.smul_apply, Finsupp.filter_apply]
    split_ifs with hbx
    · simp only at hbx hx1 hx2
      subst hbx
      have hi : n ≤ (i : ℤ) + 1 := by
        by_contra h
        exact hyS (mem_union_right _ (mem_product.2 ⟨hx1, mem_range.2 (by omega)⟩))
      rw [Y.polarPart_apply, smul_eq_mul]
      refine mul_eq_zero_of_right _ (coeff_apply_eq_zero_of_terms_eq_zero hB hT (order_bound_dual_element β (negativeSucc j)) fun l hl => ?_)
      rcases lt_or_ge (negativeSucc i - l + 1) 1 with h | h
      · rw [hnd β hx1 _ h, zero_mul]
      · have e1 : negativeSucc i - l + 1 = 1 := by unfold negativeSucc at *; omega
        have e2 : l + n * 1 = 0 := by unfold   negativeSucc at *; omega
        rw [e1, e2, Int.cast_zero, mul_zero]
    · rw [smul_zero]
  have hCommute : finiteTrace (Y.coordinateForm ∘ₗ T ∘ₗ s - Y.blockDiagonalEndomorphism T) =
      ∑ x ∈ D, ∑ j ∈ range N, (Y.c (π x) (negativeSucc j) (T (e x j)) - α (π x) 1 * ((negativeSucc j + n : ℤ) : k)) +
        ∑ β ∈ boxTensor, ∑ j ∈ range (n - 1).toNat, -(α β 1 * ((negativeSucc j + n : ℤ) : k)) := by
    rw [hF.2, hsum]
    congr 1
    · refine sum_congr rfl fun x hx => sum_congr rfl fun j _ => ?_
      change Y.coordinateForm (T (s _)) _ - Y.blockDiagonalEndomorphism T _ _ = _
      rw [hAuxBound x hx j, Y.polarPart_apply, hdiag]
    · refine sum_congr rfl fun β hβ => sum_congr rfl fun j hj => ?_
      change Y.coordinateForm (T (s _)) _ - Y.blockDiagonalEndomorphism T _ _ = _
      rw [hsAux β hβ j (by have := mem_range.1 hj; omega), map_zero, map_zero, Finsupp.zero_apply, zero_sub,
        hdiag]
  have hle : LinearMap.range (LinearMap.id - s ∘ₗ Y.coordinateForm) ≤ Submodule.span k (Set.range q) := by
    rintro _ ⟨f, rfl⟩
    exact hs1 f
  have : FiniteDimensional k (Submodule.span k (Set.range q)) :=
    FiniteDimensional.span_of_finite k (Set.finite_range q)
  refine ⟨s, ⟨Submodule.finiteDimensional_of_le hle, ((hFAux k A A).2.2.2.2.2 (B × ℕ) (boxTensor ×ˢ range n.toNat)
    (LinearMap.id - Y.coordinateForm ∘ₗ s) fun v y hy => ?_).1⟩, ?_⟩
  · obtain ⟨h1, h2⟩ := hsProp v y hy
    exact mem_product.2 ⟨h1, mem_range.2 (by omega)⟩
  · change 2 * (finiteTrace ((LinearMap.id - s ∘ₗ Y.coordinateForm) ∘ₗ T) + finiteTrace (Y.coordinateForm ∘ₗ T ∘ₗ s - Y.blockDiagonalEndomorphism T)) = _
    rw [hSplitApp.2, hCommute, hmProp]
    have h3 : ∑ β ∈ boxTensor, ∑ j ∈ range (n - 1).toNat, -(α β 1 * ((negativeSucc j + n : ℤ) : k)) =
        -((∑ β ∈ boxTensor, α β 1) * ∑ j ∈ range (n - 1).toNat, ((negativeSucc j + n : ℤ) : k)) := by
      simp only [sum_neg_distrib, ← mul_sum, ← sum_mul]
    rw [h3]
    linear_combination (-∑ β ∈ boxTensor, α β 1) * twice_sum_negative_succ_add_eq_mul_pred (k := k) hG.pos

end ArithmeticCore.ValuedFunctionFields.Conjugation
