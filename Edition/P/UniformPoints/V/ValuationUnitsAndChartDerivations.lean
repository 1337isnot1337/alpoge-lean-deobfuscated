/- Reading edition
Characterizes elements of valuation one, establishes common denominator and derivation
identities, and proves field generation and transcendence basis facts for chart
extensions.
-/

import P.AdditionalResults.H.HeightBoundsAndBoundedSubmodules
set_option autoImplicit false

namespace UniformPoints2.EffectiveAlgebraicCharts.W
open Set IntermediateField UniformBounds2
open BoundContext (Over)
variable {k K F : Type} [Field k] [Field K] [Field F] [Algebra k K] {O : ValuationSubring K} {s : Set K}

theorem valuation_eq_one_iff_mem_and_inv {x : K} : O.valuation x = 1 ↔ x ≠ 0 ∧ x ∈ O ∧ x⁻¹ ∈ O := by
  rw [← O.valuation_le_one_iff, ← O.valuation_le_one_iff, map_inv₀]
  exact ⟨fun h => ⟨O.valuation.ne_zero_iff.1 (h.trans_ne one_ne_zero), h.le, by rw [h, inv_one]⟩,
    fun h => h.2.1.antisymm ((inv_le_one₀ (O.valuation.pos_iff.2 h.1)).1 h.2.2)⟩
theorem flattenMatrix (j : F →+* K) {c : F} : (O.comap j).valuation c = 1 ↔ O.valuation (j c) = 1 := by
  rw [valuation_eq_one_iff_mem_and_inv, valuation_eq_one_iff_mem_and_inv, ValuationSubring.mem_comap, ValuationSubring.mem_comap, map_inv₀, map_ne_zero]
theorem valuation_eq_one_of_mul_eq_one2 {x y : K} (a : x ∈ O) (b : y ∈ O) (h : O.valuation (x * y) = 1) : O.valuation x = 1 := by
  rw [← O.valuation_le_one_iff] at a b
  rw [map_mul] at h
  exact a.antisymm (h.ge.trans (mul_le_of_le_one_right' b))
theorem sub2 (o : Over k O) (h : ∀ a ∈ s, a ∈ O) {a : K} (m : a ∈ Algebra.adjoin k s) : a ∈ O := by
  induction m using Algebra.adjoin_induction with
  | mem x p => exact h x p
  | algebraMap c => exact o c
  | add _ _ _ _ p q => exact add_mem p q
  | mul _ _ _ _ p q => exact mul_mem p q
theorem derivation_mem_adjoin_of_generators2 (δ : Derivation k K K) (h : ∀ a ∈ s, δ a ∈ Algebra.adjoin k s) {a : K} (m : a ∈ Algebra.adjoin k s) : δ a ∈ Algebra.adjoin k s := by
  induction m using Algebra.adjoin_induction with
  | mem x p => exact h x p
  | algebraMap c => rw [δ.map_algebraMap]; exact zero_mem _
  | add _ _ _ _ p q => rw [map_add]; exact add_mem p q
  | mul _ _ a b p q => rw [δ.leibniz]; exact add_mem (mul_mem a q) (mul_mem b p)
theorem den (al : Algebra.IsAlgebraic (Algebra.adjoin k s) K) (c : K) :
    ∃ d ≠ (0 : K), ∀ O : ValuationSubring K, Over k O → (∀ a ∈ s, a ∈ O) → d ∈ O ∧ d * c ∈ O := by
  obtain ⟨d, d0, i⟩ := (al.isAlgebraic c).exists_integral_multiple
  refine ⟨d, fun e => d0 (Subtype.ext e), fun O o h => ⟨sub2 o h d.2, ?_⟩⟩
  have := i.map_of_comp_eq ((algebraMap (Algebra.adjoin k s) K).codRestrict O fun x => sub2 o h x.2) (RingHom.id K) rfl
  obtain ⟨y, e⟩ := IsIntegrallyClosed.isIntegral_iff.1 this
  have e' : (y : K) = d * c := e
  exact e' ▸ y.2
theorem derivation_div_self_sub (δ : Derivation k K K) {u b e l : K} (n : u - b ≠ 0) (p : δ u = e * u) (q : δ b = l * b) : δ (u / (u - b)) = u / (u - b) * (u / (u - b) - 1) * (l - e) := by
  rw [δ.leibniz_div, map_sub, p, q]
  simp only [smul_eq_mul]
  field_simp
  ring
theorem hErrorLe (δ : Derivation k K K) {u w : K} (n : w ≠ 0) (h : u = w ∨ u = w⁻¹) (p : δ w = w ∨ δ w = 0) : ∃ e : ℤ, δ u = e * u := by
  rcases h with rfl | rfl <;> rcases p with p | p
  · exact ⟨1, by simp [p]⟩
  · exact ⟨0, by simp [p]⟩
  · exact ⟨-1, by rw [δ.leibniz_inv, p, smul_eq_mul]; field_simp; simp⟩
  · exact ⟨0, by simp [δ.leibniz_inv, p]⟩
theorem over_of_adapted_coordinates {σ : Type} [DecidableEq σ] {u : σ → K} {i : σ} (d : IsValuationAdaptedBasis k O u i) : Over k O := fun c => by
  by_cases z : c = 0
  · rw [z, map_zero]
    exact zero_mem _
  · have := d.2.2 (MvPolynomial.C c) (MvPolynomial.C_ne_zero.2 z) (by simp)
    rw [MvPolynomial.aeval_C] at this
    exact (O.valuation_le_one_iff _).1 this.le
theorem is_algebraic_adjoin_mono {s' : Set K} (l : s ⊆ s') (a : Algebra.IsAlgebraic (adjoin k s) K) : Algebra.IsAlgebraic (adjoin k s') K :=
  ⟨fun x => (a.isAlgebraic x).ringHom_of_comp_eq (IntermediateField.inclusion (adjoin.mono k _ _ l)).toRingHom (RingHom.id K) (RingHom.injective _) rfl⟩
theorem singleton_transcendence_basis {w : K} (t : Transcendental k w) (top : adjoin k {w} = ⊤) : IsTranscendenceBasis k fun _ : Fin 1 => w :=
  (algebraicIndependent_unique_type_iff.2 t).isTranscendenceBasis_iff_isAlgebraic.2 (isAlgebraic_adjoin_iff_top.1
    (is_algebraic_adjoin_mono (singleton_subset_iff.2 ⟨0, rfl⟩) ⟨fun x => isAlgebraic_algebraMap (⟨x, top.ge mem_top⟩ : adjoin k {w})⟩))
theorem homogeneous_coefficients_reindex2 {σ τ : Type} [DecidableEq σ] [DecidableEq τ] {z : σ → K} {D : σ → Derivation k K K} (f : TranscendenceBasisWithDualDerivations z D) (ε : τ ≃ σ) : TranscendenceBasisWithDualDerivations (z ∘ ε) (D ∘ ε) :=
  ⟨f.fg, f.tb.comp_equiv ε, fun _ _ => (f.dual _ _).trans (if_congr ε.apply_eq_iff_eq rfl rfl)⟩
theorem eq_top_of_base_and_generator_mem [Algebra k F] [Algebra F K] [IsScalarTower k F K] {w : K} (top : adjoin F {w} = ⊤) (E : IntermediateField k K) (h : ∀ c, algebraMap F K c ∈ E) (m : w ∈ E) : E = ⊤ :=
  top_unique fun x _ => (adjoin_simple_le_iff (K := E.toSubfield.toIntermediateField h)).2 m (top.ge (mem_top (x := x)))

end UniformPoints2.EffectiveAlgebraicCharts.W
