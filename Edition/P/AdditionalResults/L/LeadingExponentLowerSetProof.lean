/- Reading edition
Shows coefficient spaces are closed under finite products and derivation-shifted
coefficients, and that leading exponents multiply additively, to prove the leading
exponent set is a lower set with counting bounds.
-/

import P.AdditionalResults.T.TaylorExpansionBoxesAndVanishingOrders
import P.AdditionalResults.D.DegLexLeadingMonomials

set_option autoImplicit false
noncomputable section
namespace UniformBounds2.ResidueFieldSpecialization
open MvPowerSeries Set

section
variable {k F K σ : Type} [Field k] [Field F] [Field K] [Algebra k F] [Algebra F K] [Algebra k K] {τ : F →ₐ[k] MvPowerSeries σ F}

theorem filteredWindow_mem_coefficientSpace {ι : Type} [Fintype ι] {U : Set K} (u : ι → K) (c : ι → F) (h : ∀ i, u i ∈ U) : filteredWindow τ u c ∈ filteredSeriesSet τ U := by
  refine ⟨Fintype.card ι, u ∘ (Fintype.equivFin ι).symm, c ∘ (Fintype.equivFin ι).symm, ?_, ?_⟩
  · rintro _ ⟨i, rfl⟩
    exact h _
  · exact ((Fintype.equivFin ι).symm.sum_comp fun i => C (u i) * map (algebraMap F K) (τ (c i))).symm

theorem mul_mem_coefficientSpace3 {U U' : Submodule k K} {s s' : MvPowerSeries σ K} (h : s ∈ filteredSeriesSet τ (U : Set K)) (h' : s' ∈ filteredSeriesSet τ (U' : Set K)) :
    s * s' ∈ filteredSeriesSet τ ((U * U' :) : Set K) := by
  obtain ⟨n, u, c, hu, rfl⟩ := h
  obtain ⟨n', u', c', hu', rfl⟩ := h'
  have e : filteredWindow τ u c * filteredWindow τ u' c' = filteredWindow τ (fun p : Fin n × Fin n' => u p.1 * u' p.2) fun p => c p.1 * c' p.2 := by
    simp only [filteredWindow, Finset.sum_mul_sum, Fintype.sum_prod_type, map_mul]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [e]
  exact filteredWindow_mem_coefficientSpace _ _ fun p => Submodule.mul_mem_mul (hu ⟨_, rfl⟩) (hu' ⟨_, rfl⟩)

theorem one_mem_coefficientSpace : (1 : MvPowerSeries σ K) ∈ filteredSeriesSet τ ((1 : Submodule k K) : Set K) := by
  have e : (1 : MvPowerSeries σ K) = filteredWindow τ (fun _ : Unit => (1 : K)) fun _ => 1 := by simp [filteredWindow]
  rw [e]
  exact filteredWindow_mem_coefficientSpace _ _ fun _ => Submodule.one_le.1 le_rfl

theorem prod_mem_coefficientSpace_pow {ι : Type} (T : Finset ι) {U : Submodule k K} {s : ι → MvPowerSeries σ K} (h : ∀ i, s i ∈ filteredSeriesSet τ (U : Set K)) :
    ∏ i ∈ T, s i ∈ filteredSeriesSet τ ((U ^ T.card :) : Set K) := by
  classical
  induction T using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.card_empty, pow_zero]; exact one_mem_coefficientSpace
  | insert a T ha ih => rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, pow_succ']; exact mul_mem_coefficientSpace3 (h a) ih

theorem coeff_filteredWindow_derivation [Fintype σ] [DecidableEq σ] {t : σ → F} {D : σ → Derivation k F F} (T : IsTaylorExpansion t D τ) {ι : Type} [Fintype ι] (u : ι → K) (c : ι → F) (i : σ) (α : σ →₀ ℕ) :
    coeff α (filteredWindow τ u fun j => D i (c j)) = (α i + 1) * coeff (α + Finsupp.single i 1) (filteredWindow τ u c) := by
  simp only [filteredWindow, map_sum, coeff_C_mul, coeff_map, T.shiftDerivation, Finset.mul_sum, map_mul, map_add, map_natCast, map_one]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring
end

theorem isLeadingExponent_prod {K ι : Type} [Field K] {q : ℕ} (T : Finset ι) {s : ι → MvPowerSeries (Fin q) K} {γ : ι → Fin q →₀ ℕ} (h : ∀ i, IsLeadingDegLexExponent (s i) (γ i)) :
    IsLeadingDegLexExponent (∏ i ∈ T, s i) (∑ i ∈ T, γ i) := by
  classical
  induction T using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.sum_empty]; exact isLeadingExponent_one
  | insert a T ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha]; exact (h a).mul ih

theorem zeta_zeros_proof : UniformBounds2.ZetaTheory := by
  intro k F K _ _ _ _ _ _ _ _ _ _ q t D τ U T _
  haveI := charZero_of_algebra k K
  have low : IsLowerSet (leadingExponents τ (U : Set K)) := by
    refine isLowerSet_of_sub_single ?_
    rintro γ i ⟨_, ⟨n, u, c, hu, rfl⟩, h⟩
    exact ⟨_, ⟨n, u, fun j => D i (c j), hu, rfl⟩, IsLeadingDegLexExponent.shiftDerivation h (coeff_filteredWindow_derivation T u c i)⟩
  refine ⟨low, fun s hs h0 => ?_, fun B N hB hN => ?_⟩
  · obtain ⟨γ, h⟩ := exists_lead_of_ne_zero h0
    exact ⟨γ, ⟨s, hs, h⟩, h.order⟩
  have hExistsS : ∀ i, ∃ s ∈ filteredSeriesSet τ (U : Set K), IsLeadingDegLexExponent s (Finsupp.single i N) := by
    intro i
    obtain ⟨γ, hγ, l⟩ := exists_large_coord_of_ncard_gt hB hN i
    exact low (Finsupp.single_le_iff.2 l) hγ
  choose s hs hl using hExistsS
  have L := isLeadingExponent_prod Finset.univ hl
  have S := prod_mem_coefficientSpace_pow Finset.univ hs
  rw [Finset.card_univ, Fintype.card_fin] at S
  obtain ⟨ω, hω, hw⟩ := exists_pos_weight_strictMono_of_degLex (∑ i : Fin q, Finsupp.single i N)
  refine ⟨Fin q, inferInstance, inferInstance, t, D, τ, ω, _, T, fun i => ⟨hω i, ?_⟩, _, S, L.1, fun γ' hGamma h => hw γ' ?_⟩
  · simp [Finsupp.finset_sum_apply, Finsupp.single_apply]
  · exact lt_of_le_of_ne (L.2 γ' h) fun e => hGamma (toDegLex.injective e).symm

end UniformBounds2.ResidueFieldSpecialization
