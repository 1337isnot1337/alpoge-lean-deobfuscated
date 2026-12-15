/- Reading edition
Proves that the sum of log-norm terms over places of an extension lying over a fixed
finite set of base places is bounded by a constant times the degree, using absolute norms
of primes.
-/

module
public import P.Arithmetic.A.ArithmeticReductionStatements

@[expose] public section

noncomputable section
namespace ArithmeticCore.Complete2
open NumberField Module

namespace PlacesOverFiniteSetBound

private def placeResidueNorm {k : Type} [Field k] [NumberField k] : IndexSet k → ℕ
  | .inl _ => 1
  | .inr v => Ideal.absNorm v.maximalIdeal.asIdeal

private lemma placeWeight_pos {k : Type} [Field k] [NumberField k] (v : IndexSet k) : 0 < placeResidueNorm v := by
  cases v with
  | inl _ => exact one_pos
  | inr v => exact one_pos.trans (NumberField.HeightOneSpectrum.one_lt_absNorm v.maximalIdeal)

private lemma max_inv_ne_one_of_lt_one {a : ℝ} (ha : a < 1) : max a a⁻¹ ≠ 1 := by
  rcases le_or_gt a 0 with h | h
  · exact ne_of_lt (max_lt (by linarith) (by linarith [inv_nonpos.mpr h]))
  · exact ne_of_gt (lt_max_of_lt_right ((one_lt_inv₀ h).mpr ha))

private lemma finitePlace_natCast_le_one {F : Type} [Field F] [NumberField F] (w : FinitePlace F) (n : ℕ) :
    w (n : F) ≤ 1 := by
  rw [← FinitePlace.norm_embedding_eq, ← map_natCast (algebraMap (𝓞 F) F) n]
  exact FinitePlace.norm_le_one F _ _

private lemma norm_prod_placeWeight_lt_one {k : Type} [Field k] [NumberField k] (S : Finset (IndexSet k)) (v : FinitePlace k)
    (hWitness : (.inr v : IndexSet k) ∈ S) : IndexSet.norm (.inr v) ((∏ u ∈ S, placeResidueNorm u : ℕ) : k) < 1 := by
  obtain ⟨m, hm⟩ := Finset.dvd_prod_of_mem placeResidueNorm hWitness
  change v _ < 1
  rw [← FinitePlace.norm_embedding_eq, ← map_natCast (algebraMap (𝓞 k) k), FinitePlace.norm_lt_one_iff_mem, hm,
    Nat.cast_mul]
  exact Ideal.mul_mem_right _ _ (Ideal.absNorm_mem _)

private lemma finite_not_lies_over_infinite {k F : Type} [Field k] [NumberField k] [Field F] [NumberField F] [Algebra k F]
    (w : FinitePlace F) (v : InfinitePlace k) : ¬ IndexSet.IsCompatibleOver (.inr w) (.inl v) := by
  intro h
  have hWitness : IndexSet.norm (.inl v) ((2 : ℕ) : k)⁻¹ < 1 := by
    change v _ ^ v.mult < 1
    rw [map_inv₀, InfinitePlace.map_natCast]
    exact pow_lt_one₀ (by positivity) (by norm_num) InfinitePlace.mult_ne_zero
  have hw := (h _).mpr hWitness
  change w _ < 1 at hw
  rw [map_inv₀, map_natCast, map_inv₀] at hw
  have h2 : 0 < w ((2 : ℕ) : F) := FinitePlace.pos_iff.mpr (by norm_num)
  have := finitePlace_natCast_le_one w 2
  rw [inv_lt_one₀ h2] at hw
  linarith

end PlacesOverFiniteSetBound

open PlacesOverFiniteSetBound in
theorem places_over_finite_set_sum_bound : PlacesOverFiniteSetBound := by
  classical
  intro hL k _ _ S
  let R : ℕ+ := ⟨∏ v ∈ S, placeResidueNorm v, Finset.prod_pos fun v _ => placeWeight_pos v⟩
  refine ⟨2 * finrank ℚ k * Real.log ((R : ℕ) : ℝ), fun F _ _ _ T hT => ?_⟩
  obtain ⟨-, hBoundProp, hfin, hsum, -⟩ := hL F
  have hLogBoundNonneg : ∀ w : IndexSet F, 0 ≤ Real.log (w.bound R) := fun w => Real.log_nonneg (hBoundProp w R R).1
  have hLeLogBound : ∀ w ∈ T, w.logNorm2 ≤ Real.log (w.bound R) := by
    intro w hw
    cases w with
    | inl w => exact hLogBoundNonneg _
    | inr w =>
      refine (hBoundProp _ R R).2.2.2 ?_
      obtain ⟨v, hvMem, hWitness⟩ := hT _ hw
      cases v with
      | inl v => exact absurd hWitness (finite_not_lies_over_infinite w v)
      | inr v =>
        have hlt := (hWitness _).mpr (norm_prod_placeWeight_lt_one S v hvMem)
        rw [map_natCast] at hlt
        exact max_inv_ne_one_of_lt_one hlt
  have hR : ((R : ℕ) : F) ≠ 0 := Nat.cast_ne_zero.mpr R.ne_zero
  have hsupp : (fun w : IndexSet F => Real.log (w.bound R)).support ⊆ ↑((hfin _ hR).1.toFinset ∪ T) := by
    intro w hw
    refine Finset.mem_coe.mpr (Finset.mem_union_left _ ((Set.Finite.mem_toFinset _).mpr ?_))
    intro h1
    apply hw
    simp [IndexSet.bound, h1]
  calc ∑ w ∈ T, w.logNorm2 ≤ ∑ w ∈ T, Real.log (w.bound R) := Finset.sum_le_sum hLeLogBound
    _ ≤ ∑ w ∈ (hfin _ hR).1.toFinset ∪ T, Real.log (w.bound R) :=
        Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_right fun w _ _ => hLogBoundNonneg w
    _ = ∑ᶠ w : IndexSet F, Real.log (w.bound R) := (finsum_eq_sum_of_support_subset _ hsupp).symm
    _ = 2 * finrank ℚ k * Real.log ((R : ℕ) : ℝ) * finrank k F := by
        rw [hsum, ← Module.finrank_mul_finrank ℚ k F]
        push_cast
        ring

end ArithmeticCore.Complete2
