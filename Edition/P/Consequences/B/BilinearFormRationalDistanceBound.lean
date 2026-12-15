/- Reading edition
Shows that ring homomorphisms commute with the bilinear expression αzw + βz + γw + δ and
combines growth bounds with rational-distance data to prove a configuration bound.
-/

module

public import P.Consequences.R.RationalDistanceHeightReductions

@[expose] public section

noncomputable section

namespace ArithmeticResults.HomogeneousMap

open NumberField StatementData ArithmeticCore.V.Vojta AuxiliaryLemmas

private theorem map_bilinearExpr {K L : Type} [Field K] [Field L] (φ : K →+* L)
    (α β γ δ z w : K) :
    φ (bilinearFormValue α β γ δ z w) = bilinearFormValue (φ α) (φ β) (φ γ) (φ δ) (φ z) (φ w) := by
  simp [bilinearFormValue]

private theorem three_pow_double_iterate_add_one_le_lift {G G' : ℕ → ℕ} (h : Lift G G') (g : ℕ) :
    3 ^ (2 * G (G g) + 1) ≤ G' g := by
  have hG := h.1
  have hb : G (G g) ≤ G^[2] g := le_rfl
  have h2 : 2 ≤ G^[2] g := le_trans (by norm_num) (hG.thousand_le_iterate g)
  have h1 : 1 ≤ G^[3] g := le_trans (by norm_num) (hG.up (hG.thousand_le_iterate g) (by norm_num))
  have h3 : 3 ≤ G^[4] g := le_trans (by norm_num) (hG.up (hG.thousand_le_iterate g) (by norm_num))
  exact h.le (hG.twice_pow_le h3 (hG.val_add_le (hG.val_prod_le_add h2 hb) h1)) (by norm_num)

theorem rational_distance_config_bound : NormalizedComplexDistanceReduction := by
  intro G G' hL hD hC hQ hF g S p hS hp hp0 hp1 hp2
  obtain ⟨hinj, hpS, hpd⟩ := hp
  have hdNonneg : ∀ i, BoundedRationalDistance g (p i) 0 := fun i => by rw [← hp0]; exact hpd i 0
  have hBasicBound : ∀ i, BoundedRationalDistance g (p i) 1 := fun i => by rw [← hp1]; exact hpd i 1
  have hZeroMem : (0 : ℂ) ∈ S := by rw [← hp0]; exact hpS 0
  have hOneMem2 : (1 : ℂ) ∈ S := by rw [← hp1]; exact hpS 1
  obtain ⟨F, _, _, τ, φ, hF2, hPhiEq14, hSubsetRange3, hHeight⟩ :=
    hQ g S (p 2) hS hZeroMem hOneMem2 (hpS 2) hp2 (hdNonneg 2) (hBasicBound 2)
  choose q hq using fun i => Set.mem_range.mp (hSubsetRange3 (hpS i))
  have hT : HasRationalSquareNormDifferences τ (φ ⁻¹' S) := by
    intro x hx y hy
    obtain ⟨t, hdist⟩ := hS _ hx _ hy
    refine ⟨t, φ.injective ?_⟩
    rw [map_mul, hPhiEq14, map_sub, Complex.mul_conj, Complex.normSq_eq_norm_sq, hdist]
    simp
  have hQLeT : ∀ i, q i ∈ φ ⁻¹' S := fun i => by
    rw [Set.mem_preimage, hq]
    exact hpS i
  have hQInj : Function.Injective q := fun i j h => hinj (by rw [← hq, ← hq, h])
  have hSumLeHalf : ∀ i, ht (q i) ≤ G g := fun i =>
    hHeight _ (by rw [hq]; exact hdNonneg i) (by rw [hq]; exact hBasicBound i)
  have hApproxDist : ∀ x ∈ φ ⁻¹' S, ht x ≤ G (G g) → ∀ i, BoundedRationalDistance (G' g) (φ x) (p i) := by
    intro x hx hxh i
    have hb : (G g : ℝ) ≤ G (G g) := by exact_mod_cast (hL.1.lowerTail _).le
    obtain ⟨t, hdist⟩ := hS _ hx _ (hpS i)
    rw [← hq i]
    refine (hD F τ φ hPhiEq14 _ x (q i) hxh ((hSumLeHalf i).trans hb) ⟨t, ?_⟩).mono (three_pow_double_iterate_add_one_le_lift hL g)
    rw [Complex.dist_eq, hq, hdist]
  rcases hF (G g) F τ (φ ⁻¹' S) q hF2 hT hQInj hQLeT hSumLeHalf with
    imported_bound_spec | ⟨α, β, γ, δ, hNonzero, ⟨e, he⟩, hoff⟩
  · left
    intro z hz i
    obtain ⟨x, rfl⟩ := hSubsetRange3 hz
    exact hApproxDist x hz (imported_bound_spec x hz) i
  right
  have hSolution : ∀ x, bilinearFormValue α β γ δ x (τ x) = 0 →
      bilinearFormValue (φ α) (φ β) (φ γ) (φ δ) (φ x) (starRingEnd ℂ (φ x)) = 0 := fun x h => by
    rw [← hPhiEq14, ← map_bilinearExpr, h, map_zero]
  have hne' : φ α ≠ 0 ∨ φ β ≠ 0 ∨ φ γ ≠ 0 ∨ φ δ ≠ 0 := by
    simpa only [map_ne_zero] using hNonzero
  have hPair2 : φ (q (e 0)) ≠ φ (q (e 1)) := fun h => by
    simpa using e.injective (hQInj (φ.injective h))
  obtain ⟨Γ, hΓ, hon⟩ := hC _ _ _ _ _ _ hne' hPair2 (hSolution _ (he 0)) (hSolution _ (he 1))
  refine ⟨Γ, hΓ, ⟨e, fun k => ?_⟩, ?_⟩
  · rw [← hq]
    exact hon _ (hSolution _ (he k))
  · rintro z ⟨hz, hZSpec13⟩ i
    obtain ⟨x, rfl⟩ := hSubsetRange3 hz
    exact hApproxDist x hz (hoff x hz fun h => hZSpec13 (hon _ (hSolution x h))) i

end ArithmeticResults.HomogeneousMap
