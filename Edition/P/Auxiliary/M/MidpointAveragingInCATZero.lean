/- Reading edition
Shows dyadic averages preserve uniform distance bounds between midpoint-respecting maps
into CAT(0) spaces, and bounds distance to averaged orthogonal combinations by
√(2^(−j)N²).
-/

module

public import P.Auxiliary.G.GramConeAxiomsAndCombinations

@[expose] public section

open scoped NNReal BigOperators

namespace AuxiliaryTheory.EffectiveMixedShimuraModelForm.combData

theorem dist_dyadic_average_le_range {E E' B : Type*} [AddCommMonoid E] [Module ℝ≥0 E] [AddCommMonoid E']
    [Module ℝ≥0 E'] [MetricSpace B] [CompleteCATZeroSpace B] {f : E → B} {f' : E' → B}
    (hf : ∀ a b, f ((1 / 2 : ℝ≥0) • (a + b)) = CompleteCATZeroSpace.mid (f a) (f b))
    (hf' : ∀ a b, f' ((1 / 2 : ℝ≥0) • (a + b)) = CompleteCATZeroSpace.mid (f' a) (f' b)) {e : ℝ} (j : ℕ)
    (w : ℕ → E) (w' : ℕ → E') (h : ∀ l < 2 ^ j, dist (f (w l)) (f' (w' l)) ≤ e) :
    dist (f ((1 / 2 : ℝ≥0) ^ j • ∑ l ∈ Finset.range (2 ^ j), w l))
      (f' ((1 / 2 : ℝ≥0) ^ j • ∑ l ∈ Finset.range (2 ^ j), w' l)) ≤ e := by
  induction j generalizing w w' with
  | zero => simpa using h 0 (by norm_num)
  | succ j ih =>
    rw [show 2 ^ (j + 1) = 2 ^ j + 2 ^ j by ring] at h ⊢
    rw [pow_succ', Finset.sum_range_add, Finset.sum_range_add, mul_smul, mul_smul, smul_add, hf,
      smul_add, hf']
    refine (CompleteCATZeroSpace.dist_geodesic_le _ _ _ _ ⟨by norm_num, by norm_num⟩).trans ?_
    linarith [ih w w' fun l _ => h l (by omega), ih (w <| 2 ^ j + ·) (w' <| 2 ^ j + ·) fun l _ =>
      h _ (by omega)]

theorem dist_dyadic_average_le {E E' B : Type*} [AddCommMonoid E] [Module ℝ≥0 E] [AddCommMonoid E']
    [Module ℝ≥0 E'] [MetricSpace B] [CompleteCATZeroSpace B] {f : E → B} {f' : E' → B}
    (hf : ∀ a b, f ((1 / 2 : ℝ≥0) • (a + b)) = CompleteCATZeroSpace.mid (f a) (f b))
    (hf' : ∀ a b, f' ((1 / 2 : ℝ≥0) • (a + b)) = CompleteCATZeroSpace.mid (f' a) (f' b)) {e : ℝ} (j : ℕ)
    (w : Fin (2 ^ j) → E) (w' : Fin (2 ^ j) → E') (h : ∀ l, dist (f (w l)) (f' (w' l)) ≤ e) :
    dist (f ((1 / 2 : ℝ≥0) ^ j • ∑ l, w l)) (f' ((1 / 2 : ℝ≥0) ^ j • ∑ l, w' l)) ≤ e := by
  have := dist_dyadic_average_le_range hf hf' j (fun l => if hl : l < 2 ^ j then w ⟨l, hl⟩ else 0)
    (fun l => if hl : l < 2 ^ j then w' ⟨l, hl⟩ else 0) fun l hl => by simpa [hl] using h ⟨l, hl⟩
  simpa [Finset.sum_range] using this

variable {X : Type*} [GramCone X] {ι : Type*} [Fintype ι] {Γ : ι → ι → ℝ} (c : GramCombination X ι Γ)

theorem norm_sq_comb_sum_of_orthogonal {κ : Type*} [Fintype κ] (b : κ → ι → ℝ≥0)
    (hPairwiseOrth : Pairwise fun k l => pairing2 (c.comb (b k)) (c.comb (b l)) = 0) :
    norm2 (c.comb (∑ k, b k)) ^ 2 = ∑ k, norm2 (c.comb (b k)) ^ 2 := by
  have hs : ∑ k, b k = ∑ k, (1 : ℝ≥0) • b k := by simp
  rw [GramCone.norm_sq_eq_weighted_step_sum, hs, c.gram_comb_sum_smul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [GramCone.inner_comm, c.gram_comb_sum_smul, Fintype.sum_eq_single k fun l hl => by rw [hPairwiseOrth hl, mul_zero],
    GramCone.norm_sq_eq_weighted_step_sum]
  simp

theorem dist_comb_dyadic_average_le (j : ℕ) (a : ι → ℝ≥0) (b : Fin (2 ^ j) → ι → ℝ≥0) {N : ℝ}
    (hN : ∀ l, norm2 (c.comb (b l)) ≤ N)
    (hPairwiseOrth : Pairwise fun k l => pairing2 (c.comb (b k)) (c.comb (b l)) = 0) :
    dist (c.comb a) (c.comb ((1 / 2 : ℝ≥0) ^ j • ∑ l, (a + b l))) ≤ √((1 / 2) ^ j * N ^ 2) := by
  have hsum : (1 / 2 : ℝ≥0) ^ j • ∑ l, (a + b l) = a + (1 / 2 : ℝ≥0) ^ j • ∑ l, b l := by
    ext
    simp [Finset.sum_add_distrib, mul_add]
  rw [hsum, c.weightedGeneratorSum_add]
  refine (GramCone.dist_self_box_le_norm _ _).trans ((le_abs_self _).trans (Real.abs_le_sqrt ?_))
  rw [c.weighted_sum_smul, GramCone.normOf_smul, mul_pow, norm_sq_comb_sum_of_orthogonal c b hPairwiseOrth]
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_card_nsmul _ _ _ fun l _ =>
    pow_le_pow_left₀ dist_nonneg (hN l) 2) (by positivity)).trans_eq ?_
  simp
  field_simp

end AuxiliaryTheory.EffectiveMixedShimuraModelForm.combData
