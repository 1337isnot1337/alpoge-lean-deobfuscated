/- Reading edition
Shows closures of geodesically convex sets stay convex and convex subsets inherit CAT(0)
structure. Proves midpoint sequences are Cauchy, dense midpoint data suffices, and real
Hilbert spaces qualify.
-/

module

public import P.Auxiliary.G.GeodesicInterpolationProperties

@[expose] public section

open Filter Topology Set
namespace AuxiliaryTheory.CompleteCATZeroSpace.GeodesicGeometry
variable {X : Type*} [MetricSpace X]

section
variable [CompleteCATZeroSpace X]

theorem geodesicConvex_closure {K : Set X} (h : isGeodesicConvex K) : isGeodesicConvex (closure K) := by
  intro x hx y hy t ht
  obtain ⟨u, hu, hDistUXLe⟩ := mem_closure_iff_seq_limit.1 hx
  obtain ⟨v, hWitness, hvy⟩ := mem_closure_iff_seq_limit.1 hy
  exact mem_closure_of_tendsto (tendsto_geodesic hDistUXLe hvy tendsto_const_nhds (fun _ => ht) ht)
    (Eventually.of_forall fun n => h _ (hu n) _ (hWitness n) t ht)

theorem closed_convex_set_range_of_isometry {Y : Type*} [MetricSpace Y] [CompleteCATZeroSpace Y] [Nonempty X] {f : X → Y}
    (hf : Isometry f) : ClosedConvexSet (range f) where
  closed := hf.isClosedEmbedding.isClosed_range
  convex := by
    rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ t ht
    exact ⟨interp a b t, map_geodesic_of_dist_eq hf.lipschitzWith (hf.dist_eq a b) ht⟩
  ne := range_nonempty f

theorem complete_cat_zero_of_closed_convex_set {K : Set X} (h : ClosedConvexSet K) : CompleteCATZeroSpace K :=
  haveI := h.closed.completeSpace_coe
  { exists_midpoint := fun x y => ⟨⟨mid x.1 y.1, h.convex _ x.2 _ y.2 _ half_mem_Icc⟩,
      fun z => dist_mid_sq_le x.1 y.1 z.1⟩ }

end

theorem cauchySeq_midpoints {x y m : ℕ → X} {a b : X} (hx : Tendsto x atTop (𝓝 a))
    (hy : Tendsto y atTop (𝓝 b)) (hm : ∀ n, IsGeodesicPoint (x n) (y n) (1 / 2) (m n)) : CauchySeq m := by
  rw [cauchySeq_iff_tendsto_dist_atTop_0, ← prod_atTop_atTop_eq]
  have key : ∀ n k, dist (m n) (m k) ^ 2 ≤ ((dist (x n) (y n) / 2 + dist (x n) (x k)) ^ 2
      + (dist (x n) (y n) / 2 + dist (y n) (y k)) ^ 2) / 2 - dist (x k) (y k) ^ 2 / 4 := by
    intro n k
    have hTriX := dist_triangle (m n) (x n) (x k)
    have ty := dist_triangle (m n) (y n) (y k)
    rw [dist_comm (m n) (x n), (hm n).left half_mem_Icc] at hTriX
    rw [(hm n).right half_mem_Icc] at ty
    linarith [hm k (m n), pow_le_pow_left₀ dist_nonneg hTriX 2, pow_le_pow_left₀ dist_nonneg ty 2]
  refine squeeze_zero (fun _ => dist_nonneg)
    (fun p => (le_abs_self _).trans (Real.abs_le_sqrt (key p.1 p.2))) ?_
  have x1 := hx.comp (tendsto_fst (g := (atTop : Filter ℕ)))
  have hyFst := hy.comp (tendsto_fst (g := (atTop : Filter ℕ)))
  have hxSnd := hx.comp (tendsto_snd (f := (atTop : Filter ℕ)))
  have y2 := hy.comp (tendsto_snd (f := (atTop : Filter ℕ)))
  convert (((((x1.dist hyFst).div_const 2).add (x1.dist hxSnd)).pow 2).add
    ((((x1.dist hyFst).div_const 2).add (hyFst.dist y2)).pow 2) |>.div_const 2
    |>.sub (((hxSnd.dist y2).pow 2).div_const 4)).sqrt using 2
  · rfl
  · rw [dist_self, dist_self]; ring_nf; simp

theorem of_dense_midpoint_inequality [CompleteSpace X] {D : Set X} (hD : Dense D) (h : ∀ x ∈ D, ∀ y ∈ D, ∃ m,
    ∀ z ∈ D, dist z m ^ 2 ≤ (dist z x ^ 2 + dist z y ^ 2) / 2 - dist x y ^ 2 / 4) :
    CompleteCATZeroSpace X := by
  refine { exists_midpoint := fun x y => ?_ }
  obtain ⟨u, hu, hDistUXLe⟩ := mem_closure_iff_seq_limit.1 (hD x)
  obtain ⟨v, hWitness, hvy⟩ := mem_closure_iff_seq_limit.1 (hD y)
  choose m hm using fun n => h _ (hu n) _ (hWitness n)
  have hMidDist : ∀ n z, dist z (m n) ^ 2 ≤
      (dist z (u n) ^ 2 + dist z (v n) ^ 2) / 2 - dist (u n) (v n) ^ 2 / 4 := fun n =>
    hD.induction (hm n) (isClosed_le (by fun_prop) (by fun_prop))
  have hMidpoint : ∀ n, IsGeodesicPoint (u n) (v n) (1 / 2) (m n) := fun n z => by linarith [hMidDist n z]
  obtain ⟨c, hc⟩ := cauchySeq_tendsto_of_complete (cauchySeq_midpoints hDistUXLe hvy hMidpoint)
  exact ⟨c, fun z => le_of_tendsto_of_tendsto' ((tendsto_const_nhds.dist hc).pow 2)
    ((((tendsto_const_nhds.dist hDistUXLe).pow 2).add ((tendsto_const_nhds.dist hvy).pow 2)).div_const 2
      |>.sub (((hDistUXLe.dist hvy).pow 2).div_const 4)) (hMidDist · z)⟩

theorem complete_cat_zero_of_inner_product_space {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] : CompleteCATZeroSpace E where
  exists_midpoint x y := ⟨(1 / 2 : ℝ) • (x + y), fun z => by
    have := parallelogram_law_with_norm ℝ (z - x) (z - y)
    rw [dist_comm x y]; simp only [dist_eq_norm]
    rw [← sub_sub_sub_cancel_left x y z,
      show z - (1 / 2 : ℝ) • (x + y) = (1 / 2 : ℝ) • ((z - x) + (z - y)) by module, norm_smul,
      Real.norm_of_nonneg (by norm_num)]
    linarith⟩

end AuxiliaryTheory.CompleteCATZeroSpace.GeodesicGeometry
