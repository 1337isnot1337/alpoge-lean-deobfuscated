/- Reading edition
Proves separate Lipschitz bounds and continuity for Busemann slopes. The defect is nonnegative
and invariant under finite renamings. On sets with zero pairwise defect, ν preserves distances
and any midpoints in the set. Derives approximation and box distance bounds.
-/

module

public import P.Auxiliary.H.HeightModelAndLocalPointAxioms
import P.Auxiliary.L.LocalLawsAndBoxCouplings
import P.Auxiliary.D.DyadicAveragingDistanceBounds

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace AuxiliaryTheory.GrowthScaleModels

namespace HeightModel
variable {R : GrowthScale} (W : HeightModel R)
private theorem depth_nonneg {𝔭 : Place2} (hWithinBounds3 : 𝔭.IsAdmissiblePlace R) : 0 ≤ 𝔭.depth R := hWithinBounds3.2.1.tendsto_log_div.2
theorem defect_nonneg {𝔭 : Place2} (hWithinBounds3 : 𝔭.IsAdmissiblePlace R) (z x : W.X) : 0 ≤ W.busemannDefect 𝔭 z x := by
  rw [busemannDefect, GramCone.inner_comm]
  exact sub_nonneg.2 (W.gramLe 𝔭 z x hWithinBounds3)
theorem defect_smul2 {𝔭 : Place2} (hWithinBounds3 : 𝔭.IsAdmissiblePlace R) (g : FiniteRenamingSequence) (z x : W.X) : W.busemannDefect 𝔭 (g • z) (g • x) = W.busemannDefect 𝔭 z x := by
  rw [busemannDefect, busemannDefect, W.lift_equivariant 𝔭 g x hWithinBounds3, W.busemann_invariant 𝔭 g z _ hWithinBounds3, W.inner_smul_smul2]
private theorem busemannSlope_zero {𝔭 : Place2} (hWithinBounds3 : 𝔭.IsAdmissiblePlace R) (p) : W.busemannSlope 𝔭 0 p = 0 := by
  rw [← GramCone.zero_smul' (0 : W.X), W.busemann_smul 𝔭 0 0 p hWithinBounds3, NNReal.coe_zero, zero_mul]
theorem pairing_sub_le_norm_mul_dist {𝔭 : Place2} (hWithinBounds3 : 𝔭.IsAdmissiblePlace R) (x : W.X) (p q) : W.busemannSlope 𝔭 x p - W.busemannSlope 𝔭 x q ≤ norm2 x * dist p q := by
  simpa only [W.busemannSlope_zero hWithinBounds3, sub_zero] using W.busemannSlope_mixed_sub_le_dist_mul_dist 𝔭 x 0 p q hWithinBounds3
theorem pairing_sub_le_dist_mul {𝔭 : Place2} (hWithinBounds3 : 𝔭.IsAdmissiblePlace R) (x y : W.X) (p) :
    W.busemannSlope 𝔭 x p - W.busemannSlope 𝔭 y p ≤ dist x y * dist p (W.ν 𝔭 0) := by
  simpa only [W.busemann_base 𝔭 _ hWithinBounds3, sub_zero] using W.busemannSlope_mixed_sub_le_dist_mul_dist 𝔭 x y p (W.ν 𝔭 0) hWithinBounds3
theorem continuous_rayPairing {𝔭 : Place2} (hWithinBounds3 : 𝔭.IsAdmissiblePlace R) : Continuous fun q : W.X × W.B 𝔭 => W.busemannSlope 𝔭 q.1 q.2 := by
  refine continuous_iff_continuousAt.2 fun p => tendsto_iff_dist_tendsto_zero.2 ?_
  refine squeeze_zero (g := fun q => dist q.1 p.1 * dist q.2 (W.ν 𝔭 0) + norm2 p.1 * dist q.2 p.2)
    (fun _ => dist_nonneg) (fun q => ?_) ?_
  · have h₁ := W.pairing_sub_le_dist_mul hWithinBounds3 q.1 p.1 q.2
    have h₂ := W.pairing_sub_le_dist_mul hWithinBounds3 p.1 q.1 q.2
    have h₃ := W.pairing_sub_le_norm_mul_dist hWithinBounds3 p.1 q.2 p.2
    have h₄ := W.pairing_sub_le_norm_mul_dist hWithinBounds3 p.1 p.2 q.2
    rw [dist_comm p.1 q.1] at h₂
    rw [dist_comm p.2 q.2] at h₄
    rw [Real.dist_eq, abs_le]
    constructor <;> linarith
  · exact (by fun_prop : Continuous fun q : W.X × W.B 𝔭 =>
      dist q.1 p.1 * dist q.2 (W.ν 𝔭 0) + norm2 p.1 * dist q.2 p.2).tendsto' p 0 (by simp)
private theorem pairing_proj_le_norm_mul_norm {𝔭 : Place2} (hWithinBounds3 : 𝔭.IsAdmissiblePlace R) (x z : W.X) : W.busemannSlope 𝔭 x (W.ν 𝔭 z) ≤ norm2 x * norm2 z := by
  simpa only [W.busemann_base 𝔭 x hWithinBounds3, sub_zero, W.dist_lift_base 𝔭 z hWithinBounds3] using W.pairing_sub_le_norm_mul_dist hWithinBounds3 x (W.ν 𝔭 z) (W.ν 𝔭 0)
theorem pairing_proj_smul_self {𝔭 : Place2} (hWithinBounds3 : 𝔭.IsAdmissiblePlace R) (t : ℝ≥0) (x : W.X) : W.busemannSlope 𝔭 x (W.ν 𝔭 (t • x)) = t * norm2 x ^ 2 := by
  refine le_antisymm ((W.pairing_proj_le_norm_mul_norm hWithinBounds3 x _).trans_eq ?_) (le_of_eq_of_le ?_ (W.gramLe 𝔭 x _ hWithinBounds3))
  · rw [GramCone.normOf_smul]
    ring
  · rw [GramCone.gram_smul_right, GramCone.norm_sq_eq_gram_self]
theorem proj_eq_of_pairing_ge {𝔭 : Place2} (hWithinBounds3 : 𝔭.IsAdmissiblePlace R) {x z : W.X} (hn : norm2 x = norm2 z)
    (h : norm2 z ^ 2 ≤ W.busemannSlope 𝔭 x (W.ν 𝔭 z)) : W.ν 𝔭 x = W.ν 𝔭 z := by
  have hd := W.dist_sq_le 𝔭 x (W.ν 𝔭 z) hWithinBounds3
  rw [W.dist_lift_base 𝔭 z hWithinBounds3, hn] at hd
  have zero : dist (W.ν 𝔭 z) (W.ν 𝔭 x) ^ 2 = 0 := le_antisymm (by linarith) (sq_nonneg _)
  exact (dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 zero)).symm
private theorem defect_quadratic_bound {𝔭 : Place2} (hWithinBounds3 : 𝔭.IsAdmissiblePlace R) (x z : W.X) (t ς : ℝ≥0) :
    ς * W.busemannDefect 𝔭 z (t • x) - ς ^ 2 * (t * norm2 z ^ 2 / 2) ≤ W.busemannSlope 𝔭 x (W.ν 𝔭 (t • x)) +
      W.busemannSlope 𝔭 (ς • z) (W.ν 𝔭 (t • x)) - W.busemannSlope 𝔭 (x ⊞ ς • z) (W.ν 𝔭 (t • x)) := by
  have upper := W.pairing_proj_le_norm_mul_norm hWithinBounds3 (x ⊞ ς • z) (t • x)
  have box : norm2 (x ⊞ ς • z) ^ 2 = norm2 x ^ 2 + ς ^ 2 * norm2 z ^ 2 + 2 * (ς * pairing2 x z) := by
    rw [GramCone.norm_sq_eq_gram_self, GramCone.gram_box_self, ← GramCone.norm_sq_eq_gram_self, ← GramCone.norm_sq_eq_gram_self, GramCone.normOf_smul, GramCone.gram_smul_right,
      mul_pow]
  have mean : norm2 (x ⊞ ς • z) * norm2 x ≤ norm2 x ^ 2 + ς * pairing2 x z + ς ^ 2 * norm2 z ^ 2 / 2 := by
    nlinarith [sq_nonneg (norm2 (x ⊞ ς • z) - norm2 x)]
  have mean' := mul_le_mul_of_nonneg_left mean t.coe_nonneg
  rw [GramCone.normOf_smul] at upper
  rw [W.pairing_proj_smul_self hWithinBounds3, W.busemann_smul 𝔭 ς z _ hWithinBounds3, busemannDefect, GramCone.gram_smul_left]
  linarith
theorem sum_depth_defect_le {ι : Type} [Fintype ι] (𝔭 : ι → Place2) (hWithinBounds3 : ∀ a, (𝔭 a).IsAdmissiblePlace R)
    (hd : Pairwise fun a a' => (𝔭 a).IsCoprime2 R (𝔭 a')) (x z : W.X) (d : ℝ)
    (h : ∀ᶠ ς : ℝ≥0 in 𝓝[>] 0, W.D x + W.D (ς • z) - W.D (x ⊞ ς • z) ≤ ς * d) (t : ι → ℝ≥0) :
    ∑ a, (𝔭 a).depth R * W.busemannDefect (𝔭 a) z (t a • x) ≤ d := by
  set C : ℝ := ∑ a, (𝔭 a).depth R * (t a * norm2 z ^ 2 / 2) with hC
  have lim : Tendsto (fun ς : ℝ≥0 => d + ς * C) (𝓝[>] 0) (𝓝 d) :=
    ((by fun_prop : Continuous fun ς : ℝ≥0 => d + ς * C).tendsto' 0 d (by simp)).mono_left nhdsWithin_le_nhds
  refine ge_of_tendsto lim ?_
  filter_upwards [h, self_mem_nhdsWithin] with ς hHeightDiffLe pos
  have col := W.col 𝔭 (fun a => W.ν (𝔭 a) (t a • x)) x (ς • z) hWithinBounds3 hd
  have hSumLe := Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) =>
    mul_le_mul_of_nonneg_left (W.defect_quadratic_bound (hWithinBounds3 a) x z (t a) ς) (depth_nonneg (hWithinBounds3 a))
  have left : ∑ a, (𝔭 a).depth R * (ς * W.busemannDefect (𝔭 a) z (t a • x) - ς ^ 2 * (t a * norm2 z ^ 2 / 2)) =
      ς * ∑ a, (𝔭 a).depth R * W.busemannDefect (𝔭 a) z (t a • x) - ς ^ 2 * C := by
    rw [hC, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun a _ => by ring
  rw [left] at hSumLe
  simp only [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib] at hSumLe
  exact le_of_mul_le_mul_left (by linarith) (NNReal.coe_pos.2 pos)
theorem dist_proj_eq_of_flat {𝔭 : Place2} (hWithinBounds3 : 𝔭.IsAdmissiblePlace R) {S : Set W.X} (h : W.DefectVanishesOn 𝔭 S) {x y : W.X} (hx : x ∈ S) (hy : y ∈ S) :
    dist (W.ν 𝔭 x) (W.ν 𝔭 y) = dist x y := by
  have h1 := W.busemannSlope_mixed_sub_le_dist_mul_dist 𝔭 x y (W.ν 𝔭 x) (W.ν 𝔭 y) hWithinBounds3
  have hxx := h x hx x hx
  have hxy := h x hx y hy
  have hyx := h y hy x hx
  have hyy := h y hy y hy
  unfold busemannDefect at hxx hxy hyx hyy
  have hd := GramCone.dist_sq_eq_gram x y
  have hc := GramCone.inner_comm x y
  refine le_antisymm (W.dist_lift_le 𝔭 x y hWithinBounds3) ?_
  rcases (dist_nonneg : 0 ≤ dist x y).eq_or_lt with h0 | h0
  · rw [← h0]; exact dist_nonneg
  · exact le_of_mul_le_mul_left (by nlinarith) h0
theorem proj_midpoint_of_flat {𝔭 : Place2} (hWithinBounds3 : 𝔭.IsAdmissiblePlace R) {S : Set W.X} (h : W.DefectVanishesOn 𝔭 S) {x y : W.X} (hx : x ∈ S) (hy : y ∈ S)
    (hm : (1 / 2 : ℝ≥0) • (x ⊞ y) ∈ S) :
    W.ν 𝔭 ((1 / 2 : ℝ≥0) • (x ⊞ y)) = CompleteCATZeroSpace.mid (W.ν 𝔭 x) (W.ν 𝔭 y) := by
  have left := GramCone.dist_sq_midpoint_le x x y
  have right := GramCone.dist_sq_midpoint_le y x y
  rw [dist_self] at left
  rw [dist_self, dist_comm y x, dist_comm y] at right
  refine CompleteCATZeroSpace.eq_geodesic_of_dist_le (by norm_num) ?_ ?_
  · rw [W.dist_proj_eq_of_flat hWithinBounds3 h hx hm, W.dist_proj_eq_of_flat hWithinBounds3 h hx hy]
    exact le_of_sq_le_sq (by linarith) (by positivity)
  · rw [W.dist_proj_eq_of_flat hWithinBounds3 h hm hy, W.dist_proj_eq_of_flat hWithinBounds3 h hx hy]
    exact le_of_sq_le_sq (by linarith) (by positivity)
theorem isFlat_of_additive_height {𝔭 : Place2} (hWithinBounds3 : 𝔭.IsAdmissiblePlace R) (hd : 0 < 𝔭.depth R) {S : Set W.X}
    (h : ∀ x ∈ S, ∀ z ∈ S, ∀ t : ℝ≥0, W.D (x ⊞ t • z) = W.D x + W.D (t • z)) : W.DefectVanishesOn 𝔭 S := by
  intro x hx z hz
  have bound := W.sum_depth_defect_le (fun _ : Unit => 𝔭) (fun _ => hWithinBounds3) Subsingleton.pairwise x z 0
    (Eventually.of_forall fun ς => by rw [h x hx z hz ς, sub_self, mul_zero]) fun _ => 1
  rw [Fintype.sum_unique, one_smul] at bound
  exact le_antisymm (nonpos_of_mul_nonpos_right bound hd) (W.defect_nonneg hWithinBounds3 z x)
private theorem proj_comb_midpoint {𝔭 : Place2} (hWithinBounds3 : 𝔭.IsAdmissiblePlace R) {S : Set W.X} (h : W.DefectVanishesOn 𝔭 S) {ι : Type} [Fintype ι]
    {Γ : ι → ι → ℝ} (c : GramCombination W.X ι Γ) (hc : Set.range c.comb ⊆ S) (a b : ι → ℝ≥0) :
    W.ν 𝔭 (c.comb ((1 / 2 : ℝ≥0) • (a + b))) = CompleteCATZeroSpace.mid (W.ν 𝔭 (c.comb a)) (W.ν 𝔭 (c.comb b)) := by
  have eq : c.comb ((1 / 2 : ℝ≥0) • (a + b)) = (1 / 2 : ℝ≥0) • (c.comb a ⊞ c.comb b) := by
    rw [c.weighted_sum_smul, c.weightedGeneratorSum_add]
  rw [eq]
  exact W.proj_midpoint_of_flat hWithinBounds3 h (hc ⟨a, rfl⟩) (hc ⟨b, rfl⟩) (hc ⟨_, eq⟩)
theorem dist_proj_le_of_flat_approx {𝔭 : Place2} (hWithinBounds3 : 𝔭.IsAdmissiblePlace R) (x x' : W.X) (e N : ℝ)
    (h : ∀ m : ℕ, ∃ (y : Fin m → W.X) (S S' : Set W.X), W.DefectVanishesOn 𝔭 S ∧ W.DefectVanishesOn 𝔭 S' ∧
      (∀ l, norm2 (y l) ≤ N) ∧ Pairwise (fun l l' => pairing2 (y l) (y l') = 0) ∧
      (∃ (Γ Γ' : Option (Fin m) → Option (Fin m) → ℝ) (c : GramCombination W.X _ Γ) (c' : GramCombination W.X _ Γ'),
        Set.range c.comb ⊆ S ∧ Set.range c'.comb ⊆ S' ∧ c.comb (Pi.single none 1) = x ∧
        c'.comb (Pi.single none 1) = x' ∧
        ∀ l, c.comb (Pi.single (some l) 1) = y l ∧ c'.comb (Pi.single (some l) 1) = y l) ∧
      ∀ l, dist (W.ν 𝔭 (x ⊞ y l)) (W.ν 𝔭 (x' ⊞ y l)) ≤ e) :
    dist (W.ν 𝔭 x) (W.ν 𝔭 x') ≤ e := by
  have small : Tendsto (fun j : ℕ => √((1 / 2) ^ j * N ^ 2)) atTop (𝓝 0) := by
    simpa only [zero_mul, Real.sqrt_zero] using
      ((tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)).mul_const (N ^ 2)).sqrt
  have lim := (small.add_const e).add small
  rw [zero_add, add_zero] at lim
  refine ge_of_tendsto' lim fun j => ?_
  obtain ⟨y, S, S', hS, hS', hN, hPairwiseOrth, ⟨Γ, Γ', c, c', hc, hc', rfl, rfl, hy⟩, he⟩ := h (2 ^ j)
  have hAvgSingle := DyadicAveraging.dist_comb_dyadic_average_le c j (Pi.single none 1) (fun l => Pi.single (some l) 1) (N := N)
    (by simpa only [(hy _).1] using hN) (by simpa only [(hy _).1] using hPairwiseOrth)
  have hAvgSingleRight := DyadicAveraging.dist_comb_dyadic_average_le c' j (Pi.single none 1) (fun l => Pi.single (some l) 1) (N := N)
    (by simpa only [(hy _).2] using hN) (by simpa only [(hy _).2] using hPairwiseOrth)
  have hAvgComb := DyadicAveraging.dist_dyadic_average_le (f := fun a => W.ν 𝔭 (c.comb a)) (f' := fun a => W.ν 𝔭 (c'.comb a)) (e := e)
    (W.proj_comb_midpoint hWithinBounds3 hS c hc) (W.proj_comb_midpoint hWithinBounds3 hS' c' hc') j
    (fun l => Pi.single none 1 + Pi.single (some l) 1) (fun l => Pi.single none 1 + Pi.single (some l) 1)
    (by simpa only [c.weightedGeneratorSum_add, c'.weightedGeneratorSum_add, (hy _).1, (hy _).2] using he)
  refine (dist_triangle4 _ _ _ _).trans (add_le_add (add_le_add ((W.dist_lift_le 𝔭 _ _ hWithinBounds3).trans hAvgSingle) hAvgComb) ?_)
  rw [dist_comm]
  exact (W.dist_lift_le 𝔭 _ _ hWithinBounds3).trans hAvgSingleRight
theorem dist_proj_box_sq_le {𝔭 : Place2} (hWithinBounds3 : 𝔭.IsAdmissiblePlace R) (x' x'' ω : W.X) (h : pairing2 x' ω ≤ pairing2 x'' ω) :
    dist (W.ν 𝔭 (x' ⊞ ω)) (W.ν 𝔭 (x'' ⊞ ω)) ^ 2 ≤ 8 * dist (W.ν 𝔭 x') (W.ν 𝔭 x'') * norm2 ω +
      4 * dist (W.ν 𝔭 x') (W.ν 𝔭 x'') ^ 2 + 8 * W.busemannDefect 𝔭 ω x' := by
  set p := W.ν 𝔭 x' with hp
  set q' := W.ν 𝔭 (x' ⊞ ω) with hq'
  set q'' := W.ν 𝔭 (x'' ⊞ ω) with hq''
  set δ := dist p (W.ν 𝔭 x'') with hδ
  have δ0 : 0 ≤ δ := dist_nonneg
  have hDistLeftLe : dist p q' ≤ norm2 ω + δ := by
    linarith [W.dist_lift_le 𝔭 x' (x' ⊞ ω) hWithinBounds3, GramCone.dist_self_box_le_norm x' ω]
  have hDistLe : dist p q'' ≤ norm2 ω + δ := by
    linarith [W.dist_lift_le 𝔭 x'' (x'' ⊞ ω) hWithinBounds3, GramCone.dist_self_box_le_norm x'' ω, dist_triangle p (W.ν 𝔭 x'') q'']
  have low : ∀ x, pairing2 x ω + norm2 ω ^ 2 ≤ W.busemannSlope 𝔭 ω (W.ν 𝔭 (x ⊞ ω)) := fun x => by
    rw [GramCone.norm_sq_eq_gram_self, GramCone.inner_comm]
    exact (GramCone.gramBoxSuperadditive ω x ω).trans (W.gramLe 𝔭 ω _ hWithinBounds3)
  have hMidEnergyLe : pairing2 x' ω + norm2 ω ^ 2 ≤ W.busemannSlope 𝔭 ω (CompleteCATZeroSpace.mid q' q'') := by
    refine le_trans ?_ (W.geodesicConcave_busemann 𝔭 ω hWithinBounds3 q' q'' (1 / 2) (by norm_num))
    linarith [low x', low x'']
  have hMidDistLe : norm2 ω ^ 2 - dist p (CompleteCATZeroSpace.mid q' q'') ^ 2 ≤ 2 * W.busemannDefect 𝔭 ω x' := by
    have hMidBound := W.pairing_sub_le_norm_mul_dist hWithinBounds3 ω (CompleteCATZeroSpace.mid q' q'') p
    rw [dist_comm _ p] at hMidBound
    rw [busemannDefect, ← hp]
    nlinarith [sq_nonneg (norm2 ω - dist p (CompleteCATZeroSpace.mid q' q''))]
  have cn := CompleteCATZeroSpace.dist_mid_sq_le q' q'' p
  have sq' := pow_le_pow_left₀ dist_nonneg hDistLeftLe 2
  have hDistSqLe := pow_le_pow_left₀ dist_nonneg hDistLe 2
  linarith

end HeightModel

end AuxiliaryTheory.GrowthScaleModels
