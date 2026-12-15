/- Reading edition
Develops the pairing defect in a height model, proving nonnegativity and group invariance,
Lipschitz and continuity bounds for Busemann slopes, and that vanishing defect makes the
projection isometric and midpoint preserving.
-/

module

public import P.Auxiliary.H.HeightModelAndLocalPointAxiomsPart2
import P.Auxiliary.T.TotalVariationAndBoxLawLemmas
import P.Auxiliary.M.MidpointAveragingInCATZero

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace AuxiliaryTheory.EffectiveMixedShimuraModelForm

namespace HeightModel
variable {R : GrowthScale} (W : HeightModel R)
private theorem depth_nonneg {𝔭 : Place2} (hWithinBounds3 : 𝔭.withinBounds R) : 0 ≤ 𝔭.depth R := hWithinBounds3.2.1.tendsto_log_div.2
theorem defect_nonneg {𝔭 : Place2} (hWithinBounds3 : 𝔭.withinBounds R) (z x : W.X) : 0 ≤ W.lexKey 𝔭 z x := by
  unfold lexKey
  linarith [W.gramLe 𝔭 z x hWithinBounds3, GramCone.inner_comm z x]
theorem defect_smul2 {𝔭 : Place2} (hWithinBounds3 : 𝔭.withinBounds R) (g : ProjectiveVarieties2) (z x : W.X) :
    W.lexKey 𝔭 (g • z) (g • x) = W.lexKey 𝔭 z x := by
  simp only [lexKey, W.actOn 𝔭 g x hWithinBounds3, W.pairing3 𝔭 g z _ hWithinBounds3, W.inner_smul_smul2]
private theorem busemannSlope_zero {𝔭 : Place2} (hWithinBounds3 : 𝔭.withinBounds R) (p) : W.busemannSlope 𝔭 0 p = 0 := by
  simpa [GramCone.zero_smul'] using W.busemann_smul_shift 𝔭 0 0 p hWithinBounds3
theorem pairing_sub_le_norm_mul_dist {𝔭 : Place2} (hWithinBounds3 : 𝔭.withinBounds R) (x : W.X) (p q) :
    W.busemannSlope 𝔭 x p - W.busemannSlope 𝔭 x q ≤ norm2 x * dist p q := by
  have h := W.abs_pairing_sub_le_of_volume_zero 𝔭 x 0 p q hWithinBounds3
  rw [busemannSlope_zero W hWithinBounds3, busemannSlope_zero W hWithinBounds3] at h
  simpa using h
theorem pairing_sub_le_dist_mul {𝔭 : Place2} (hWithinBounds3 : 𝔭.withinBounds R) (x y : W.X) (p) :
    W.busemannSlope 𝔭 x p - W.busemannSlope 𝔭 y p ≤ dist x y * dist p (W.ν 𝔭 0) := by
  have h := W.abs_pairing_sub_le_of_volume_zero 𝔭 x y p (W.ν 𝔭 0) hWithinBounds3
  rw [W.slopeAtBase 𝔭 x hWithinBounds3, W.slopeAtBase 𝔭 y hWithinBounds3] at h
  linarith
theorem continuous_rayPairing {𝔭 : Place2} (hWithinBounds3 : 𝔭.withinBounds R) :
    Continuous fun q : W.X × W.B 𝔭 => W.busemannSlope 𝔭 q.1 q.2 := by
  refine continuous_iff_continuousAt.2 fun q₀ => tendsto_iff_dist_tendsto_zero.2 ?_
  refine squeeze_zero (fun _ => dist_nonneg) (g := fun q : W.X × W.B 𝔭 =>
    dist q.1 q₀.1 * dist q.2 (W.ν 𝔭 0) + norm2 q₀.1 * dist q.2 q₀.2) (fun q => ?_) ?_
  · have a := pairing_sub_le_dist_mul W hWithinBounds3 q₀.1 q.1 q.2
    have b := pairing_sub_le_norm_mul_dist W hWithinBounds3 q₀.1 q₀.2 q.2
    rw [dist_comm q₀.1] at a
    rw [dist_comm q₀.2] at b
    rw [Real.dist_eq, abs_sub_le_iff]
    constructor <;> linarith [pairing_sub_le_dist_mul W hWithinBounds3 q.1 q₀.1 q.2, pairing_sub_le_norm_mul_dist W hWithinBounds3 q₀.1 q.2 q₀.2]
  · exact (by fun_prop : Continuous fun q : W.X × W.B 𝔭 =>
      dist q.1 q₀.1 * dist q.2 (W.ν 𝔭 0) + norm2 q₀.1 * dist q.2 q₀.2).tendsto' q₀ 0 (by simp)
private theorem pairing_proj_le_norm_mul_norm {𝔭 : Place2} (hWithinBounds3 : 𝔭.withinBounds R) (x z : W.X) :
    W.busemannSlope 𝔭 x (W.ν 𝔭 z) ≤ norm2 x * norm2 z := by
  have h := pairing_sub_le_norm_mul_dist W hWithinBounds3 x (W.ν 𝔭 z) (W.ν 𝔭 0)
  rwa [W.slopeAtBase 𝔭 x hWithinBounds3, sub_zero, W.busemann 𝔭 z hWithinBounds3] at h
theorem pairing_proj_smul_self {𝔭 : Place2} (hWithinBounds3 : 𝔭.withinBounds R) (t : ℝ≥0) (x : W.X) :
    W.busemannSlope 𝔭 x (W.ν 𝔭 (t • x)) = t * norm2 x ^ 2 := by
  have up := pairing_proj_le_norm_mul_norm W hWithinBounds3 x (t • x)
  have lo := W.gramLe 𝔭 x (t • x) hWithinBounds3
  rw [GramCone.normOf_smul] at up
  rw [GramCone.gram_smul_right, ← GramCone.norm_sq_eq_weighted_step_sum] at lo
  exact le_antisymm (up.trans_eq (by ring)) lo
theorem proj_eq_of_pairing_ge {𝔭 : Place2} (hWithinBounds3 : 𝔭.withinBounds R) {x z : W.X} (hn : norm2 x = norm2 z)
    (h : norm2 z ^ 2 ≤ W.busemannSlope 𝔭 x (W.ν 𝔭 z)) : W.ν 𝔭 x = W.ν 𝔭 z := by
  have key := W.dist_sq_le 𝔭 x (W.ν 𝔭 z) hWithinBounds3
  rw [W.busemann 𝔭 z hWithinBounds3, hn] at key
  have d0 : dist (W.ν 𝔭 z) (W.ν 𝔭 x) ≤ 0 := by
    nlinarith [dist_nonneg (x := W.ν 𝔭 z) (y := W.ν 𝔭 x)]
  exact (dist_le_zero.1 d0).symm
private theorem defect_quadratic_bound {𝔭 : Place2} (hWithinBounds3 : 𝔭.withinBounds R) (x z : W.X) (t ς : ℝ≥0) :
    ς * W.lexKey 𝔭 z (t • x) - ς ^ 2 * (t * norm2 z ^ 2 / 2) ≤ W.busemannSlope 𝔭 x (W.ν 𝔭 (t • x)) +
      W.busemannSlope 𝔭 (ς • z) (W.ν 𝔭 (t • x)) - W.busemannSlope 𝔭 (x ⊞ ς • z) (W.ν 𝔭 (t • x)) := by
  have hu : norm2 (x ⊞ ς • z) ^ 2 = norm2 x ^ 2 + (ς : ℝ) ^ 2 * norm2 z ^ 2 + 2 * ς * pairing2 x z := by
    simp only [GramCone.norm_sq_eq_weighted_step_sum, GramCone.gram_box_self2, GramCone.inner_smul_smul, GramCone.gram_smul_right]
    ring
  have hb := pairing_proj_le_norm_mul_norm W hWithinBounds3 (x ⊞ ς • z) (t • x)
  rw [GramCone.normOf_smul] at hb
  rw [lexKey, GramCone.inner_smul_smul, pairing_proj_smul_self W hWithinBounds3, W.busemann_smul_shift 𝔭 ς z _ hWithinBounds3]
  nlinarith [mul_nonneg (NNReal.coe_nonneg t) (sq_nonneg (norm2 (x ⊞ ς • z) - norm2 x))]
theorem sum_depth_defect_le {ι : Type} [Fintype ι] (𝔭 : ι → Place2) (hWithinBounds3 : ∀ a, (𝔭 a).withinBounds R)
    (hd : Pairwise fun a a' => (𝔭 a).IsCoprime2 R (𝔭 a')) (x z : W.X) (d : ℝ)
    (h : ∀ᶠ ς : ℝ≥0 in 𝓝[>] 0, W.D x + W.D (ς • z) - W.D (x ⊞ ς • z) ≤ ς * d)
    (t : ι → ℝ≥0) :
    ∑ a, (𝔭 a).depth R * W.lexKey (𝔭 a) z (t a • x) ≤ d := by
  obtain ⟨C, hC⟩ : ∃ C, C = ∑ a, (𝔭 a).depth R * ((t a : ℝ) * norm2 z ^ 2 / 2) := ⟨_, rfl⟩
  have lim : Tendsto (fun ς : ℝ≥0 => d + (ς : ℝ) * C) (𝓝[>] 0) (𝓝 d) := by
    have hc := (by fun_prop : Continuous fun ς : ℝ≥0 => d + (ς : ℝ) * C).tendsto 0
    simpa using hc.mono_left nhdsWithin_le_nhds
  refine ge_of_tendsto lim ?_
  filter_upwards [h, self_mem_nhdsWithin] with ς hScalePos16 hpos
  have hSigmaPos : (0 : ℝ) < ς := NNReal.coe_pos.2 hpos
  have hcol := W.col 𝔭 (fun a => W.ν (𝔭 a) (t a • x)) x (ς • z) hWithinBounds3 hd
  beta_reduce at hcol
  have hsum := Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) =>
    mul_le_mul_of_nonneg_left (defect_quadratic_bound W (hWithinBounds3 a) x z (t a) ς) (depth_nonneg (hWithinBounds3 a))
  simp only [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← hC,
    mul_left_comm _ (ς : ℝ), mul_left_comm _ ((ς : ℝ) ^ 2), ← Finset.mul_sum] at hsum
  refine le_of_mul_le_mul_left ?_ hSigmaPos
  nlinarith
theorem dist_proj_eq_of_flat {𝔭 : Place2} (hWithinBounds3 : 𝔭.withinBounds R) {S : Set W.X} (h : W.DefectVanishesOn 𝔭 S) {x y : W.X}
    (hx : x ∈ S) (hy : y ∈ S) : dist (W.ν 𝔭 x) (W.ν 𝔭 y) = dist x y := by
  simp only [DefectVanishesOn, lexKey, sub_eq_zero] at h
  have sq : dist x y ^ 2 ≤ dist x y * dist (W.ν 𝔭 x) (W.ν 𝔭 y) := by
    linarith [W.abs_pairing_sub_le_of_volume_zero 𝔭 x y (W.ν 𝔭 x) (W.ν 𝔭 y) hWithinBounds3, GramCone.dist_sq_eq_integral_shiftOverlap x y, GramCone.inner_comm x y,
      h x hx x hx, h x hx y hy, h y hy x hx, h y hy y hy]
  refine le_antisymm (W.dist_le3 𝔭 x y hWithinBounds3) ?_
  nlinarith [dist_nonneg (x := x) (y := y), dist_nonneg (x := W.ν 𝔭 x) (y := W.ν 𝔭 y),
    W.dist_le3 𝔭 x y hWithinBounds3]
theorem proj_midpoint_of_flat {𝔭 : Place2} (hWithinBounds3 : 𝔭.withinBounds R) {S : Set W.X} (h : W.DefectVanishesOn 𝔭 S) {x y : W.X}
    (hx : x ∈ S) (hy : y ∈ S) (hm : (1 / 2 : ℝ≥0) • (x ⊞ y) ∈ S) :
    W.ν 𝔭 ((1 / 2 : ℝ≥0) • (x ⊞ y)) = CompleteCATZeroSpace.mid (W.ν 𝔭 x) (W.ν 𝔭 y) := by
  have g := CompleteCATZeroSpace.dist_sq_interp_le (W.ν 𝔭 x) (W.ν 𝔭 y) (W.ν 𝔭 ((1 / 2 : ℝ≥0) • (x ⊞ y)))
    (t := 1 / 2) ⟨by norm_num, by norm_num⟩
  rw [dist_proj_eq_of_flat W hWithinBounds3 h hm hx, dist_proj_eq_of_flat W hWithinBounds3 h hm hy,
    dist_proj_eq_of_flat W hWithinBounds3 h hx hy] at g
  have c1 := GramCone.dist_sq_le_of_segment x x y
  have c2 := GramCone.dist_sq_le_of_segment y x y
  rw [dist_self, dist_comm x ((1 / 2 : ℝ≥0) • (x ⊞ y))] at c1
  rw [dist_self, dist_comm y x, dist_comm y ((1 / 2 : ℝ≥0) • (x ⊞ y))] at c2
  apply dist_le_zero.1
  show dist _ (CompleteCATZeroSpace.interp (W.ν 𝔭 x) (W.ν 𝔭 y) (1 / 2)) ≤ 0
  nlinarith [dist_nonneg (x := W.ν 𝔭 ((1 / 2 : ℝ≥0) • (x ⊞ y)))
    (y := CompleteCATZeroSpace.interp (W.ν 𝔭 x) (W.ν 𝔭 y) (1 / 2))]
theorem isFlat_of_additive_height {𝔭 : Place2} (hWithinBounds3 : 𝔭.withinBounds R) (hd : 0 < 𝔭.depth R) {S : Set W.X}
    (h : ∀ x ∈ S, ∀ z ∈ S, ∀ t : ℝ≥0, W.D (x ⊞ t • z) = W.D x + W.D (t • z)) :
    W.DefectVanishesOn 𝔭 S := by
  intro x hx z hz
  have hs := sum_depth_defect_le W (fun _ : Unit => 𝔭) (fun _ => hWithinBounds3)
    (fun a b hab => (hab (Subsingleton.elim a b)).elim) x z 0
    (Eventually.of_forall fun ς => by rw [h x hx z hz ς]; simp) (fun _ => 1)
  simp only [Finset.univ_unique, Finset.sum_singleton, one_smul] at hs
  refine le_antisymm ?_ (defect_nonneg W hWithinBounds3 z x)
  nlinarith
private theorem proj_comb_midpoint {𝔭 : Place2} (hWithinBounds3 : 𝔭.withinBounds R) {S : Set W.X} (h : W.DefectVanishesOn 𝔭 S) {ι : Type}
    [Fintype ι] {Γ : ι → ι → ℝ} (c : GramCombination W.X ι Γ) (hc : Set.range c.comb ⊆ S)
    (a b : ι → ℝ≥0) :
    W.ν 𝔭 (c.comb ((1 / 2 : ℝ≥0) • (a + b))) =
      CompleteCATZeroSpace.mid (W.ν 𝔭 (c.comb a)) (W.ν 𝔭 (c.comb b)) := by
  have hm : c.comb ((1 / 2 : ℝ≥0) • (a + b)) = (1 / 2 : ℝ≥0) • (c.comb a ⊞ c.comb b) := by
    rw [c.weighted_sum_smul, c.weightedGeneratorSum_add]
  rw [hm]
  exact proj_midpoint_of_flat W hWithinBounds3 h (hc ⟨a, rfl⟩) (hc ⟨b, rfl⟩) (hm ▸ hc ⟨_, rfl⟩)
theorem dist_proj_le_of_flat_approx {𝔭 : Place2} (hWithinBounds3 : 𝔭.withinBounds R) (x x' : W.X) (e N : ℝ)
    (h : ∀ m : ℕ, ∃ (y : Fin m → W.X) (S S' : Set W.X), W.DefectVanishesOn 𝔭 S ∧ W.DefectVanishesOn 𝔭 S' ∧
      (∀ l, norm2 (y l) ≤ N) ∧ Pairwise (fun l l' => pairing2 (y l) (y l') = 0) ∧
      (∃ (Γ Γ' : Option (Fin m) → Option (Fin m) → ℝ) (c : GramCombination W.X _ Γ)
        (c' : GramCombination W.X _ Γ'),
        Set.range c.comb ⊆ S ∧ Set.range c'.comb ⊆ S' ∧ c.comb (Pi.single none 1) = x ∧
        c'.comb (Pi.single none 1) = x' ∧
        ∀ l, c.comb (Pi.single (some l) 1) = y l ∧ c'.comb (Pi.single (some l) 1) = y l) ∧
      ∀ l, dist (W.ν 𝔭 (x ⊞ y l)) (W.ν 𝔭 (x' ⊞ y l)) ≤ e) :
    dist (W.ν 𝔭 x) (W.ν 𝔭 x') ≤ e := by
  have key : ∀ j : ℕ, dist (W.ν 𝔭 x) (W.ν 𝔭 x') ≤ e + 2 * √((1 / 2) ^ j * N ^ 2) := by
    intro j
    obtain ⟨y, S, S', hS, hS', hN, hPairing, ⟨Γ, Γ', c, c', hc, hc', hx, hx', hy⟩, hTail⟩ :=
      h (2 ^ j)
    have hNuComb := combData.dist_dyadic_average_le (f := fun a => W.ν 𝔭 (c.comb a))
      (f' := fun a => W.ν 𝔭 (c'.comb a)) (proj_comb_midpoint W hWithinBounds3 hS c hc) (proj_comb_midpoint W hWithinBounds3 hS' c' hc')
      j (fun l => Pi.single none 1 + Pi.single (some l) 1)
      (fun l => Pi.single none 1 + Pi.single (some l) 1) fun l => by
        rw [c.weightedGeneratorSum_add, c'.weightedGeneratorSum_add, hx, hx', (hy l).1, (hy l).2]
        exact hTail l
    have box {Γ₀} (c₀ : GramCombination W.X _ Γ₀)
        (e₀ : ∀ l, c₀.comb (Pi.single (some l) 1) = y l) :=
      combData.dist_comb_dyadic_average_le c₀ j (Pi.single none 1) (fun l => Pi.single (some l) 1) (N := N)
        (fun l => by rw [e₀ l]; exact hN l)
        fun k l hKL => by beta_reduce; rw [e₀, e₀]; exact hPairing hKL
    have d1 := box c fun l => (hy l).1
    have d2 := box c' fun l => (hy l).2
    beta_reduce at hNuComb d1 d2
    rw [hx] at d1
    rw [hx'] at d2
    refine (dist_triangle4 _ _ _ _).trans ((add_le_add (add_le_add ((W.dist_le3 𝔭 _ _ hWithinBounds3).trans d1)
      hNuComb) ((dist_comm _ _).trans_le ((W.dist_le3 𝔭 _ _ hWithinBounds3).trans d2))).trans_eq (by ring))
  have lim : Tendsto (fun j : ℕ => e + 2 * √((1 / 2 : ℝ) ^ j * N ^ 2)) atTop
      (𝓝 (e + 2 * √(0 * N ^ 2))) :=
    tendsto_const_nhds.add (tendsto_const_nhds.mul
      (((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).mul_const _).sqrt))
  simp only [zero_mul, Real.sqrt_zero, mul_zero, add_zero] at lim
  exact ge_of_tendsto' lim key
theorem dist_proj_box_sq_le {𝔭 : Place2} (hWithinBounds3 : 𝔭.withinBounds R) (x' x'' ω : W.X) (h : pairing2 x' ω ≤ pairing2 x'' ω) :
    dist (W.ν 𝔭 (x' ⊞ ω)) (W.ν 𝔭 (x'' ⊞ ω)) ^ 2 ≤ 8 * dist (W.ν 𝔭 x') (W.ν 𝔭 x'') * norm2 ω +
      4 * dist (W.ν 𝔭 x') (W.ν 𝔭 x'') ^ 2 + 8 * W.lexKey 𝔭 ω x' := by
  have hb (y : W.X) : pairing2 y ω + norm2 ω ^ 2 ≤ W.busemannSlope 𝔭 ω (W.ν 𝔭 (y ⊞ ω)) := by
    have := GramCone.gram_add_le_box ω y ω
    rw [GramCone.inner_comm ω y, ← GramCone.norm_sq_eq_weighted_step_sum] at this
    exact this.trans (W.gramLe 𝔭 ω _ hWithinBounds3)
  have cc := W.busemann_regular 𝔭 ω hWithinBounds3 (W.ν 𝔭 (x' ⊞ ω)) (W.ν 𝔭 (x'' ⊞ ω)) (1 / 2)
    ⟨by norm_num, by norm_num⟩
  have lp := pairing_sub_le_norm_mul_dist W hWithinBounds3 ω (CompleteCATZeroSpace.interp (W.ν 𝔭 (x' ⊞ ω)) (W.ν 𝔭 (x'' ⊞ ω)) (1 / 2)) (W.ν 𝔭 x')
  have cn := CompleteCATZeroSpace.dist_sq_interp_le (W.ν 𝔭 (x' ⊞ ω)) (W.ν 𝔭 (x'' ⊞ ω)) (W.ν 𝔭 x') (t := 1 / 2)
    ⟨by norm_num, by norm_num⟩
  have e1 : dist (W.ν 𝔭 x') (W.ν 𝔭 (x' ⊞ ω)) ≤ norm2 ω :=
    (W.dist_le3 𝔭 _ _ hWithinBounds3).trans (GramCone.dist_self_box_le_norm x' ω)
  have e2 : dist (W.ν 𝔭 x') (W.ν 𝔭 (x'' ⊞ ω)) ≤ dist (W.ν 𝔭 x') (W.ν 𝔭 x'') + norm2 ω := by
    linarith [dist_triangle (W.ν 𝔭 x') (W.ν 𝔭 x'') (W.ν 𝔭 (x'' ⊞ ω)),
      (W.dist_le3 𝔭 _ _ hWithinBounds3).trans (GramCone.dist_self_box_le_norm x'' ω)]
  set m := CompleteCATZeroSpace.interp (W.ν 𝔭 (x' ⊞ ω)) (W.ν 𝔭 (x'' ⊞ ω)) (1 / 2)
  rw [dist_comm m] at lp
  unfold lexKey
  linarith [hb x', hb x'', sq_nonneg (norm2 ω - dist (W.ν 𝔭 x') m),
    pow_le_pow_left₀ dist_nonneg e1 2, pow_le_pow_left₀ dist_nonneg e2 2,
    mul_nonneg (dist_nonneg (x := W.ν 𝔭 x') (y := W.ν 𝔭 x'')) (dist_nonneg (x := ω) (y := 0)),
    sq_nonneg (dist (W.ν 𝔭 x') (W.ν 𝔭 x''))]
end HeightModel

end AuxiliaryTheory.EffectiveMixedShimuraModelForm
