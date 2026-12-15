/- Reading edition
Defines comparison points in the Euclidean plane for points relative to a unit-speed
geodesic line, proves distance identities for interpolations, and constructs an isometric
embedding of a half-strip into the space.
-/

module

public import P.Auxiliary.F.FlatStripDistanceComparisonPart2

@[expose] public section

open Finset Filter Topology

namespace AuxiliaryTheory

namespace PlaneGeometry2
variable {P : Type}

theorem dist_sq_plane_coords (p q : EuclideanPlane) : dist p q ^ 2 = (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 := by
  rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, Real.dist_eq, Real.dist_eq, sq_abs, sq_abs]

private theorem dist_sq_to_axis_point (X : EuclideanPlane) (t : ℝ) : dist X !₂[t, 0] ^ 2 = (X 0 - t) ^ 2 + X 1 ^ 2 := by
  simp [dist_sq_plane_coords]

theorem dist_sq_affine_combination (p q z : EuclideanPlane) (r : ℝ) : dist ((1 - r) • p + r • q) z ^ 2 =
    (1 - r) * dist p z ^ 2 + r * dist q z ^ 2 - r * (1 - r) * dist p q ^ 2 := by
  simp only [dist_sq_plane_coords, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring

theorem dist_axis_points (s t : ℝ) : dist (!₂[s, 0] : EuclideanPlane) !₂[t, 0] = |s - t| := by
  rw [EuclideanSpace.dist_eq]; simp [Real.dist_eq, Real.sqrt_sq_eq_abs]

theorem dist_left_affine_combination (p q : EuclideanPlane) {r : ℝ} (hr : 0 ≤ r) :
    dist p ((1 - r) • p + r • q) = r * dist p q := by
  rw [← AffineMap.lineMap_apply_module, dist_left_lineMap, Real.norm_of_nonneg hr]

theorem dist_affine_combination_right (p q : EuclideanPlane) {r : ℝ} (hr : r ≤ 1) :
    dist ((1 - r) • p + r • q) q = (1 - r) * dist p q := by
  rw [← AffineMap.lineMap_apply_module, dist_lineMap_right, Real.norm_of_nonneg (sub_nonneg.2 hr)]

def isComparisonPoint (F : TensorValuation P) (γ : ℝ → P) (x : P) (X : EuclideanPlane) : Prop := ∀ t, F.d x (γ t) = dist X !₂[t, 0]

theorem isComparisonPoint_of_le_of_eq (F : TensorValuation P) {γ : ℝ → P} (hγ : ∀ s t, F.d (γ s) (γ t) = |s - t|) {x : P} {X : EuclideanPlane}
    (hle : ∀ t, F.d x (γ t) ^ 2 ≤ dist X !₂[t, 0] ^ 2) (s : ℝ)
    (hs : F.d x (γ s) = dist X !₂[s, 0]) :
    isComparisonPoint F γ x X := by
  intro t
  have e : t - (2 * s - t) = 2 * (t - s) := by ring
  have key := F.dist_sq_le_of_segment (x := γ t) (v := γ (2 * s - t)) (c := γ s) (r := 1 / 2)
    ⟨by norm_num, by norm_num⟩
    (by rw [hγ, hγ, e, abs_mul, abs_two]; ring)
    (by rw [hγ, hγ, e, show s - (2 * s - t) = t - s by ring, abs_mul, abs_two]; ring) x
  rw [F.d_comm _ x, F.d_comm _ x, F.d_comm _ x, hs, hγ, sq_abs] at key
  have h2 := hle (2 * s - t)
  refine (pow_left_inj₀ (F.d_nonneg _ _) dist_nonneg two_ne_zero).1 (le_antisymm (hle t) ?_)
  rw [dist_sq_to_axis_point] at *
  nlinarith

variable (G : GeodesicValuation P) {γ : ℝ → P}

theorem isComparisonPoint.interp (hγ : ∀ s t, G.d (γ s) (γ t) = |s - t|) {q : P} {Q : EuclideanPlane}
    (hq : isComparisonPoint G.toTensorValuation γ q Q) (s : ℝ)
    {l : ℝ} (hl : l ∈ Set.Icc (0 : ℝ) 1) :
    isComparisonPoint G.toTensorValuation γ (G.interp (γ s) q l) ((1 - l) • !₂[s, 0] + l • Q) := by
  refine isComparisonPoint_of_le_of_eq G.toTensorValuation hγ (fun t => ?_) s ?_
  · have h := d_geodesic_sq_le G (γ s) q hl (γ t)
    rw [hγ, G.d_comm (γ s) q, hq, hq] at h
    rw [dist_sq_affine_combination, dist_axis_points, dist_comm _ Q]; exact h
  · rw [G.d_comm, d_left_geodesic G _ _ hl, dist_comm, dist_left_affine_combination _ _ hl.1, dist_comm, ← hq, G.d_comm]

theorem isComparisonPoint.dist_eq_of_on_axis {F : TensorValuation P} {x y : P} {X Y : EuclideanPlane} (hx : isComparisonPoint F γ x X) (hy : isComparisonPoint F γ y Y)
    (h0 : X 1 = 0) :
    F.d x y = dist X Y := by
  have hX : X = !₂[X 0, 0] := by ext i; fin_cases i <;> simp [h0]
  rw [d_eq_of_d_eq_zero_left F (y := γ (X 0)) (by rw [hx, ← hX, dist_self]) y, F.d_comm, hy, dist_comm, ← hX]

theorem isComparisonPoint.dist_le2 (hγ : ∀ s t, G.d (γ s) (γ t) = |s - t|) {x y : P} {X Y : EuclideanPlane}
    (hx : isComparisonPoint G.toTensorValuation γ x X)
    (hy : isComparisonPoint G.toTensorValuation γ y Y) (hX : 0 ≤ X 1) (hY : 0 ≤ Y 1) : dist X Y ≤ G.d x y := by
  rcases hX.eq_or_lt with h0 | hXZero
  · exact (isComparisonPoint.dist_eq_of_on_axis hx hy h0.symm).ge
  rcases hY.eq_or_lt with h0 | hYNonneg
  · rw [G.d_comm, dist_comm]; exact (isComparisonPoint.dist_eq_of_on_axis hy hx h0.symm).ge
  obtain ⟨σ, hSigmaPos, hσ1, hs⟩ : ∃ σ : ℝ, 0 < σ ∧ σ < 1 ∧ (1 - σ) * X 1 = σ * Y 1 :=
    ⟨X 1 / (X 1 + Y 1), by positivity, (div_lt_one (by positivity)).2 (by linarith),
      by field_simp; ring⟩
  obtain ⟨u, hu⟩ : ∃ u, (1 - σ) * X 0 + σ * u = σ * Y 0 :=
    ⟨(σ * Y 0 - (1 - σ) * X 0) / σ, by field_simp; ring⟩
  have hσ : σ ∈ Set.Icc (0 : ℝ) 1 := ⟨hSigmaPos.le, hσ1.le⟩
  have hw := isComparisonPoint.interp G hγ hy 0 hσ
  set w := G.interp (γ 0) y σ
  have hW : (1 - σ) • X + σ • !₂[u, 0] = (1 - σ) • !₂[0, 0] + σ • Y := by
    ext i; fin_cases i <;> simp <;> linarith
  have h1 := d_geodesic_sq_le G x (γ u) hσ w
  have h2 := d_geodesic_sq_le G (γ 0) y hσ x
  have e1 := dist_sq_affine_combination X !₂[u, 0] ((1 - σ) • !₂[0, 0] + σ • Y) σ
  have e2 := dist_sq_affine_combination !₂[0, 0] Y X σ
  rw [G.d_comm (γ u), hw, hx] at h1
  rw [G.d_comm w, G.d_comm (γ 0) x, hx, G.d_comm y, G.d_comm (γ 0), hy] at h2
  rw [hW, dist_self, dist_comm !₂[u, 0]] at e1
  rw [dist_comm _ X, dist_comm !₂[0, 0] X, dist_comm Y, dist_comm !₂[0, 0] Y] at e2
  have hWeightedSqDiffNonneg : 0 ≤ (1 - σ) * (G.d x w ^ 2 - dist X ((1 - σ) • !₂[0, 0] + σ • Y) ^ 2) := by
    nlinarith [sq_nonneg (G.d (G.interp x (γ u) σ) w)]
  have hSqDiffNonneg := (mul_nonneg_iff_of_pos_left (by linarith)).1 hWeightedSqDiffNonneg
  have hDistSqDiffNonneg : 0 ≤ G.d x y ^ 2 - dist X Y ^ 2 := (mul_nonneg_iff_of_pos_left hSigmaPos).1 (by linarith)
  exact (pow_le_pow_iff_left₀ dist_nonneg (G.d_nonneg x y) two_ne_zero).1 (by linarith)

theorem dist_interp_eq_planar (hγ : ∀ s t, G.d (γ s) (γ t) = |s - t|) {q : P} {Q : EuclideanPlane} (hQ : 0 ≤ Q 1)
    (hq : isComparisonPoint G.toTensorValuation γ q Q) (s t : ℝ) {l m : ℝ} (hl : l ∈ Set.Icc (0 : ℝ) 1)
    (hm : m ∈ Set.Icc (0 : ℝ) 1) :
    G.d (G.interp (γ s) q l) (G.interp (γ t) q m) =
      dist ((1 - l) • !₂[s, 0] + l • Q : EuclideanPlane) ((1 - m) • !₂[t, 0] + m • Q) := by
  have ha := isComparisonPoint.interp G hγ hq s hl
  refine le_antisymm ?_ (isComparisonPoint.dist_le2 G hγ ha (isComparisonPoint.interp G hγ hq t hm)
    (by simpa using mul_nonneg hl.1 hQ) (by simpa using mul_nonneg hm.1 hQ))
  rw [G.d_comm]
  refine d_le_of_sq_le_sq _ dist_nonneg ?_
  have h := d_geodesic_sq_le G (γ t) q hm (G.interp (γ s) q l)
  rw [G.d_comm (γ t), ha, G.d_comm q, d_geodesic_right G _ _ hl, G.d_comm (γ s), hq, G.d_comm (γ t),
    hq] at h
  rw [dist_comm, dist_sq_affine_combination, dist_comm !₂[t, 0], dist_comm Q, dist_affine_combination_right _ _ hl.2,
    dist_comm !₂[s, 0], dist_comm !₂[t, 0]]
  exact h

theorem exists_isometric_half_strip (hγ : ∀ s t, G.d (γ s) (γ t) = |s - t|) {q : P} {Q : EuclideanPlane} (hQ : 0 < Q 1)
    (hq : isComparisonPoint G.toTensorValuation γ q Q) : ∃ f : EuclideanPlane → P,
      (∀ p ∈ {w : EuclideanPlane | 0 ≤ w 1 ∧ w 1 < Q 1}, ∀ p' ∈ {w : EuclideanPlane | 0 ≤ w 1 ∧ w 1 < Q 1},
        G.d (f p) (f p') = dist p p') ∧
      ∀ s l, l < 1 → f ((1 - l) • !₂[s, 0] + l • Q) = G.interp (γ s) q l := by
  have hl (w : EuclideanPlane) (h0 : 0 ≤ w 1) (h1 : w 1 < Q 1) : w 1 / Q 1 ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨div_nonneg h0 hQ.le, ((div_lt_one hQ).2 h1).le⟩
  have key (p : EuclideanPlane) (h1 : p 1 < Q 1) :
      (1 - p 1 / Q 1) • !₂[(p 0 - p 1 / Q 1 * Q 0) / (1 - p 1 / Q 1), 0] + (p 1 / Q 1) • Q = p := by
    have : Q 1 - p 1 ≠ 0 := (sub_pos.2 h1).ne'
    ext i; fin_cases i <;> simp [hQ.ne'] <;> field_simp <;> ring
  refine ⟨fun w => G.interp (γ ((w 0 - w 1 / Q 1 * Q 0) / (1 - w 1 / Q 1))) q (w 1 / Q 1), ?_,
    fun s l h => ?_⟩
  · rintro p ⟨hp0, hp1⟩ p' ⟨hPPrimeLeft, hPPrimeRight⟩
    dsimp only
    rw [dist_interp_eq_planar G hγ hQ.le hq _ _ (hl p hp0 hp1) (hl p' hPPrimeLeft hPPrimeRight), key p hp1, key p' hPPrimeRight]
  · have h1 : 1 - l ≠ 0 := by linarith
    have e1 : ((1 - l) • !₂[s, 0] + l • Q : EuclideanPlane) 1 / Q 1 = l := by simp [hQ.ne']
    dsimp only
    rw [e1]
    congr
    simp [h1]

theorem dist_sq_barycenter_le {ι : Type} [Fintype ι] (F : TensorValuation P) (f : EuclideanPlane → P) (H : Set EuclideanPlane) (hH : Convex ℝ H)
    (hf : ∀ p ∈ H, ∀ q ∈ H, F.d (f p) (f q) = dist p q) (A : ι → EuclideanPlane) (hA : ∀ i, A i ∈ H) (l : ι → ℝ)
    (hl : ∀ i, 0 ≤ l i) (hSumWeightsEqOne : ∑ i, l i = 1) (p : P) :
    F.d p (f (∑ j, l j • A j)) ^ 2 ≤
      ∑ i, l i * (F.d p (f (A i)) ^ 2 - dist (∑ j, l j • A j) (A i) ^ 2) := by
  set w := ∑ j, l j • A j
  have hc : ConvexOn ℝ H fun u => F.d (f u) p ^ 2 - dist u w ^ 2 := by
    refine ⟨hH, fun a ha b hb α β hα hβ hαβ => ?_⟩
    obtain rfl : α = 1 - β := by linarith
    have hm := hH ha hb hα hβ hαβ
    have h := F.dist_sq_le_of_segment (x := f a) (v := f b) (c := f ((1 - β) • a + β • b)) ⟨hβ, by linarith⟩
      (by rw [hf _ ha _ hm, hf _ ha _ hb, dist_left_affine_combination _ _ hβ])
      (by rw [hf _ hm _ hb, hf _ ha _ hb, dist_affine_combination_right _ _ (by linarith)]) p
    rw [hf _ ha _ hb] at h
    have e := dist_sq_affine_combination a b w β
    simp only [smul_eq_mul]; linarith
  have : F.d (f w) p ^ 2 - dist w w ^ 2 ≤ _ := hc.map_sum_le (fun i _ => hl i) hSumWeightsEqOne (fun i _ => hA i)
  simp only [dist_self, smul_eq_mul] at this
  simp only [F.d_comm p, dist_comm w]
  linarith

end PlaneGeometry2

end AuxiliaryTheory
