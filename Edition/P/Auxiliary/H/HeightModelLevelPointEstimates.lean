/- Reading edition
Proves height model facts including slope bounds at top points, exact distances along rays
where defects vanish, Gram identities for block level weights, and stability of level
points under small independent perturbations at finite and infinite places.
-/

module

public import P.Auxiliary.B.BlockLevelWeightLowerBound
import P.Auxiliary.C.ChainIndexAndAdmissibleLogLimits

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace AuxiliaryTheory.EffectiveMixedShimuraModelForm

namespace HeightModel
variable {R : GrowthScale} (W : HeightModel R) {σ : Type} [Fintype σ] {𝔭 : Place2}

theorem Top.model_integral_le_pow {W : HeightModel R} (hWithinBounds3 : 𝔭.withinBounds R) (hd : 𝔭.depth R = 1) {w Θ : W.X} (hw : W.Top 𝔭 w)
    (hD : W.D Θ = 0) (hi : 0 ≤ pairing2 w Θ) (x : W.X) : W.busemannSlope 𝔭 x (W.ν 𝔭 (w ⊞ Θ)) ≤ W.D x + pairing2 x Θ := by
  set p := W.ν 𝔭 (w ⊞ Θ)
  have hcol : ∀ y y', (W.busemannSlope 𝔭 y p - W.D y) + (W.busemannSlope 𝔭 y' p - W.D y') ≤
      W.busemannSlope 𝔭 (y ⊞ y') p - W.D (y ⊞ y') := by
    intro y y'
    have := W.col (fun _ : Unit => 𝔭) (fun _ => p) y y' (fun _ => hWithinBounds3)
      (fun a b hab => (hab (Subsingleton.elim a b)).elim)
    simp only [Finset.univ_unique, Finset.sum_singleton, hd, one_mul] at this
    linarith
  have hNonneg6 : ∀ q, W.busemannSlope 𝔭 0 q = 0 := fun q => by
    simpa [GramCone.zero_smul'] using W.busemann_smul_shift 𝔭 0 x q hWithinBounds3
  have hDiffLe : ∀ y, W.busemannSlope 𝔭 y p - W.D y ≤ norm2 y * norm2 Θ := by
    intro y
    have hl := W.abs_pairing_sub_le_of_volume_zero 𝔭 y 0 p (W.ν 𝔭 w) hWithinBounds3
    rw [hNonneg6, hNonneg6, sub_zero, sub_zero] at hl
    have hDistLe : dist p (W.ν 𝔭 w) ≤ norm2 Θ :=
      (W.dist_le3 𝔭 _ _ hWithinBounds3).trans (by rw [dist_comm]; exact GramCone.dist_self_box_le_norm w Θ)
    have := hw y
    nlinarith [mul_le_mul_of_nonneg_left hDistLe (dist_nonneg : 0 ≤ dist y 0)]
  have hΘ : norm2 Θ ^ 2 ≤ W.busemannSlope 𝔭 Θ p - W.D Θ := by
    rw [hD, sub_zero, GramCone.norm_sq_eq_weighted_step_sum]
    refine le_trans ?_ (W.gramLe 𝔭 Θ _ hWithinBounds3)
    have := GramCone.gram_add_le_box Θ w Θ
    rw [GramCone.inner_comm Θ w] at this
    linarith
  refine ExpBounds.le_of_forall_small_nnreal_error (norm2 x ^ 2 / 2) fun ς hSigma _ => ?_
  have h1 := hcol Θ (ς • x)
  simp only [W.busemann_smul_shift 𝔭 ς x p hWithinBounds3, W.D_smul_translate] at h1
  have h2 := hDiffLe (Θ ⊞ ς • x)
  have hn2 : norm2 (Θ ⊞ ς • x) ^ 2 = norm2 Θ ^ 2 + ς ^ 2 * norm2 x ^ 2 + 2 * ς * pairing2 x Θ := by
    simp only [GramCone.norm_sq_eq_weighted_step_sum, GramCone.gram_box_self2, GramCone.inner_smul_smul, GramCone.gram_smul_right,
      GramCone.inner_comm Θ x]
    ring
  have hAmGm : norm2 (Θ ⊞ ς • x) * norm2 Θ ≤ (norm2 (Θ ⊞ ς • x) ^ 2 + norm2 Θ ^ 2) / 2 := by
    nlinarith [sq_nonneg (norm2 (Θ ⊞ ς • x) - norm2 Θ)]
  have hm : (ς : ℝ) * (W.busemannSlope 𝔭 x p - W.D x) ≤ ς * (pairing2 x Θ + ς * (norm2 x ^ 2 / 2)) := by nlinarith
  have := le_of_mul_le_mul_left hm (NNReal.coe_pos.2 hSigma)
  linarith

private theorem dist_along_ray_of_defect_vanishes (hWithinBounds3 : 𝔭.withinBounds R) {Z : σ → IntegerProcess} (h : StructuralData R Z)
    (hc : W.DefectVanishesOn 𝔭 (Set.range (W.K Z))) (a b)
    {s t : ℝ≥0} (hst : s ≤ t) :
    dist (W.ν 𝔭 (W.K Z (a + s • b))) (W.ν 𝔭 (W.K Z (a + t • b))) = (t - s) * norm2 (W.K Z b) := by
  have ht : a + t • b = (a + s • b) + (t - s) • b := by
    rw [add_assoc, ← add_smul, add_tsub_cancel_of_le hst]
  have hx := W.combination_add h (a + s • b) ((t - s) • b)
  rw [W.combination_smul h, ← ht] at hx
  have hm : ∀ c, W.K Z c ∈ Set.range (W.K Z) := fun c => ⟨c, rfl⟩
  refine le_antisymm ?_ ?_
  · refine (W.dist_le3 𝔭 _ _ hWithinBounds3).trans ?_
    rw [hx, ← NNReal.coe_sub hst, ← GramCone.normOf_smul]
    exact GramCone.dist_self_box_le_norm _ _
  ·
    have hNonneg6 : ∀ p, W.busemannSlope 𝔭 0 p = 0 := fun p => by
      simpa [GramCone.zero_smul'] using W.busemann_smul_shift 𝔭 0 (W.K Z b) p hWithinBounds3
    have hl := W.abs_pairing_sub_le_of_volume_zero 𝔭 (W.K Z b) 0 (W.ν 𝔭 (W.K Z (a + t • b))) (W.ν 𝔭 (W.K Z (a + s • b))) hWithinBounds3
    have c1 := hc _ (hm (a + t • b)) _ (hm b)
    have c2 := hc _ (hm (a + s • b)) _ (hm b)
    simp only [HeightModel.lexKey, sub_eq_zero] at c1 c2
    rw [hNonneg6, hNonneg6, c1, c2, sub_zero, sub_zero] at hl
    have hip : pairing2 (W.K Z (a + t • b)) (W.K Z b) - pairing2 (W.K Z (a + s • b)) (W.K Z b) =
        (t - s) * norm2 (W.K Z b) ^ 2 := by
      rw [GramCone.norm_sq_eq_weighted_step_sum, ht]
      simp only [W.gram_combination_eq_sum h, Pi.add_apply, Pi.smul_apply, smul_eq_mul, NNReal.coe_add, NNReal.coe_mul,
        NNReal.coe_sub hst, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
        Finset.sum_congr rfl fun _ _ => ?_
      ring
    have hd : dist (W.K Z b) 0 = norm2 (W.K Z b) := rfl
    rw [hip, hd, dist_comm (W.ν 𝔭 _)] at hl
    rcases (dist_nonneg : 0 ≤ dist (W.K Z b) 0).eq_or_lt with h0 | h0
    · rw [hd] at h0; rw [← h0, mul_zero]; exact dist_nonneg
    · rw [sq, ← mul_assoc] at hl
      exact le_of_mul_le_mul_right (by linarith) h0

theorem ray_compatible_of_defect_vanishes (hWithinBounds3 : 𝔭.withinBounds R) {Z : σ → IntegerProcess} (h : StructuralData R Z)
    (hc : W.DefectVanishesOn 𝔭 (Set.range (W.K Z))) (a b) :
    W.PairingBoxLowerBound 𝔭 (W.K Z a) (W.K Z b) := by
  intro x
  let γ : ℝ≥0 → W.B 𝔭 := fun u => W.ν 𝔭 (W.K Z (a + u • b))
  have h0 : γ 0 = W.ν 𝔭 (W.K Z a) := by simp [γ]
  have h1 : γ 1 = W.ν 𝔭 (W.K Z a ⊞ W.K Z b) := by simp [γ, W.combination_add h]
  have hLinearLe : ∀ T : ℝ≥0, pairing2 x (W.K Z a) + T * pairing2 x (W.K Z b) ≤ W.busemannSlope 𝔭 x (γ T) := fun T => by
    refine le_trans ?_ (W.gramLe 𝔭 x _ hWithinBounds3)
    rw [W.combination_add h, W.combination_smul h, ← GramCone.gram_smul_right]
    exact GramCone.gram_add_le_box _ _ _
  have key : W.busemannSlope 𝔭 x (γ 0) + pairing2 x (W.K Z b) ≤ W.busemannSlope 𝔭 x (γ 1) := by
    refine ExpBounds.le_of_forall_small_nnreal_error (W.busemannSlope 𝔭 x (γ 0) - pairing2 x (W.K Z a)) fun ε hε hEpsLe12 => ?_
    have he : (ε : ℝ) * ((ε⁻¹ : ℝ≥0) : ℝ) = 1 := by
      rw [NNReal.coe_inv]; exact mul_inv_cancel₀ (NNReal.coe_ne_zero.2 hε.ne')
    have hOneLeInv : (1 : ℝ≥0) ≤ ε⁻¹ := (one_le_inv₀ hε).2 hEpsLe12
    have hEpsMem : (ε : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨NNReal.coe_nonneg _, by exact_mod_cast hEpsLe12⟩
    have hg : γ 1 = CompleteCATZeroSpace.interp (γ 0) (γ ε⁻¹) ε := by
      refine CompleteCATZeroSpace.eq_geodesic_of_dist_le hEpsMem ?_ ?_
      · show dist (W.ν 𝔭 (W.K Z (a + (0 : ℝ≥0) • b))) (W.ν 𝔭 (W.K Z (a + (1 : ℝ≥0) • b))) ≤
          ε * dist (W.ν 𝔭 (W.K Z (a + (0 : ℝ≥0) • b))) (W.ν 𝔭 (W.K Z (a + ε⁻¹ • b)))
        rw [W.dist_along_ray_of_defect_vanishes hWithinBounds3 h hc a b zero_le_one,
          W.dist_along_ray_of_defect_vanishes hWithinBounds3 h hc a b (zero_le : (0 : ℝ≥0) ≤ ε⁻¹)]
        simp only [NNReal.coe_one, NNReal.coe_zero, sub_zero, one_mul]
        rw [← mul_assoc, he, one_mul]
      · show dist (W.ν 𝔭 (W.K Z (a + (1 : ℝ≥0) • b))) (W.ν 𝔭 (W.K Z (a + ε⁻¹ • b))) ≤
          (1 - ε) * dist (W.ν 𝔭 (W.K Z (a + (0 : ℝ≥0) • b))) (W.ν 𝔭 (W.K Z (a + ε⁻¹ • b)))
        rw [W.dist_along_ray_of_defect_vanishes hWithinBounds3 h hc a b hOneLeInv, W.dist_along_ray_of_defect_vanishes hWithinBounds3 h hc a b (zero_le : (0 : ℝ≥0) ≤ ε⁻¹)]
        simp only [NNReal.coe_one, NNReal.coe_zero, sub_zero]
        exact le_of_eq (by linear_combination (norm2 (W.K Z b)) * he)
    have hConvex := W.busemann_regular 𝔭 x hWithinBounds3 (γ 0) (γ ε⁻¹) ε hEpsMem
    rw [← hg] at hConvex
    have hm := mul_le_mul_of_nonneg_left (hLinearLe ε⁻¹) (NNReal.coe_nonneg ε)
    rw [mul_add, ← mul_assoc, he, one_mul] at hm
    have ha := W.gramLe 𝔭 x (W.K Z a) hWithinBounds3
    linarith
  rwa [h0, h1] at key

end HeightModel

namespace HeightEstimateModel
variable {R : GrowthScale} {a b c : ℕ → ℕ} (W : HeightEstimateModel R a b c) {σ : Type} [Fintype σ] {𝔭 : Place2}

theorem degree_eq_gram_blockLevelWeights (hn : 0 < R.n) {Z : σ → IntegerProcess} {z} (h : R.JointBoxLaw Z z) (o : σ → Fin R.n) {t : σ → ℝ≥0}
    (ht : ∀ α, (t α : ℝ) = R.budget (z α)) {w : σ × Fin R.n → ℝ≥0}
    (hw : ∀ α j, o α < j → w (α, j) = 0 ∨ t α = 0) :
    W.D (W.K Z w) = pairing2 (W.K Z w) (W.K Z (blockLevelWeights o t)) := by
  rw [W.height_combination_eq_sum hn h, W.toHeightModel.gram_combination_eq_sum (HeightModel.StructuralData.of_joint_box_law h)]
  refine Finset.sum_congr rfl fun α _ => ?_
  simp only [mass2, blockLevelWeights, levelWeight, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_eq_single (o α) (fun j' _ hj' => by simp [hj']) (by simp), ← ht α]
  simp only [↓reduceIte]
  rcases le_or_gt (j : ℕ) (o α) with hj | hj
  · rw [min_eq_left hj]; ring
  · rcases hw α j (Fin.lt_def.2 hj) with h0 | h0 <;> simp [h0]

theorem top_of_blockLevelWeights (hn : 0 < R.n) (hWithinBounds3 : 𝔭.withinBounds R) (hd : 𝔭.depth R = 1) {Z : σ → IntegerProcess} {z}
    (h : R.JointBoxLaw Z z)
    (o : σ → Fin R.n) {t : σ → ℝ≥0} (ht : ∀ α, 0 < t α ∧ (t α : ℝ) = R.budget (z α)) :
    W.toHeightModel.Top 𝔭 (W.K Z (blockLevelWeights o t)) := by
  intro x
  set w := W.K Z (blockLevelWeights o t)
  have hDEq : W.D w = pairing2 w w := W.degree_eq_gram_blockLevelWeights hn h o (fun α => (ht α).2) (w := blockLevelWeights o t)
    fun α j hj => Or.inl (by simp [blockLevelWeights, levelWeight, ne_of_gt hj])
  have hDefectLe : ∀ ς : ℝ≥0, W.D w + W.D (ς • x) - W.D (w ⊞ ς • x) ≤ ς * (W.D x - pairing2 x w) := by
    intro ς
    have hl := W.block_gram_le_height h o (fun α => ⟨(ht α).1, (ht α).2.le⟩) (w ⊞ ς • x)
    have hb := GramCone.gram_add_le_box w w (ς • x)
    rw [GramCone.gram_smul_right, GramCone.inner_comm w x, GramCone.inner_comm w (w ⊞ ς • x)] at hb
    rw [W.D_smul_translate, hDEq]
    linarith
  have hcd := W.toHeightModel.sum_depth_defect_le (fun _ : Unit => 𝔭) (fun _ => hWithinBounds3)
    (fun a b hab => (hab (Subsingleton.elim a b)).elim) w x _ (Filter.Eventually.of_forall hDefectLe)
    fun _ => 1
  simp only [Finset.univ_unique, Finset.sum_singleton, one_smul, hd, one_mul, HeightModel.lexKey] at hcd
  rw [GramCone.inner_comm w x] at hcd
  linarith

private theorem dist_levelPoint_prime_power_add_le (hn : 0 < R.n) (hWithinBounds3 : 𝔭.withinBounds R) (hd : 0 < 𝔭.depth R) (o : Fin R.n)
    {Z Y : IntegerProcess} {z}
    (hDataZ : R.BoxLaw Z z) {ρ : ℕ} (hρ : (ρ + 1) * 𝔭.depth R < R.budget z) (hY : ∀ i, Loc (Y i))
    (hi : R.IsInverseScaleError fun i => totalVariationDistance (pairConsistencyIndicator.map fun ω => (Z i ω, Y i ω)) ((pairConsistencyIndicator.map (Z i)).prod (pairConsistencyIndicator.map (Y i))))
    (hb : R.Small2 Y) :
    dist (W.ν 𝔭 (W.toHeightModel.levelPoint o ρ Z)) (W.ν 𝔭 (W.toHeightModel.levelPoint o ρ (Z + (𝔭.convolveMatrix ^ ρ) • Y))) ≤
      4 * (o : ℕ) * √W.toHeightModel.topGram := by
  have hz : R.AdmissibleLogWidth z := hDataZ.2.1 ()
  have hb' : R.ImportedBelow Y fun i => Real.exp (ExpBounds.chainIndex R 𝔭 z ρ i) / R.J i :=
    ExpBounds.small_below_exp_div_J hb (ExpBounds.tendsto_scale_shift_div_J hWithinBounds3 hz ρ) (by nlinarith)
  have hZ' : R.BoxLaw Z (ExpBounds.chainIndex R 𝔭 z 0) := by rwa [ExpBounds.chainIndex_zero]
  exact W.toHeightModel.dist_proj_shear_indep_le (o := o) hWithinBounds3 (W.flat_univ_of_depth_pos hn hWithinBounds3 hd)
    (ExpBounds.chain_property_of_depth_lt W hn hWithinBounds3 hd hz hρ) hZ' hY hi hb'

private theorem dist_scaled_levelPoint_inf_add_le (hn : 0 < R.n) {u : ℕ → ℕ} (hu : (Place2.inf u).withinBounds R) {r : ℝ≥0}
    (hd : r * (Place2.inf u).depth R = 1) (o : Fin R.n) {Z Y : IntegerProcess} {z} (hDataZ : R.BoxLaw Z z)
    (hZ' : R.BoxLaw (Z + Y) z) {t : ℝ≥0} (hBudget7 : t ≤ R.budget z) (hTwoLe22 : 2 ≤ r * t) (hY : ∀ i, Loc (Y i))
    (hi : R.IsInverseScaleError fun i => totalVariationDistance (pairConsistencyIndicator.map fun ω => (Z i ω, Y i ω)) ((pairConsistencyIndicator.map (Z i)).prod (pairConsistencyIndicator.map (Y i))))
    (hb : R.Small2 Y) :
    dist (W.ν (.inf u) (r • W.toHeightModel.levelPoint o t (Z + Y))) (W.ν (.inf u) (r • W.toHeightModel.levelPoint o t Z)) ≤
      (4 * (o : ℕ) + 6) * √W.toHeightModel.topGram := by
  have hDepthPos : 0 < (Place2.inf u).depth R := by
    by_contra hc
    nlinarith [NNReal.coe_nonneg r]
  have hTwoLeFloor : 2 ≤ ⌊r * t⌋₊ := Nat.le_floor (by exact_mod_cast hTwoLe22)
  set ρ := ⌊r * t⌋₊ - 2 with hρ
  have hFloorEq : (ρ : ℝ) + 2 = ⌊r * t⌋₊ := by rw [hρ, Nat.cast_sub hTwoLeFloor]; push_cast; ring
  have hle : ((⌊r * t⌋₊ : ℝ≥0) : ℝ) ≤ r * t := by
    exact_mod_cast Nat.floor_le (zero_le : (0 : ℝ≥0) ≤ r * t)
  have hlt : (r * t : ℝ) < ⌊r * t⌋₊ + 1 := by exact_mod_cast Nat.lt_floor_add_one (r * t)
  push_cast at hle
  have hDistBound : ∀ X, R.BoxLaw X z → dist (W.ν (.inf u) (r • W.toHeightModel.levelPoint o t X))
      (W.ν (.inf u) (W.toHeightModel.levelPoint o ρ X)) ≤ 3 * √W.toHeightModel.topGram := by
    intro X hX
    have e1 := W.toHeightModel.singleLevel_mul (o := o) hX (r * t) 1
    have e2 := W.toHeightModel.singleLevel_mul (o := o) hX ρ 1
    rw [mul_one] at e1 e2
    refine (W.dist_le3 _ _ _ hu).trans ?_
    rw [← W.toHeightModel.singleLevel_mul hX r t, e1, e2, GramCone.dist_smul_smul3]
    have hn1 := W.toHeightModel.norm_singleLevel_le (o := o) hX 1
    rw [NNReal.coe_one, one_mul] at hn1
    have habs : |((r * t : ℝ≥0) : ℝ) - ((ρ : ℝ≥0) : ℝ)| ≤ 3 := by
      rw [abs_le]; push_cast; constructor <;> linarith
    exact mul_le_mul habs hn1 (dist_nonneg) (by norm_num)
  have hmid := W.dist_levelPoint_prime_power_add_le hn hu hDepthPos o hDataZ (ρ := ρ) ?_ hY hi hb
  · simp only [Place2.convolveMatrix, one_pow, one_smul] at hmid
    calc _ ≤ dist (W.ν (.inf u) (r • W.toHeightModel.levelPoint o t (Z + Y)))
            (W.ν (.inf u) (W.toHeightModel.levelPoint o ρ (Z + Y)))
          + dist (W.ν (.inf u) (W.toHeightModel.levelPoint o ρ (Z + Y))) (W.ν (.inf u) (W.toHeightModel.levelPoint o ρ Z))
          + dist (W.ν (.inf u) (W.toHeightModel.levelPoint o ρ Z)) (W.ν (.inf u) (r • W.toHeightModel.levelPoint o t Z)) :=
          dist_triangle4 _ _ _ _
      _ ≤ 3 * √W.toHeightModel.topGram + 4 * (o : ℕ) * √W.toHeightModel.topGram + 3 * √W.toHeightModel.topGram := by
          refine add_le_add (add_le_add (hDistBound _ hZ') ?_) ?_
          · rw [dist_comm]; exact hmid
          · rw [dist_comm]; exact hDistBound _ hDataZ
      _ = _ := by ring
  · have e : (r : ℝ) * t * (Place2.inf u).depth R = t := by rw [mul_right_comm, hd, one_mul]
    have := mul_le_mul_of_nonneg_right (show (ρ : ℝ) + 1      ≤ r * t - 1 by linarith) hDepthPos.le
    nlinarith

theorem nu_inf_levelPoint_add_eq (hn : 0 < R.n) (hs : W.toHeightModel.InfiniteDepthScaling) {u : ℕ → ℕ} (hu : (Place2.inf u).withinBounds R)
    (hd : (Place2.inf u).depth R = 1) (o : Fin R.n) {Z Y : IntegerProcess} {z} (hDataZ : R.BoxLaw Z z)
    {t : ℝ≥0} (ht : 0 < t)
    (hBudget7 : t ≤ R.budget z) (hY : ∀ i, Loc (Y i))
    (hi : R.IsInverseScaleError fun i => totalVariationDistance (pairConsistencyIndicator.map fun ω => (Z i ω, Y i ω)) ((pairConsistencyIndicator.map (Z i)).prod (pairConsistencyIndicator.map (Y i))))
    (hb : R.Small2 Y) :
    W.ν (.inf u) (W.toHeightModel.levelPoint o t (Z + Y)) = W.ν (.inf u) (W.toHeightModel.levelPoint o t Z) := by
  have hZ' : R.BoxLaw (Z + Y) z :=
    ExpBounds.boxLaw_add_small hDataZ (lt_of_lt_of_le (NNReal.coe_pos.2 ht) hBudget7) hY hi hb
  set A := W.toHeightModel.levelPoint o t (Z + Y)
  set B := W.toHeightModel.levelPoint o t Z
  have hAB : norm2 A ^ 2 = norm2 B ^ 2 := by
    rw [W.toHeightModel.norm_singleLevel_sq hZ' t, W.toHeightModel.norm_singleLevel_sq hDataZ t]
  have hNonneg6 : ∀ 𝔮 p, 𝔮.withinBounds R → W.busemannSlope 𝔮 0 p = 0 := fun 𝔮 p hIdealPrime => by
    simpa [GramCone.zero_smul'] using W.busemann_smul_shift 𝔮 0 B p hIdealPrime
  have key : dist (W.ν (.inf u) A) (W.ν (.inf u) B) ^ 2 ≤ 0 := by
    refine ExpBounds.le_of_forall_small_nnreal_error (norm2 B * ((4 * (o : ℕ) + 6) * √W.toHeightModel.topGram) * t)
      fun ε hε hEpsLe12 => ?_
    have hTEpsPos : 0 < t * ε := mul_pos ht hε
    set r : ℝ≥0 := 2 / (t * ε) with hr
    have hr0 : 0 < r := div_pos two_pos hTEpsPos
    have hRMulEq : (r : ℝ) * (t * ε) = 2 := by
      rw [hr, NNReal.coe_div]; push_cast; field_simp
    obtain ⟨v, hVSpec, hVBound⟩ := ExpBounds.exists_inf_depth_eq (R := R) (s := 1 / (r : ℝ)) (by positivity)
    have hrd : (r : ℝ) * (Place2.inf v).depth R = 1 := by rw [hVBound]; field_simp
    have hTwoLe22 : 2 ≤ r * t := by
      have : (2 : ℝ) ≤ r * t := by nlinarith [NNReal.coe_nonneg t, NNReal.coe_nonneg ε]
      exact_mod_cast this
    have hResult := W.dist_scaled_levelPoint_inf_add_le hn hVSpec hrd o hDataZ hZ' hBudget7 hTwoLe22 hY hi hb
    have hS : ∀ x w, W.busemannSlope (.inf u) x (W.ν (.inf u) w) =
        (1 / (r : ℝ)) * W.busemannSlope (.inf v) x (W.ν (.inf v) (r • w)) := by
      intro x w
      have := hs u v 1 r x w hu hVSpec (by rw [hd, hVBound, NNReal.coe_one]; field_simp)
      rwa [hd, one_mul, one_smul, hVBound] at this
    have hlip := W.abs_pairing_sub_le_of_volume_zero (.inf v) B 0 (W.ν (.inf v) (r • B)) (W.ν (.inf v) (r • A)) hVSpec
    rw [hNonneg6 _ _ hVSpec, hNonneg6 _ _ hVSpec, sub_zero, sub_zero, dist_comm (W.ν _ (r • B))] at hlip
    have hq : (1 / (r : ℝ)) * (W.busemannSlope (.inf v) B (W.ν (.inf v) (r • B)) -
        W.busemannSlope (.inf v) B (W.ν (.inf v) (r • A))) ≤
        (1 / (r : ℝ)) * (norm2 B * ((4 * (o : ℕ) + 6) * √W.toHeightModel.topGram)) :=
      mul_le_mul_of_nonneg_left (hlip.trans (mul_le_mul_of_nonneg_left hResult dist_nonneg))
        (by positivity)
    have hsq := W.dist_sq_le (.inf u) B (W.ν (.inf u) A) hu
    rw [W.busemann _ _ hu, hS B A] at hsq
    have hGramEq := W.gramLe (.inf u) B B hu
    rw [hS B B, ← GramCone.norm_sq_eq_weighted_step_sum] at hGramEq
    have hTwoInvEq : 2 * (1 / (r : ℝ)) = t * ε := by
      field_simp; linarith [hRMulEq]
    nlinarith
  exact dist_le_zero.1 (by nlinarith [dist_nonneg (x := W.ν (.inf u) A) (y := W.ν (.inf u) B)])

theorem nu_fin_levelPoint_add_eq {u : ℕ → ℕ} (hu : (Place2.fin u).withinBounds R) (hd : 0 < (Place2.fin u).depth R) {o : Fin R.n}
    (ho : (o : ℕ) = 0) {Z Y : IntegerProcess} {z} (hDataZ : R.BoxLaw Z z) (hz : 2 * (Place2.fin u).depth R < R.budget z)
    (hY : ∀ i, Loc (Y i))
    (hi : R.IsInverseScaleError fun i => totalVariationDistance (pairConsistencyIndicator.map fun ω => (Z i ω, Y i ω)) ((pairConsistencyIndicator.map (Z i)).prod (pairConsistencyIndicator.map (Y i))))
    (hb : R.Small2 Y) :
    W.ν (.fin u) (W.toHeightModel.levelPoint o 1 (Z + constantLift u • Y)) = W.ν (.fin u) (W.toHeightModel.levelPoint o 1 Z) := by
  have hdist := W.dist_levelPoint_prime_power_add_le (Fin.pos o) hu hd o hDataZ (ρ := 1) (by push_cast; linarith) hY hi hb
  rw [ho, Nat.cast_zero, mul_zero, zero_mul] at hdist
  simp only [Nat.cast_one, pow_one, Place2.convolveMatrix] at hdist
  exact (dist_le_zero.1 hdist).symm

end HeightEstimateModel
end AuxiliaryTheory.EffectiveMixedShimuraModelForm
