/- Reading edition
Studies level points and prefix weights, computing norms and splittings of families, and
bounds projected distances between a family and its sheared version using forward chains
and defect-free hypotheses.
-/

module

public import P.Auxiliary.T.TopWeightsAndBusemannConditions
import P.Auxiliary.A.AuxiliarySummandShearComparison
import P.Auxiliary.S.ScaleChainCancellationLemmas
import P.Auxiliary.P.PrefixWeightCombinatorics

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace AuxiliaryTheory.EffectiveMixedShimuraModelForm
open ScaleChainCancellation

theorem staircase_succ_dominated {n : ℕ} (o : Fin n) (i : ℕ) : InterlacingTails (prefixWeight o (i + 1)) (prefixWeight o i) :=
    fun l => by
  rw [prefix_weight_succ, filtration_add, filtration_add, tail_sum_spike, tail_sum_spike]
  refine ⟨le_self_add, add_le_add le_rfl ?_, ?_⟩
  · split_ifs <;> simp
  split_ifs with h
  · have hn : l < n := by omega
    have hw : prefixWeight o i ⟨l, hn⟩ = 1 := by
      simp [prefixWeight, Fin.ext_iff, Fin.lt_def, show l ≠ (o : ℕ) by omega, show l < (o : ℕ) by omega]
    have := tail_sum_eq_add_succ (prefixWeight o i) ⟨l, hn⟩
    rw [Fin.val_mk, hw] at this
    rw [this, add_comm]
  · rw [tail_sum_prefix_eq_zero_of_lt o i (by omega)]
    simp

theorem tailSum_single_mono {n : ℕ} (o : Fin n) {t t' : ℝ≥0} (h : t ≤ t') (l : ℕ) :
    level2 (levelWeight o t) l ≤ level2 (levelWeight o t') l := by
  rw [tail_sum_spike, tail_sum_spike]
  split_ifs
  exacts [h, le_rfl]

namespace HeightModel
open GrowthScale
variable {R : GrowthScale} (W : HeightModel R) {σ : Type} [Fintype σ] {o : Fin R.n}

theorem singleLevel_mul {X z} (h : R.BoxLaw X z) (s t : ℝ≥0) : W.levelPoint o (s * t) X = s • W.levelPoint o t X := by
  rw [levelPoint, levelPoint, ← W.combination_smul (StructuralData.of_joint_box_law h)]
  refine congrArg (W.K _) (funext fun p => ?_)
  simp only [levelWeight, Pi.smul_apply, smul_eq_mul]
  split_ifs <;> simp

theorem norm_singleLevel_sq {X z} (h : R.BoxLaw X z) (t : ℝ≥0) :
    norm2 (W.levelPoint o t X) ^ 2 = t ^ 2 * ((o + 1) * W.κ) := by
  rw [GramCone.norm_sq_eq_weighted_step_sum, levelPoint, W.gram_combination_eq_sum (StructuralData.of_joint_box_law h), Fintype.sum_unique,
    Finset.sum_eq_single o (fun j _ hj => by simp [levelWeight, hj]) (by simp),
    Finset.sum_eq_single o (fun j _ hj => by simp [levelWeight, hj]) (by simp)]
  simp only [levelWeight, ite_true, min_self]
  ring

theorem norm_singleLevel_le {X z} (h : R.BoxLaw X z) (t : ℝ≥0) : norm2 (W.levelPoint o t X) ≤ t * √W.topGram := by
  have hz : 0 ≤ W.topGram := mul_nonneg (Nat.cast_nonneg _) W.growth.le
  have ho : ((o : ℕ) : ℝ) + 1 ≤ R.n := by exact_mod_cast o.2
  refine (sq_le_sq₀ dist_nonneg (by positivity)).1 ?_
  rw [W.norm_singleLevel_sq h, mul_pow, Real.sq_sqrt hz, topGram]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ho W.growth.le) (sq_nonneg _)

theorem singleLevel_mem_range {Z : σ → IntegerProcess} (h : StructuralData R Z) (t : ℝ≥0) (α : σ) :
    W.levelPoint o t (Z α) ∈ Set.range (W.K Z) := by
  classical
  exact ⟨_, W.combination_single_block h α (levelWeight o t)⟩

theorem combination_split_singleLevel [DecidableEq σ] {Z : σ → IntegerProcess} (h : StructuralData R Z) (a : σ × Fin R.n → ℝ≥0) (α : σ)
    {t : ℝ≥0} (ha : ∀ j, a (α, j) = levelWeight o t j) :
    W.K Z a = W.levelPoint o t (Z α) ⊞ W.K Z (fun p => if p.1 = α then 0 else a p) ∧
      pairing2 (W.levelPoint o t (Z α)) (W.K Z fun p => if p.1 = α then 0 else a p) = 0 := by
  have hs : W.levelPoint o t (Z α) = W.K Z fun p => if p.1 = α then levelWeight o t p.2 else 0 :=
    (W.combination_single_block h α _).symm
  have hsum : a = (fun p => if p.1 = α then levelWeight o t p.2 else 0) +
      fun p => if p.1 = α then 0 else a p := by
    funext ⟨β, j⟩
    by_cases hβ : β = α
    · subst hβ
      simp [ha]
    · simp [hβ]
  refine ⟨by rw [hs, ← W.combination_add h, ← hsum], ?_⟩
  rw [hs, W.gram_combination_eq_sum h]
  refine Finset.sum_eq_zero fun β _ => ?_
  by_cases hβ : β = α <;> simp [hβ]

private theorem dist_K_pair_le {X Y : IntegerProcess} {x y} (h : R.JointBoxLaw ![X, Y] ![x, y]) (r : ℕ) :
    dist (W.K ![X, Y] (pairWeights (prefixWeight o) r)) (W.levelPoint o r X) ≤ (o : ℕ) * √W.topGram := by
  have hF := StructuralData.of_joint_box_law h
  have hs : W.levelPoint o r X = W.K ![X, Y] fun p => if p.1 = 0 then levelWeight o r p.2 else 0 :=
    (W.combination_single_block hF 0 _).symm
  have hz : 0 ≤ W.topGram := mul_nonneg (Nat.cast_nonneg _) W.growth.le
  have s0 : ∀ j, levelWeight o ((0 : ℕ) : ℝ≥0) j = 0 := fun j => by simp [levelWeight]
  have e0 := mul_le_mul_of_nonneg_right (prefix_sub_spike_quadratic_le o r) W.growth.le
  have e1 := mul_le_mul_of_nonneg_right (prefix_sub_spike_quadratic_le o 0) W.growth.le
  simp only [Finset.sum_mul, mul_assoc, s0, NNReal.coe_zero, sub_zero] at e0 e1
  refine (sq_le_sq₀ dist_nonneg (by positivity)).1 ?_
  rw [hs, W.dist_combination_sq_eq_sum hF, Fin.sum_univ_two, mul_pow, Real.sq_sqrt hz, topGram]
  simp only [pairWeights, Matrix.cons_val_zero, Matrix.cons_val_one, ite_true,
    Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, ite_false, NNReal.coe_zero, sub_zero, Fin.isValue,
    mul_assoc]
  linarith

theorem dist_proj_shear_le {𝔭 : Place2} (hWithinBounds3 : 𝔭.withinBounds R) {𝔖} (hc : W.DefectFreeFamilies 𝔭 𝔖) {r z} (hr : 0 < r)
    (hl : W.ForwardChain 𝔭 𝔖 r z) {Z Y : IntegerProcess} (h : R.JointBoxLaw ![Z, Y] ![z 0, z r]) :
    dist (W.ν 𝔭 (W.levelPoint o r Z)) (W.ν 𝔭 (W.levelPoint o r (Z + (𝔭.convolveMatrix ^ r) • Y))) ≤
      2 * (o : ℕ) * √W.topGram := by
  obtain ⟨h', hResultSpec⟩ := jointBoxLaw_shear_invariant (W := W) (staircase_succ_dominated o) hWithinBounds3 hc hr hl h
  have d := (W.dist_le3 𝔭 _ _ hWithinBounds3).trans (W.dist_K_pair_le (o := o) h r)
  have d' := (W.dist_le3 𝔭 _ _ hWithinBounds3).trans (W.dist_K_pair_le (o := o) h' r)
  rw [← hResultSpec] at d'
  exact (dist_triangle_left _ _ _).trans ((add_le_add d d').trans_eq (by ring))

theorem dist_proj_shear_indep_le {𝔭 : Place2} (hWithinBounds3 : 𝔭.withinBounds R) {𝔖} (hc : W.DefectFreeFamilies 𝔭 𝔖) {r z}
    (hl : W.ForwardChain 𝔭 𝔖 r z) {Z Y : IntegerProcess} (hDataZ : R.BoxLaw Z (z 0)) (hY : ∀ i, Loc (Y i))
    (hi : R.IsInverseScaleError fun i => totalVariationDistance (pairConsistencyIndicator.map fun ω => (Z i ω, Y i ω)) ((pairConsistencyIndicator.map (Z i)).prod (pairConsistencyIndicator.map (Y i))))
    (hb : R.ImportedBelow Y fun i => Real.exp (z r i) / R.J i) :
    dist (W.ν 𝔭 (W.levelPoint o r Z)) (W.ν 𝔭 (W.levelPoint o r (Z + (𝔭.convolveMatrix ^ r) • Y))) ≤
      4 * (o : ℕ) * √W.topGram := by
  have small : R.ImportedBelow ((𝔭.convolveMatrix ^ r) • Y) fun i => 1 * Real.exp (z 0 i) / R.J i := by
    refine TransvectionCancel.imported_below_smul hb _ ?_
    filter_upwards [TransvectionCancel.eventually_pow_mul_exp_le hl r le_rfl, ModularEquidistribution.eventually_J_pos]
      with i hi hIndexJ
    rw [Pi.pow_apply, abs_of_nonneg (by exact_mod_cast pow_nonneg (TransvectionCancel.rank_multiplier_nonneg 𝔭 i) r),
      one_mul, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hi) hIndexJ.le
  have hZ' : R.BoxLaw (Z + (𝔭.convolveMatrix ^ r) • Y) (z 0) :=
    (box_indep_add_small_shift hDataZ (fun _ => hY) (approxIndependent_of_tv (hDataZ.1 ()) hY hi)
      (fun i y => (𝔭.convolveMatrix ^ r) i * y ()) ⟨1, small⟩).1
  rcases r.eq_zero_or_pos with rfl | hr
  · rw [Nat.cast_zero, ← zero_mul (1 : ℝ≥0), W.singleLevel_mul hDataZ, W.singleLevel_mul hZ', GramCone.zero_smul',
      GramCone.zero_smul', dist_self]
    positivity
  have l : ∀ α i, Loc (![Z, Y] α i) := fun α => by
    fin_cases α
    exacts [hDataZ.1 (), hY]
  obtain ⟨T, hT, hind⟩ := remove_basic_tensor l (hl.1 r le_rfl).2
  have hTi := approx_indep_of_indepFun (R := R) (hT.1 ()) l hind
  obtain ⟨hT', hTAux⟩ := box_indep_add_small_shift hT l hTi (fun _ x => x 1) ⟨1, by
    simp only [one_mul]
    exact hb⟩
  have c₁ : R.JointBoxLaw ![Z, T + Y] ![z 0, z r] :=
    jointBoxLaw_pair_of_independent hDataZ hT' (hTAux.comp (hT'.1 ()) l fun _ _ x => x 0)
  have c₂ : R.JointBoxLaw ![Z + (𝔭.convolveMatrix ^ r) • Y, T] ![z 0, z r] :=
    jointBoxLaw_pair_of_independent hZ' hT (hTi.comp (hT.1 ()) l fun _ i x => x 0 + (𝔭.convolveMatrix ^ r) i * x 1)
  have d₁ := W.dist_proj_shear_le hWithinBounds3 hc hr hl c₁ (o := o)
  have d₂ := W.dist_proj_shear_le hWithinBounds3 hc hr hl c₂ (o := o)
  rw [smul_add, ← add_assoc, add_right_comm] at d₁
  exact (dist_triangle_right _ _ _).trans ((add_le_add d₁ d₂).trans_eq (by ring))

theorem dist_proj_update_sq_le [DecidableEq σ] {𝔭 : Place2} (hWithinBounds3 : 𝔭.withinBounds R) {𝔖} (hc : W.DefectFreeFamilies 𝔭 𝔖)
    {Z : σ → IntegerProcess} {z} (hz : ∀ α, z α ∈ 𝔖) (α : σ) {Z' : IntegerProcess} (h : R.JointBoxLaw Z z)
    (h' : R.JointBoxLaw (Function.update Z α Z') z) (a : σ × Fin R.n → ℝ≥0) {t : ℝ≥0}
    (ha : ∀ j, a (α, j) = levelWeight o t j) {δ : ℝ}
    (hδ : dist (W.ν 𝔭 (W.levelPoint o t (Z α))) (W.ν 𝔭 (W.levelPoint o t Z')) ≤ δ) :
    dist (W.ν 𝔭 (W.K Z a)) (W.ν 𝔭 (W.K (Function.update Z α Z') a)) ^ 2 ≤
      8 * δ * norm2 (W.K Z a) + 4 * δ ^ 2 := by
  have hF := StructuralData.of_joint_box_law h
  have hF' := StructuralData.of_joint_box_law h'
  obtain ⟨e, o₁⟩ := W.combination_split_singleLevel hF a α ha
  obtain ⟨e', o₂⟩ := W.combination_split_singleLevel hF' a α ha
  rw [Function.update_self] at e' o₂
  have hUpdateZeroCoeffEq : W.K (Function.update Z α Z') (fun p => if p.1 = α then 0 else a p) =
      W.K Z fun p => if p.1 = α then 0 else a p := by
    refine (W.combination_congr_on_support hF hF' _ fun β ⟨j, hj⟩ => ?_).symm
    have hβ : β ≠ α := fun hβ => hj (by simp [hβ])
    rw [Function.update_of_ne hβ]
  rw [hUpdateZeroCoeffEq] at e' o₂
  have clean : W.lexKey 𝔭 (W.K Z fun p => if p.1 = α then 0 else a p) (W.levelPoint o t (Z α)) = 0 :=
    hc Z z h hz _ (W.singleLevel_mem_range hF t α) _ ⟨_, rfl⟩
  have key := Density2.dist_sq_add_common_le W hWithinBounds3 (by rw [o₁, o₂]) hδ
  rw [clean, mul_zero, add_zero, ← e, ← e'] at key
  have hDeltaNonneg : 0 ≤ δ := dist_nonneg.trans hδ
  have hn : norm2 (W.K Z fun p => if p.1 = α then 0 else a p) ≤ norm2 (W.K Z a) := by
    refine (sq_le_sq₀ dist_nonneg dist_nonneg).1 ?_
    rw [e, GramCone.norm_sq_eq_weighted_step_sum, GramCone.norm_sq_eq_weighted_step_sum, GramCone.gram_box_self2, o₁]
    nlinarith [GramCone.norm_sq_eq_weighted_step_sum (W.levelPoint o t (Z α)), sq_nonneg (norm2 (W.levelPoint o t (Z α)))]
  nlinarith [mul_le_mul_of_nonneg_left hn hDeltaNonneg]

end HeightModel
end AuxiliaryTheory.EffectiveMixedShimuraModelForm
