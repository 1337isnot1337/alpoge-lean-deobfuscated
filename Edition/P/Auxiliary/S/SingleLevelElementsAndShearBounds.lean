/- Reading edition
Proves interlacing of prefix weights, single-level norm and homogeneity laws, and
orthogonal splitting under uniform residues. At admissible places with defect-free
families, bounds projected displacements under forward-chain shears and coordinate updates.
-/

module

public import P.Auxiliary.L.LevelWeightsAndLocalPairingConditions
import P.Auxiliary.A.AuxiliarySummandsInConeDistanceBounds
import P.Auxiliary.I.IteratedCancellationAlongScaleChains
import P.Auxiliary.S.SpikeAndPrefixWeightBounds

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace AuxiliaryTheory.GrowthScaleModels
open ScaleChainCancellation

theorem staircase_succ_dominated {n : ℕ} (o : Fin n) (i : ℕ) : InterlacingTails (prefixWeight o (i + 1)) (prefixWeight o i) := by
  have up : ∀ l, tailWeight (prefixWeight o (i + 1)) l ≤ tailWeight (prefixWeight o i) l + 1 := fun l => by
    rw [prefix_weight_succ, filtration_add, tail_sum_spike]
    split_ifs <;> simp
  refine fun l => ⟨?_, up l, ?_⟩
  · rw [prefix_weight_succ, filtration_add]
    exact le_self_add
  · rcases lt_or_ge l o with h | h
    · have := tail_sum_eq_add_succ (prefixWeight o i) ⟨l, by omega⟩
      rw [prefixWeight, ite_eq_right (Fin.ne_of_lt h), ite_eq_left (Fin.lt_def.2 h), add_comm] at this
      exact (up (l + 1)).trans this.ge
    · rw [tail_sum_prefix_eq_zero_of_lt o _ (by omega)]
      exact zero_le

theorem tailSum_single_mono {n : ℕ} (o : Fin n) {t t' : ℝ≥0} (h : t ≤ t') (l : ℕ) : tailWeight (levelWeight o t) l ≤ tailWeight (levelWeight o t') l := by
  rw [tail_sum_spike, tail_sum_spike]
  split_ifs
  exacts [h, le_rfl]

namespace HeightModel
open GrowthScale
variable {R : GrowthScale} (W : HeightModel R) {σ : Type} [Fintype σ] {o : Fin R.n}

theorem singleLevel_mul {X z} (h : R.BoxLaw X z) (s t : ℝ≥0) : W.levelPoint o (s * t) X = s • W.levelPoint o t X := by
  rw [levelPoint, levelPoint, ← W.combination_smul (BoxLawsWithUniformResidues.of_joint_box_law h)]
  refine congrArg (W.K _) (funext fun p => ?_)
  simp [levelWeight]

theorem norm_singleLevel_sq {X z} (h : R.BoxLaw X z) (t : ℝ≥0) : norm2 (W.levelPoint o t X) ^ 2 = t ^ 2 * ((o + 1) * W.κ) := by
  rw [GramCone.norm_sq_eq_gram_self, levelPoint, W.gram_combination_eq_sum (BoxLawsWithUniformResidues.of_joint_box_law h), Fintype.sum_unique]
  simp only [mul_assoc, ← Finset.mul_sum, sum_spike_mul, min_self]
  ring

theorem norm_singleLevel_le {X z} (h : R.BoxLaw X z) (t : ℝ≥0) : norm2 (W.levelPoint o t X) ≤ t * √W.topGram := by
  have hκ := W.kappa_pos.le
  have ho : ((o : ℕ) : ℝ) + 1 ≤ R.n := by exact_mod_cast o.2
  refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
  rw [W.norm_singleLevel_sq h, mul_pow, Real.sq_sqrt (by unfold topGram; positivity), topGram]
  gcongr

theorem singleLevel_mem_range {Z : σ → IntegerProcess} (h : BoxLawsWithUniformResidues R Z) (t : ℝ≥0) (α : σ) : W.levelPoint o t (Z α) ∈ Set.range (W.K Z) := by
  classical
  exact ⟨_, W.combination_single_block h α (levelWeight o t)⟩

theorem combination_split_singleLevel [DecidableEq σ] {Z : σ → IntegerProcess} (h : BoxLawsWithUniformResidues R Z) (a : σ × Fin R.n → ℝ≥0) (α : σ) {t : ℝ≥0}
    (ha : ∀ j, a (α, j) = levelWeight o t j) :
    W.K Z a = W.levelPoint o t (Z α) ⊞ W.K Z (fun p => if p.1 = α then 0 else a p) ∧
      pairing2 (W.levelPoint o t (Z α)) (W.K Z fun p => if p.1 = α then 0 else a p) = 0 := by
  have split : a = (fun p => if p.1 = α then levelWeight o t p.2 else 0) + fun p => if p.1 = α then 0 else a p := by
    funext ⟨β, j⟩
    by_cases hβ : β = α <;> simp [hβ, ha]
  rw [levelPoint, ← W.combination_single_block h α (levelWeight o t), ← W.combination_add h, ← split, W.gram_combination_eq_sum h]
  refine ⟨rfl, Finset.sum_eq_zero fun β _ => ?_⟩
  by_cases hβ : β = α <;> simp [hβ]

private theorem dist_K_pair_le {X Y : IntegerProcess} {x y} (h : R.JointBoxLaw ![X, Y] ![x, y]) (r : ℕ) :
    dist (W.K ![X, Y] (pairWeights (prefixWeight o) r)) (W.levelPoint o r X) ≤ (o : ℕ) * √W.topGram := by
  have hF := BoxLawsWithUniformResidues.of_joint_box_law h
  have hζ : W.levelPoint o r X = W.K ![X, Y] fun p => levelWeight o (![r, 0] p.1 : ℕ) p.2 := by
    refine (W.combination_single_block hF 0 (levelWeight o r)).symm.trans (congrArg _ (funext fun ⟨α, j⟩ => ?_))
    fin_cases α <;> simp [levelWeight]
  have hκ := W.kappa_pos.le
  refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
  rw [hζ, W.dist_combination_sq_eq_sum hF, mul_pow, Real.sq_sqrt (by unfold topGram; positivity)]
  simp only [pairWeights, ← mul_assoc, ← Finset.sum_mul]
  refine (mul_le_mul_of_nonneg_right (Finset.sum_le_sum fun α _ => prefix_sub_spike_quadratic_le o _) hκ).trans_eq ?_
  rw [Fin.sum_univ_two, topGram]
  ring

theorem dist_proj_shear_le {𝔭 : Place2} (hAdmissible : 𝔭.IsAdmissiblePlace R) {𝔖} (hc : W.DefectFreeFamilies 𝔭 𝔖) {r z} (hr : 0 < r) (hl : W.ForwardChain 𝔭 𝔖 r z)
    {Z Y : IntegerProcess} (h : R.JointBoxLaw ![Z, Y] ![z 0, z r]) :
    dist (W.ν 𝔭 (W.levelPoint o r Z)) (W.ν 𝔭 (W.levelPoint o r (Z + (𝔭.multiplier ^ r) • Y))) ≤ 2 * (o : ℕ) * √W.topGram := by
  obtain ⟨h', e⟩ := jointBoxLaw_shear_invariant (staircase_succ_dominated o) hAdmissible hc hr hl h
  have d := (W.dist_lift_le 𝔭 _ _ hAdmissible).trans (W.dist_K_pair_le (o := o) h r)
  have d' := (W.dist_lift_le 𝔭 _ _ hAdmissible).trans (W.dist_K_pair_le (o := o) h' r)
  rw [← e] at d'
  linarith [dist_triangle_left (W.ν 𝔭 (W.levelPoint o r Z)) (W.ν 𝔭 (W.levelPoint o r (Z + (𝔭.multiplier ^ r) • Y)))
    (W.ν 𝔭 (W.K ![Z, Y] (pairWeights (prefixWeight o) r)))]

theorem dist_proj_shear_indep_le {𝔭 : Place2} (hAdmissible : 𝔭.IsAdmissiblePlace R) {𝔖} (hc : W.DefectFreeFamilies 𝔭 𝔖) {r z} (hl : W.ForwardChain 𝔭 𝔖 r z) {Z Y : IntegerProcess}
    (hDataZ : R.BoxLaw Z (z 0)) (hY : ∀ i, Loc (Y i))
    (hi : R.IsInverseScaleError fun i => totalVariationDistance (uniformProductMeasure.map fun ω => (Z i ω, Y i ω)) ((uniformProductMeasure.map (Z i)).prod (uniformProductMeasure.map (Y i))))
    (hb : R.BoundedWithInverseScaleError Y fun i => Real.exp (z r i) / R.J i) :
    dist (W.ν 𝔭 (W.levelPoint o r Z)) (W.ν 𝔭 (W.levelPoint o r (Z + (𝔭.multiplier ^ r) • Y))) ≤ 4 * (o : ℕ) * √W.topGram := by
  have small : R.BoundedWithInverseScaleError ((𝔭.multiplier ^ r) • Y) fun i => 1 * Real.exp (z 0 i) / R.J i := by
    refine TransvectionCancel.bounded_with_inverse_scale_error_smul hb _ ?_
    filter_upwards [TransvectionCancel.eventually_pow_mul_exp_le hl r le_rfl, ModularEquidistribution.eventually_J_pos] with i h hJPos
    rw [Pi.pow_apply, abs_of_nonneg (by exact_mod_cast pow_nonneg (TransvectionCancel.multiplier_nonneg 𝔭 i) r), one_mul, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by exact_mod_cast h) hJPos.le
  have hZ' : R.BoxLaw (Z + (𝔭.multiplier ^ r) • Y) (z 0) :=
    (box_indep_add_small_shift hDataZ (fun _ => hY) (approxIndependent_of_tv (hDataZ.1 ()) hY hi) (fun i y => (𝔭.multiplier ^ r) i * y ()) ⟨1, small⟩).1
  rcases r.eq_zero_or_pos with rfl | hr
  · rw [Nat.cast_zero, ← zero_mul 0, W.singleLevel_mul hDataZ, W.singleLevel_mul hZ', GramCone.zero_smul', GramCone.zero_smul', dist_self]
    positivity
  have l : ∀ α i, Loc (![Z, Y] α i) := fun α => by
    fin_cases α
    exacts [hDataZ.1 (), hY]
  obtain ⟨T, hT, hind⟩ := exists_independent_box l (hl.1 r le_rfl).2
  have hTi := approx_indep_of_indepFun (R := R) (hT.1 ()) l hind
  obtain ⟨hT', hTAux⟩ := box_indep_add_small_shift hT l hTi (fun _ x => x 1) ⟨1, by
    simp only [one_mul]
    exact hb⟩
  have c₁ : R.JointBoxLaw ![Z, T + Y] ![z 0, z r] :=
    jointBoxLaw_pair_of_independent hDataZ hT' (hTAux.comp (hT'.1 ()) l fun _ _ x => x 0)
  have c₂ : R.JointBoxLaw ![Z + (𝔭.multiplier ^ r) • Y, T] ![z 0, z r] :=
    jointBoxLaw_pair_of_independent hZ' hT (hTi.comp (hT.1 ()) l fun _ i x => x 0 + (𝔭.multiplier ^ r) i * x 1)
  have d₁ := W.dist_proj_shear_le (o := o) hAdmissible hc hr hl c₁
  have d₂ := W.dist_proj_shear_le (o := o) hAdmissible hc hr hl c₂
  rw [smul_add, ← add_assoc, add_right_comm] at d₁
  linarith [dist_triangle_right (W.ν 𝔭 (W.levelPoint o r Z)) (W.ν 𝔭 (W.levelPoint o r (Z + (𝔭.multiplier ^ r) • Y)))
    (W.ν 𝔭 (W.levelPoint o r (Z + (𝔭.multiplier ^ r) • Y + (𝔭.multiplier ^ r) • T)))]

theorem dist_proj_update_sq_le [DecidableEq σ] {𝔭 : Place2} (hAdmissible : 𝔭.IsAdmissiblePlace R) {𝔖} (hc : W.DefectFreeFamilies 𝔭 𝔖) {Z : σ → IntegerProcess} {z}
    (hz : ∀ α, z α ∈ 𝔖) (α : σ) {Z' : IntegerProcess} (h : R.JointBoxLaw Z z) (h' : R.JointBoxLaw (Function.update Z α Z') z)
    (a : σ × Fin R.n → ℝ≥0) {t : ℝ≥0} (ha : ∀ j, a (α, j) = levelWeight o t j) {δ : ℝ}
    (hδ : dist (W.ν 𝔭 (W.levelPoint o t (Z α))) (W.ν 𝔭 (W.levelPoint o t Z')) ≤ δ) :
    dist (W.ν 𝔭 (W.K Z a)) (W.ν 𝔭 (W.K (Function.update Z α Z') a)) ^ 2 ≤ 8 * δ * norm2 (W.K Z a) + 4 * δ ^ 2 := by
  have hF := BoxLawsWithUniformResidues.of_joint_box_law h
  have hF' := BoxLawsWithUniformResidues.of_joint_box_law h'
  set weightOffAlpha : σ × Fin R.n → ℝ≥0 := fun p => if p.1 = α then 0 else a p with hWeightOffAlphaDef
  have hKUpdateEq : W.K (Function.update Z α Z') weightOffAlpha = W.K Z weightOffAlpha := W.combination_congr_on_support hF' hF _ fun β ⟨j, hj⟩ =>
    Function.update_of_ne (fun e => hj (ite_eq_left e)) _ _
  obtain ⟨e, p⟩ := W.combination_split_singleLevel hF a α ha
  obtain ⟨e', p'⟩ := W.combination_split_singleLevel hF' a α ha
  rw [← hWeightOffAlphaDef] at e p
  rw [← hWeightOffAlphaDef, hKUpdateEq, Function.update_self] at e' p'
  have hcd : W.busemannDefect 𝔭 (W.K Z weightOffAlpha) (W.levelPoint o t (Z α)) = 0 := hc Z z h hz _ (W.singleLevel_mem_range hF t α) _ ⟨weightOffAlpha, rfl⟩
  have h4 := AuxiliarySummandComparison.dist_sq_add_common_le W hAdmissible (p.trans p'.symm).le hδ
  rw [hcd, mul_zero, add_zero, ← e, ← e'] at h4
  have hω : norm2 (W.K Z weightOffAlpha) ≤ norm2 (W.K Z a) := by
    refine abs_le_of_sq_le_sq' ?_ dist_nonneg |>.2
    rw [GramCone.norm_sq_eq_gram_self (W.K Z a), e, GramCone.gram_box_self, p, ← GramCone.norm_sq_eq_gram_self, ← GramCone.norm_sq_eq_gram_self]
    linarith [sq_nonneg (norm2 (W.levelPoint o t (Z α)))]
  have h0 : 0 ≤ δ := dist_nonneg.trans hδ
  refine h4.trans ?_
  gcongr

end HeightModel
end AuxiliaryTheory.GrowthScaleModels
