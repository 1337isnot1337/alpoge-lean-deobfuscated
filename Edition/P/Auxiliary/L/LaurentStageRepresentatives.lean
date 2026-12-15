/- Reading edition
Constructs stage representatives from Laurent evaluation vectors along an ultrafilter
scale, proving cubic rank growth and exponential entry bounds, and compares them with
shifted origin representatives under logarithmic growth limits.
-/

module
public import P.Auxiliary.I.IntegerStepFiltrationBounds
public import P.Auxiliary.C.CubicGrowthAlongUltrafilterScales
import P.Auxiliary.R.ReindexedSubmoduleSystemMembership

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
open MetricCone CompleteCATZeroSpace
namespace StageRepresentative
open ArithmeticModel
variable {A : ArithmeticModel} {σ : UltrafilterScale}

theorem abs_rat_zpow_eq_exp_log {x : ℚ} (hx : x ≠ 0) (i : ℤ) :
    |((x ^ i : ℚ) : ℝ)| = Real.exp (i * Real.log |(x : ℝ)|) := by
  have hx' : 0 < |(x : ℝ)| := abs_pos.2 (Rat.cast_ne_zero.2 hx)
  rw [Rat.cast_zpow, abs_zpow, ← Real.log_zpow, Real.exp_log (zpow_pos hx' i)]

def laurentStepColumn (x : ℚ) (r : ℕ) (a : ℝ) (N : ℚ) : Matrix (Fin (2 * r + 1)) Unit ℚ :=
  .of fun i _ => if ((i : ℕ) : ℤ) - r = max ⌈a⌉ (-r) then N * x ^ (-(((i : ℕ) : ℤ) - r)) else 0

theorem laurentStepColumn_entriesBoundedBy {x : ℚ} (hx : 1 ≤ |x|) (r : ℕ) (a : ℝ) {N : ℚ} (hN : 0 < N) :
    entriesBoundedBy (laurentStepColumn x r a N) (Real.exp (Real.log N - a * Real.log |(x : ℝ)|)) := fun k _ => by
  have hx₀ : x ≠ 0 := abs_pos.1 (one_pos.trans_le hx)
  have hL : 0 ≤ Real.log |(x : ℝ)| := Real.log_nonneg (by exact_mod_cast hx)
  simp only [laurentStepColumn, Matrix.of_apply]
  split_ifs with h
  · have hN' : (0 : ℝ) < N := by exact_mod_cast hN
    rw [Rat.cast_mul, abs_mul, abs_rat_zpow_eq_exp_log hx₀, abs_of_pos hN',
      show Real.log N - a * Real.log |(x : ℝ)| = Real.log N + -a * Real.log |(x : ℝ)| by ring,
      Real.exp_add, Real.exp_log hN']
    gcongr
    have ha : a ≤ ((((k : ℕ) : ℤ) - r : ℤ) : ℝ) := by
      rw [h]
      exact (Int.le_ceil a).trans (by exact_mod_cast le_max_left _ _)
    have := mul_le_mul_of_nonneg_right ha hL
    push_cast at this ha ⊢
    linarith
  · rw [Rat.cast_zero, abs_zero]
    positivity

theorem laurentStepColumn_affineCompatible {z : A.M.F} {r : ℕ} (hz : LocalModels.IsIntegerStep z r) {x : ℚ} (hx : x ≠ 0) (a : ℝ) (N : ℚ)
    {S : A.M.Sub Unit} (hS : S ≤ z.step a) :
    AffineCompatible (laurentStepColumn x r a N) S (N • 1) (stepTensor z r) (laurentEvaluation x r) := by
  rcases le_or_gt ⌈a⌉ (r : ℤ) with ha | ha
  swap
  ·
    have hbot : S ≤ ⊥ := by
      refine hS.trans (le_of_eq ?_)
      rw [hz.1 a]
      refine le_bot_iff.1 ((z.anti ?_).trans hz.2.2.le)
      exact_mod_cast Int.add_one_le_iff.2 ha
    exact affineCompatible_iff.2 ⟨SubmoduleModel.Sub.map_le_iff_le_comap2.2 (hbot.trans bot_le), hbot.trans bot_le⟩
  refine affineCompatible_iff.2 ⟨?_, ?_⟩
  · rw [stepTensor, LocalModels.productSub]
    refine le_iInf fun j => ?_
    rw [SubmoduleModel.Sub.map_le_iff_le_comap2]
    erw [SubmoduleModel.Sub.comap_comap2]
    have e : @HMul.hMul (Matrix Unit (Fin (2 * r + 1)) ℚ) (Matrix (Fin (2 * r + 1)) Unit ℚ) (Matrix Unit Unit ℚ) _
        (fun _ i => @ite ℚ (i = j) (Classical.propDecidable _) 1 0) (laurentStepColumn x r a N) =
        (if ((j : ℕ) : ℤ) - r = max ⌈a⌉ (-(r : ℤ)) then N * x ^ (-(((j : ℕ) : ℤ) - r)) else 0) • 1 := by
      ext u v
      erw [Matrix.mul_apply, Finset.sum_eq_single j (fun i _ hi => by simp [hi]) (by simp)]
      simp [laurentStepColumn]
    rw [e]
    split_ifs with hj
    ·
      have hle : z.step a ≤ z.step (((j : ℕ) : ℝ) - r) := by
        have key : ((j : ℕ) : ℝ) - r = ((max ⌈a⌉ (-(r : ℤ)) : ℤ) : ℝ) := by exact_mod_cast hj
        rcases le_total (-(r : ℤ)) ⌈a⌉ with h1 | h1
        · rw [key, max_eq_left h1, ← hz.1 a]
        · rw [key, max_eq_right h1, Int.cast_neg, Int.cast_natCast, hz.2.1]
          exact le_top
      refine SubmoduleModel.Sub.le_iff_mem.2 fun y hy => ?_
      rw [SubmoduleModel.Sub.mem_comap2, arithmeticAction_smul_apply, arithmeticAction_one_apply]
      exact (z.step _).1.smul_mem _ (SubmoduleModel.Sub.le_iff_mem.1 (hS.trans hle) y hy)
    · rw [zero_smul, SubmoduleModel.Sub.comap_zero2]
      exact le_top
  · have e : laurentEvaluation x r * laurentStepColumn x r a N = N • 1 := by
      ext u v
      have hi : (((max ⌈a⌉ (-(r : ℤ)) + r).toNat : ℕ) : ℤ) - r = max ⌈a⌉ (-(r : ℤ)) := by omega
      rw [Matrix.mul_apply, Finset.sum_eq_single ⟨(max ⌈a⌉ (-(r : ℤ)) + r).toNat, by omega⟩]
      · simp only [laurentEvaluation, laurentStepColumn, Matrix.of_apply, hi, ite_true, Matrix.smul_apply, Matrix.one_apply_eq,
          smul_eq_mul, mul_one]
        rw [zpow_neg, mul_left_comm, mul_inv_cancel₀ (zpow_ne_zero _ hx), mul_one]
      · intro i _ hIndex
        simp only [laurentStepColumn, Matrix.of_apply]
        rw [ite_eq_right fun h => hIndex (Fin.ext (by simp only; omega)), mul_zero]
      · simp
    rw [e, sub_self, SubmoduleModel.Sub.comap_zero2]
    exact le_top

variable {lam r : ℕ → ℕ} {c : ℕ} {z : ℕ → A.M.F} {x : ℕ → ℚ} {ξ : ℝ}

theorem laurent_width_scale_bound (hl : σ.CubicGrowthBound lam) (hr : ∀ J, r J ≤ c * lam J) : σ.CubicGrowthBound fun J => 2 * r J + 1 :=
  (((hl.const_mul2 c).const_mul2 2).add (UltrafilterScale.cubicGrowthBound_one σ)).mono fun J => by
    have := hr J
    omega

theorem eventually_laurentEvaluation_bounded (hr : ∀ J, r J ≤ c * lam J) (h₁ : ∀ J, 1 ≤ |x J|)
    (hx : Tendsto (fun J => lam J * Real.log |(x J : ℝ)| / σ.u J) σ.𝒰 (𝓝 ξ)) :
    ∃ C : ℝ, ∀ᶠ J in (σ.𝒰 : Filter ℕ), entriesBoundedBy (laurentEvaluation (x J) (r J)) (Real.exp (C * σ.u J)) := by
  refine ⟨c * (|ξ| + 1), ?_⟩
  filter_upwards [hx.eventually (gt_mem_nhds (lt_add_one ξ)), σ.eventually_pos_scale] with J hIndexJ hu _ i
  have hL : 0 ≤ Real.log |(x J : ℝ)| := Real.log_nonneg (by exact_mod_cast h₁ J)
  rw [div_lt_iff₀ hu] at hIndexJ
  show |((x J ^ (((i : ℕ) : ℤ) - r J) : ℚ) : ℝ)| ≤ _
  rw [abs_rat_zpow_eq_exp_log (abs_pos.1 (one_pos.trans_le (h₁ J)))]
  refine Real.exp_le_exp.2 ?_
  have hi : (((i : ℕ) : ℤ) - r J : ℝ) ≤ r J := by
    have : ((i : ℕ) : ℝ) ≤ 2 * r J := by exact_mod_cast Nat.lt_succ_iff.1 i.2
    push_cast
    linarith
  have hrc : (r J : ℝ) ≤ c * lam J := by exact_mod_cast hr J
  have hξ : ξ + 1 ≤ |ξ| + 1 := by linarith [le_abs_self ξ]
  push_cast
  calc (((i : ℕ) : ℝ) - r J) * Real.log |(x J : ℝ)| ≤ r J * Real.log |(x J : ℝ)| :=
        mul_le_mul_of_nonneg_right hi hL
    _ ≤ c * (lam J * Real.log |(x J : ℝ)|) := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right hrc hL
    _ ≤ c * ((|ξ| + 1) * σ.u J) :=
        mul_le_mul_of_nonneg_left (hIndexJ.le.trans (mul_le_mul_of_nonneg_right hξ hu.le)) c.cast_nonneg
    _ = c * (|ξ| + 1) * σ.u J := by ring

structure LaurentStageData (σ : UltrafilterScale) (lam : ℕ → ℕ) (c : ℕ) (z : ℕ → A.M.F) (r : ℕ → ℕ) (x : ℕ → ℚ) (ξ : ℝ) : Prop where
  hLamValid : σ.CubicGrowthBound lam
  fin : ∀ J, A.isFiniteBasic (z J)
  int : ∀ J, LocalModels.IsIntegerStep (z J) (r J)
  range : ∀ J, r J ≤ c * lam J
  one_le : ∀ J, 1 ≤ |x J|
  lim : Tendsto (fun J => lam J * Real.log |(x J : ℝ)| / σ.u J) σ.𝒰 (𝓝 ξ)

namespace LaurentStageData
variable (h : LaurentStageData σ lam c z r x ξ)
def laurentRepresentative : StageRepresentative A σ :=
  ⟨fun J => 2 * r J + 1, fun J => stepTensor (z J) (r J), fun J => laurentEvaluation (x J) (r J),
    fun J => generated_of_integral_steps (h.fin J) _, laurent_width_scale_bound h.hLamValid h.range, eventually_laurentEvaluation_bounded h.range h.one_le h.lim⟩

theorem shift_sub_le_laurentRepresentative (b : ℝ) {S : ℕ → A.M.Sub Unit} (hS : ∀ J, A.Generated (S J))
    (le : ∀ J, S J ≤ (z J).step (b * lam J)) : shift2 (ξ * b) (sub2 S hS) ≤ h.laurentRepresentative := by
  rw [shift_sub_le_iff_importedBelow]
  refine ⟨fun J => laurentStepColumn (x J) (r J) (b * lam J) (rationalExp (σ.u J) (ξ * b)), fun ε hε => ?_,
    .of_forall fun J => laurentStepColumn_affineCompatible (h.int J) (abs_pos.1 (one_pos.trans_le (h.one_le J))) _ _ (le J)⟩
  have lim : Tendsto (fun J => Real.log 2 / σ.u J + b * (ξ - lam J * Real.log |(x J : ℝ)| / σ.u J))
      σ.𝒰 (𝓝 0) := by
    have := ((tendsto_const_nhds (x := Real.log 2)).div_atTop σ.tendstoAtTop).add
      (((tendsto_const_nhds (x := ξ)).sub h.lim).const_mul b)
    rwa [sub_self, mul_zero, add_zero] at this
  filter_upwards [lim.eventually (gt_mem_nhds hε), σ.eventually_pos_scale] with J hIndexJ hu k i
  refine (laurentStepColumn_entriesBoundedBy (h.one_le J) _ _ (scaleFactor_pos _ _) k i).trans (Real.exp_le_exp.2 ?_)
  have hN := (abs_le.1 (abs_log_scaleFactor_sub_le hu.le (ξ * b))).2
  have e : (Real.log 2 / σ.u J + b * (ξ - lam J * Real.log |(x J : ℝ)| / σ.u J)) * σ.u J =
      Real.log 2 + b * (ξ * σ.u J - lam J * Real.log |(x J : ℝ)|) := by
    field_simp
  have key := mul_lt_mul_of_pos_right hIndexJ hu
  rw [e] at key
  linarith

theorem shift_origin_le_laurentRepresentative : shift2 (ξ * -c) o ≤ h.laurentRepresentative :=
  h.shift_sub_le_laurentRepresentative (-c) (fun _ => generated_top) fun J => by
    rw [← (h.int J).2.1]
    refine (z J).anti ?_
    have : (r J : ℝ) ≤ c * lam J := by exact_mod_cast h.range J
    linarith

theorem laurentRepresentative_boundedBelow : h.laurentRepresentative.BoundedBelowByShift := ⟨ξ * c, by rw [← mul_neg]; exact h.shift_origin_le_laurentRepresentative⟩

theorem volume_le_image_dim_log_add_cost {d : DegreeTheory A} (R : (rankStructure d σ).Real) {μ : ℝ}
    (hμ : Tendsto (fun J => (z J).mean2 * Real.log |(x J : ℝ)| / σ.u J) σ.𝒰 (𝓝 μ)) :
    R.C.toMeasuredLattice.volume3 (R.U h.laurentRepresentative) ≤ μ := by
  obtain ⟨C, C0, hC⟩ := d.degree_tower_le
  have bound : ∀ J, |C * (r J : ℝ) ^ 2 * Real.log (2 * r J)| ≤
      C * (((2 * r J + 1 : ℕ) : ℝ) * sizeLogCost (2 * r J + 1)) := fun J => by
    have l₀ : 0 ≤ Real.log (2 * (r J : ℝ)) := by exact_mod_cast Real.log_natCast_nonneg (2 * r J)
    have hm : (r J : ℝ) ≤ ((2 * r J + 1 : ℕ) : ℝ) := by
      push_cast
      linarith [(r J).cast_nonneg (α := ℝ)]
    have l₁ : Real.log (2 * (r J : ℝ)) ≤ Real.log (2 * ((2 * r J + 1 : ℕ) : ℝ)) := by
      rcases Nat.eq_zero_or_pos (r J) with e | e
      · rw [e, Nat.cast_zero, mul_zero, Real.log_zero]
        exact Real.log_nonneg (by push_cast; linarith)
      · exact Real.log_le_log (by positivity) (by linarith)
    rw [abs_of_nonneg (mul_nonneg (mul_nonneg C0 (sq_nonneg _)) l₀), mul_assoc, sizeLogCost]
    refine mul_le_mul_of_nonneg_left ?_ C0
    calc (r J : ℝ) ^ 2 * Real.log (2 * r J)
        ≤ ((2 * r J + 1 : ℕ) : ℝ) ^ 2 * Real.log (2 * ((2 * r J + 1 : ℕ) : ℝ)) := by gcongr
      _ = _ := by ring
  have lim := hμ.add ((laurent_width_scale_bound h.hLamValid h.range).tendsto_div_scale_of_sizeLogCost_bound (.of_forall bound))
  rw [add_zero] at lim
  refine le_of_tendsto_of_tendsto ((h.laurentRepresentative_boundedBelow.U R).2.2) lim ?_
  filter_upwards [σ.eventually_pos_scale] with J hu
  rw [← add_div]
  exact div_le_div_of_nonneg_right (hC _ _ _ (h.fin J) (h.int J) (h.one_le J)) hu.le
end LaurentStageData

end StageRepresentative
end AuxiliaryTheory
