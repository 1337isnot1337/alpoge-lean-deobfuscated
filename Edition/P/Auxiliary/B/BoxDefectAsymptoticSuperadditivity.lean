/- Reading edition
Combines restricted volume sums with box degree defect bounds to show approximate
superadditivity of limiting pairings for sums of uniformly bounded filtration sequences
along admissible scales.
-/

module

public import P.Auxiliary.R.RescaledUltralimitOfFiltrations

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
open MetricCone CompleteCATZeroSpace
namespace StageRepresentative
open ArithmeticModel
variable {A : ArithmeticModel} {σ : UltrafilterScale} {d : DegreeTheory A} (R : (rankStructure d σ).Real)
  {𝔏 : Type} [CompleteValuedLattice 𝔏] (𝔘 : CompleteValuedLattice.UltraLimit σ.𝒰 (fun _ => A.M.Sub Unit) 𝔏)
  {lam : ℕ → ℕ} {c : ℕ} {y z : ℕ → A.M.F}

theorem tendsto_laurentVolumeCorrection (hl : AdmissibleScale σ lam) {r' r : ℕ → ℕ} {x : ℕ → ℚ} {ξ : ℝ≥0}
    (h : ∀ J, A.isFiniteBasic (y J) ∧ A.isFiniteBasic (z J) ∧ LocalModels.IsIntegerStep (y J) (r' J) ∧ LocalModels.IsIntegerStep (z J) (r J) ∧
      r' J ≤ c * lam J ∧ r J ≤ c * lam J ∧ 1 ≤ |x J|)
    (hx : Tendsto (fun J => lam J * Real.log |(x J : ℝ)| / σ.u J) σ.𝒰 (𝓝 ξ)) :
    Tendsto (fun J => d.laurentVolumeCorrection (y J) (z J) (r' J) (r J) (x J) / (lam J * σ.u J)) σ.𝒰
      (𝓝 ((stageFactor R 𝔘).b (weightLevelSet 𝔘 lam y) ((stageFactor R 𝔘).nu2 (ξ • weightLevelSet 𝔘 lam z)))) := by
  have hz : A.UniformlyBounded lam c z := of_integral_support_bound fun J => ⟨(h J).2.1, (h J).2.2.2.1, (h J).2.2.2.2.2.1⟩
  obtain ⟨l, hf, hU, hb⟩ := exists_stage_representative_of_log R 𝔘 hl
    (fun J => ⟨(h J).2.1, (h J).2.2.2.1, (h J).2.2.2.2.2.1, (h J).2.2.2.2.2.2⟩) hx
  have hWitness : R.C.toMeasuredLattice.volume3 (R.U l) = (ξ • weightLevelSet 𝔘 lam z).mean2 := by
    rw [hU]
    exact (stageFactor R 𝔘).height_map2 _
  have hn : ((stageFactor R 𝔘).nu2 (ξ • weightLevelSet 𝔘 lam z)).pt.1 =
      R.C.scale2 (R.C.toMeasuredLattice.volume3 (R.U l)) (R.U l) := by
    rw [hWitness, hU]
    exact (stageFactor R 𝔘).center_pt _
  refine (tendsto_centered_height_sum R 𝔘 hl hf
    (fun J => ⟨(h J).1, (h J).2.2.1, (h J).2.2.2.2.1⟩) _ hn
    (hWitness ▸ tendsto_degree_mul_log_div 𝔘 hl hz hx)).congr fun J => ?_
  rw [DegreeTheory.laurentVolumeCorrection]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by rw [hb J _ ((h J).1.2 i)]
theorem restrictedVolume_sum_superadditive {ι : Type} [Fintype ι] {S₀ : A.M.Sub ι} {t : Matrix Unit ι ℚ} (h₀ : A.Generated S₀)
    (ht : (S₀.map t : A.M.Sub Unit) = ⊤) {y z : A.M.F} {r : ℕ} (hr : 1 ≤ r) (compatibility_of_successive_data : A.isFiniteBasic y)
    (hFixedPair : A.isFiniteBasic z)
    (hy : LocalModels.IsIntegerStep y r) (hz : LocalModels.IsIntegerStep z r) :
    ∑ i ∈ Finset.Ioc (-(r : ℤ)) r, d.restrictedVolume S₀ t (y.step i) +
          ∑ i ∈ Finset.Ioc (-(r : ℤ)) r, d.restrictedVolume S₀ t (z.step i) -
        d.boxDegreeDefect y z - 24 * sizeLogCost r * (4 * Fintype.card ι) ≤
      ∑ i ∈ Finset.Ioc (-((r + r : ℕ) : ℤ)) (r + r : ℕ), d.restrictedVolume S₀ t ((y ⊞₂ z).step i) := by
  have key := d.grid_box_weighted_degree_le one_pos (by exact_mod_cast hr) compatibility_of_successive_data hFixedPair (grid_bounded_one_iff_integer_step.2 hy)
    (grid_bounded_one_iff_integer_step.2 hz)
    (fun U => d.restrictedVolume S₀ t U + d.deg U) (by simp [d.restrictedHeight_bot h₀, d.deg_bot]) (fun ℓ => Real.log ℓ) 1
    (fun ℓ => by rw [one_mul, abs_of_nonneg (Real.log_natCast_nonneg _)]) (4 * Fintype.card ι)
    (by positivity) fun S S' hS hS' => d.restrictedHeight_deg_sup_inf_bound h₀ ht hS hS'
  have e : (2 * (r : ℤ)) = ((r + r : ℕ) : ℤ) := by push_cast; ring
  simp only [div_one, Nat.floor_natCast, mul_one, one_mul, e, Finset.sum_add_distrib] at key
  simp only [DegreeTheory.boxDegreeDefect, DegreeTheory.D, sizeLogCost, hy.integral_eq_sum (fun U => d.deg U) d.deg_bot d.deg_top,
    hz.integral_eq_sum (fun U => d.deg U) d.deg_bot d.deg_top,
    (hy.box3 hz).integral_eq_sum (fun U => d.deg U) d.deg_bot d.deg_top]
  linarith
theorem stageFactor_add_lower_bound (hl : AdmissibleScale σ lam) (hc : 1 ≤ c) (hy : A.UniformlyBounded lam c y) (hz : A.UniformlyBounded lam c z)
    {κ : ℝ}
    (h : ∀ᶠ J in (σ.𝒰 : Filter ℕ), d.boxDegreeDefect (y J) (z J) ≤ κ * (lam J * σ.u J))
    {n : R.C.X} (hn : n ∈ points2 R) (h0 : R.C.toMeasuredLattice.volume3 n.pt.1 = 0) :
    (stageFactor R 𝔘).b (weightLevelSet 𝔘 lam y) n + (stageFactor R 𝔘).b (weightLevelSet 𝔘 lam z) n - κ ≤
      (stageFactor R 𝔘).b (weightLevelSet 𝔘 lam y ⊞₂ weightLevelSet 𝔘 lam z) n := by
  obtain ⟨l, hf, hnl⟩ := hn
  have hWitness : R.C.toMeasuredLattice.volume3 (R.U l) = 0 := hnl ▸ h0
  have hPointFstEqTensorPow : n.pt.1 = R.C.scale2 (R.C.toMeasuredLattice.volume3 (R.U l)) (R.U l) := by
    rw [hWitness, Closed2.shift_zero (R.mem l)]
    exact hnl
  have L := fun {w : ℕ → A.M.F} {k : ℕ} (hw : A.UniformlyBounded lam k w) => tendsto_volume_centered_height_sum R 𝔘 hl hf
    (r := fun J => k * lam J) (fun J => ⟨(hw J).1, (hw J).2, le_rfl⟩) n hPointFstEqTensorPow
  have hUltra2 := L (hy.box hz)
  rw [scaled_ultralimit_add 𝔘 hl hy hz] at hUltra2
  have hm : Tendsto (fun J => 24 * sizeLogCost (c * lam J) * (4 * (l.m J : ℝ)) / (lam J * σ.u J)) σ.𝒰
      (𝓝 0) := by
    refine (((UltrafilterScale.CubicGrowthBound.const_mul2 hl.le c).add l.rank).tendsto_div_scale_of_sizeLogCost_bound (C := 96) ?_).congr'
      (.of_forall fun J => div_div _ _ _)
    filter_upwards [hl.ne_zero_of_ne_zero] with J hIndexJ
    have := mul_le_mul (sizeLogCost_mono (Nat.le_add_right (c * lam J) (l.m J)))
      (Nat.cast_le.2 (Nat.le_add_left (l.m J) (c * lam J))) (Nat.cast_nonneg _) (sizeLogCost_nonneg _)
    have h1 : (1 : ℝ) ≤ lam J := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hIndexJ
    have g := sizeLogCost_nonneg (c * lam J)
    have hMulMultiplicityNonneg := mul_nonneg g (Nat.cast_nonneg (α := ℝ) (l.m J))
    rw [abs_of_nonneg (by positivity), div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left h1 (hMulMultiplicityNonneg.trans this)]
  refine le_of_tendsto_of_tendsto
    (by simpa only [hWitness, zero_mul, mul_zero, sub_zero] using
      (((L hy).add (L hz)).sub_const κ).sub hm)
    (by simpa only [hWitness, zero_mul, mul_zero, sub_zero] using hUltra2) ?_
  filter_upwards [h, hf.eventually_map_eq_top, hl.ne_zero_of_ne_zero, σ.eventually_pos_scale] with J hIndexJ top ne hu
  have box := restrictedVolume_sum_superadditive (d := d) (l.word J) top
    (Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) ne))
    (hy J).1 (hz J).1 (hy J).2 (hz J).2
  rw [Fintype.card_fin, ← add_mul] at box
  have pos : 0 < (lam J : ℝ) * σ.u J := mul_pos (by exact_mod_cast Nat.pos_of_ne_zero ne) hu
  rw [le_div_iff₀ pos, sub_mul, sub_mul, add_mul, div_mul_cancel₀ _ pos.ne',
    div_mul_cancel₀ _ pos.ne', div_mul_cancel₀ _ pos.ne']
  linarith
theorem stageFactor_add_lower_bound_of_mem (hl : AdmissibleScale σ lam) (hy : A.UniformlyBounded lam c y) (hz : A.UniformlyBounded lam c z) {κ : ℝ}
    (h : ∀ᶠ J in (σ.𝒰 : Filter ℕ), d.boxDegreeDefect (y J) (z J) ≤ κ * (lam J * σ.u J))
    (n) (hn : n ∈ (stageFactor R 𝔘).B) (h0 : (stageFactor R 𝔘).volume3 n = 0) :
    (stageFactor R 𝔘).b (weightLevelSet 𝔘 lam y) n + (stageFactor R 𝔘).b (weightLevelSet 𝔘 lam z) n - κ ≤
      (stageFactor R 𝔘).b (weightLevelSet 𝔘 lam y ⊞₂ weightLevelSet 𝔘 lam z) n := by
  have hBContinuousWithin : ∀ w : Filtration2 𝔏, ContinuousWithinAt (fun n => (stageFactor R 𝔘).b w n)
      {x ∈ points2 R | R.C.toMeasuredLattice.volume3 x.pt.1 = 0} n := fun w =>
    ((LipschitzOnWith.of_dist_le' (s := {x | (stageFactor R 𝔘).volume3 x = 0}) fun a ha a' ha' => by
      simpa only [(stageFactor R 𝔘).busemann_smul_shift, NNReal.coe_zero, zero_mul, sub_zero, Real.dist_eq] using
        ((stageFactor R 𝔘).center_properties w (((0 : ℝ≥0) • w).translate2 0)).2.2.2.2 a a' ha ha').continuousOn
      n h0).mono fun x hx => hx.2
  exact ContinuousWithinAt.closure_le (mem_closure_zero_degree_points R hn h0)
    (((hBContinuousWithin _).add (hBContinuousWithin _)).sub continuousWithinAt_const) (hBContinuousWithin _) fun p hp =>
      stageFactor_add_lower_bound R 𝔘 hl (Nat.le_add_left 1 c) (hy.of_le2 c.le_succ) (hz.of_le2 c.le_succ) h hp.1
        hp.2
end StageRepresentative
end AuxiliaryTheory
