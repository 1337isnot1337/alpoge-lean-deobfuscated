/- Reading edition
Computes Laurent volume correction limits on admissible scales. Uniform bounds
and an eventual boxDegreeDefect bound give b(u) + b(v) − κ ≤ b(u ⊞₂ v) at
zero-volume points of the ultralimit place by passing to the closure.
-/

module

public import P.Auxiliary.S.ScaledFiltrationUltralimitsAndHeights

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
      (𝓝 ((ultralimitPlace R 𝔘).b (scaledUltralimit 𝔘 lam y) ((ultralimitPlace R 𝔘).centeredLift (ξ • scaledUltralimit 𝔘 lam z)))) := by
  obtain ⟨l, hlBounded, hU, hb⟩ := exists_stage_representative_of_log (d := d) R 𝔘 hl (c := c)
    (fun J => ⟨(h J).2.1, (h J).2.2.2.1, (h J).2.2.2.2.2⟩) hx
  have volume3 : R.C.toMeasuredLattice.relativeVolume (R.U l) = (ξ • scaledUltralimit 𝔘 lam z).firstMoment := hU ▸ (ultralimitPlace R 𝔘).relativeVolume_filtrationLift _
  have hz : A.UniformlyBounded lam c z := of_integral_support_bound fun J => ⟨(h J).2.1, (h J).2.2.2.1, (h J).2.2.2.2.2.1⟩
  refine (tendsto_centered_height_sum R 𝔘 hl hlBounded (c := c) (fun J => ⟨(h J).1, (h J).2.2.1, (h J).2.2.2.2.1⟩) _
    (by rw [volume3, hU]; exact (ultralimitPlace R 𝔘).centeredLift_point _) (volume3 ▸ tendsto_degree_mul_log_div 𝔘 hl hz hx)).congr fun J => ?_
  simp only [hb J _ ((h J).1.2 _), DegreeTheory.laurentVolumeCorrection]

theorem restrictedVolume_sum_superadditive {ι : Type} [Fintype ι] {S₀ : A.M.Sub ι} {t : Matrix Unit ι ℚ} (h₀ : A.Generated S₀)
    (ht : (S₀.map t : A.M.Sub Unit) = ⊤) {y z : A.M.F} {r : ℕ} (hr : 1 ≤ r) (hyBasic : A.isFiniteBasic y) (hzBasic : A.isFiniteBasic z)
    (hy : LocalModels.IsIntegerStep y r) (hz : LocalModels.IsIntegerStep z r) :
    ∑ i ∈ Finset.Ioc (-(r : ℤ)) r, d.restrictedVolume S₀ t (y.step i) + ∑ i ∈ Finset.Ioc (-(r : ℤ)) r, d.restrictedVolume S₀ t (z.step i) -
        d.boxDegreeDefect y z - 24 * sizeLogCost r * (4 * Fintype.card ι) ≤
      ∑ i ∈ Finset.Ioc (-((r + r : ℕ) : ℤ)) (r + r : ℕ), d.restrictedVolume S₀ t ((y ⊞₂ z).step i) := by
  have merge := d.grid_box_weighted_degree_le one_pos (Nat.one_le_cast.2 hr) hyBasic hzBasic (grid_bounded_one_iff_integer_step.2 hy) (grid_bounded_one_iff_integer_step.2 hz)
    (fun U => d.restrictedVolume S₀ t U + d.deg U) (by rw [d.restrictedHeight_bot h₀, d.deg_bot, add_zero]) (fun ℓ => Real.log ℓ) 1
    (fun ℓ => by rw [one_mul, abs_of_nonneg (Real.log_natCast_nonneg _)]) (4 * Fintype.card ι) (by positivity)
    fun _ _ => d.restrictedHeight_deg_sup_inf_bound h₀ ht
  have D : ∀ {w : A.M.F} {r : ℕ}, LocalModels.IsIntegerStep w r → d.D w = -∑ i ∈ Finset.Ioc (-(r : ℤ)) r, d.deg (w.step i) :=
    fun hw => by rw [DegreeTheory.D, hw.integral_eq_sum _ d.deg_bot d.deg_top]
  simp only [div_one, Nat.floor_natCast, one_mul, mul_one, Finset.sum_add_distrib] at merge
  rw [DegreeTheory.boxDegreeDefect, D hy, D hz, D (hy.box3 hz), sizeLogCost, Nat.cast_add, ← two_mul]
  linarith

theorem ultralimitPlace_b_box_lower_bound (hl : AdmissibleScale σ lam) (hc : 1 ≤ c) (hy : A.UniformlyBounded lam c y) (hz : A.UniformlyBounded lam c z) {κ : ℝ}
    (h : ∀ᶠ J in (σ.𝒰 : Filter ℕ), d.boxDegreeDefect (y J) (z J) ≤ κ * (lam J * σ.u J))
    {n : R.C.X} (hn : n ∈ points2 R) (h0 : R.C.toMeasuredLattice.relativeVolume n.pt.1 = 0) :
    (ultralimitPlace R 𝔘).b (scaledUltralimit 𝔘 lam y) n + (ultralimitPlace R 𝔘).b (scaledUltralimit 𝔘 lam z) n - κ ≤
      (ultralimitPlace R 𝔘).b (scaledUltralimit 𝔘 lam y ⊞₂ scaledUltralimit 𝔘 lam z) n := by
  obtain ⟨l, hlBounded, hU⟩ := hn
  rw [hU] at h0
  have lim : ∀ {c : ℕ} {w : ℕ → A.M.F} {r : ℕ → ℕ}, (∀ J, r J = c * lam J) → A.UniformlyBounded lam c w → Tendsto (fun J =>
      (∑ i ∈ Finset.Ioc (-(r J : ℤ)) (r J), d.restrictedVolume (l.S J) (l.t J) ((w J).step i)) / (lam J * σ.u J)) σ.𝒰
      (𝓝 ((ultralimitPlace R 𝔘).b (scaledUltralimit 𝔘 lam w) n)) := fun hr hw => by
    simpa only [h0, zero_mul, mul_zero, sub_zero] using tendsto_volume_centered_height_sum R 𝔘 hl hlBounded
      (fun J => ⟨(hw J).1, hr J ▸ (hw J).2, (hr J).le⟩) n (by rw [h0, Closed2.shift_zero (R.mem l), hU])
  have err : Tendsto (fun J => 96 * c * (l.m J * Real.log (2 * (c * lam J : ℕ))) / σ.u J) σ.𝒰 (𝓝 0) := by
    refine (UltrafilterScale.CubicGrowthBound.add l.rank (UltrafilterScale.CubicGrowthBound.const_mul2 hl.le c)).tendsto_div_scale_of_sizeLogCost_bound (C := 96 * c) ?_
    filter_upwards [hl.eventually_ne_zero] with J hLamNeZero
    have one : (1 : ℝ) ≤ (c * lam J : ℕ) := Nat.one_le_cast.2 (Nat.mul_pos hc (Nat.pos_of_ne_zero hLamNeZero))
    have m₀ : (0 : ℝ) ≤ l.m J := Nat.cast_nonneg _
    have log : 0 ≤ Real.log (2 * (c * lam J : ℕ)) := Real.log_nonneg (by linarith)
    rw [abs_of_nonneg (by positivity), sizeLogCost, Nat.cast_add, ← one_mul (Real.log _)]
    gcongr <;> linarith
  have left := (((lim (fun _ => rfl) hy).add (lim (fun _ => rfl) hz)).sub_const κ).sub err
  rw [sub_zero] at left
  rw [← scaled_ultralimit_add 𝔘 hl hy hz]
  refine le_of_tendsto_of_tendsto left (lim (r := fun J => c * lam J + c * lam J) (fun _ => (add_mul ..).symm)
    (hy.box hz)) ?_
  filter_upwards [h, hl.eventually_ne_zero, hlBounded.eventually_map_eq_top, σ.eventually_pos_scale] with J hκ hLamNeZero top hu
  have pos : (0 : ℝ) < lam J := by positivity
  have step := restrictedVolume_sum_superadditive (d := d) (l.word J) top (Nat.mul_pos hc (Nat.pos_of_ne_zero hLamNeZero)) (hy J).1 (hz J).1
    (hy J).2 (hz J).2
  have e : 96 * c * (l.m J * Real.log (2 * (c * lam J : ℕ))) / σ.u J =
      24 * sizeLogCost (c * lam J) * (4 * Fintype.card (Fin (l.m J))) / (lam J * σ.u J) := by
    rw [sizeLogCost, Fintype.card_fin, Nat.cast_mul]
    field_simp
    ring
  rw [e, ← mul_div_cancel_right₀ κ (mul_pos pos hu).ne', ← add_div, ← sub_div, ← sub_div]
  gcongr
  linarith

theorem ultralimitPlace_b_box_lower_bound_of_mem (hl : AdmissibleScale σ lam) (hy : A.UniformlyBounded lam c y) (hz : A.UniformlyBounded lam c z) {κ : ℝ}
    (h : ∀ᶠ J in (σ.𝒰 : Filter ℕ), d.boxDegreeDefect (y J) (z J) ≤ κ * (lam J * σ.u J))
    (n) (hn : n ∈ (ultralimitPlace R 𝔘).B) (h0 : (ultralimitPlace R 𝔘).relativeVolume n = 0) :
    (ultralimitPlace R 𝔘).b (scaledUltralimit 𝔘 lam y) n + (ultralimitPlace R 𝔘).b (scaledUltralimit 𝔘 lam z) n - κ ≤
      (ultralimitPlace R 𝔘).b (scaledUltralimit 𝔘 lam y ⊞₂ scaledUltralimit 𝔘 lam z) n := by
  obtain ⟨a, ha, lim⟩ := mem_closure_iff_seq_limit.1 (mem_closure_zero_degree_points R hn h0)
  have cont : ∀ w, Tendsto (fun i => (ultralimitPlace R 𝔘).b w (a i)) atTop (𝓝 ((ultralimitPlace R 𝔘).b w n)) := fun w => by
    have hTendstoScaled := (tendsto_iff_dist_tendsto_zero.1 lim).const_mul (2 * norm2 w)
    rw [mul_zero] at hTendstoScaled
    exact tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg)
      (fun i => (ultralimitPlace R 𝔘).abs_pairing_sub_le_norm w (ha i).2 h0) hTendstoScaled)
  exact le_of_tendsto_of_tendsto' (((cont _).add (cont _)).sub_const κ) (cont _) fun i => ultralimitPlace_b_box_lower_bound R 𝔘 hl
    (Nat.le_add_left 1 c) (hy.of_le2 (Nat.le_add_right c 1)) (hz.of_le2 (Nat.le_add_right c 1)) h (ha i).1 (ha i).2

end StageRepresentative
end AuxiliaryTheory
