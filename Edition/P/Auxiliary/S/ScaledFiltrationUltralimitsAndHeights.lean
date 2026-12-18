/- Reading edition
Constructs ultralimits of rescaled filtrations under admissible scales, proves
convergence of pairings, degrees, distances, and renaming actions, builds Laurent
stage representatives, and evaluates centered step-height sums as limit pairings.
-/

module

public import P.Auxiliary.U.UltraproductPlacesAndRenamingIsometries
public import P.Auxiliary.A.AdjustedHeightAndLocalDefectBounds
public import P.Auxiliary.I.IntegerStepBoundedFiltrations
public import P.Auxiliary.L.LaurentEvaluationStageRepresentatives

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

theorem mass_le_one (A : ArithmeticModel) (_J : ℕ) : mass2 (A.M.Sub Unit) ≤ 1 := A.mass.le
def scaledUltralimit (lam : ℕ → ℕ) (y : ℕ → A.M.F) : Filtration2 𝔏 :=
  (𝔘.exists_filtration_ultralimit 1 (mass_le_one A)).choose fun J => (lam J : ℝ≥0)⁻¹ • y J

structure AdmissibleScale (σ : UltrafilterScale) (lam : ℕ → ℕ) : Prop where
  tendsto_atTop : Tendsto lam σ.𝒰 atTop
  le : ∃ c : ℝ, ∀ᶠ J in (σ.𝒰 : Filter ℕ), (lam J : ℝ) ^ 3 ≤ c * σ.u J

variable {lam : ℕ → ℕ} {c : ℕ} {y z : ℕ → A.M.F}
theorem AdmissibleScale.eventually_ne_zero (hl : AdmissibleScale σ lam) : ∀ᶠ J in (σ.𝒰 : Filter ℕ), lam J ≠ 0 := hl.tendsto_atTop.eventually_ne_atTop 0

private theorem scaled_ultralimit_properties (hy : A.UniformlyBounded lam c y) (hz : A.UniformlyBounded lam c z) :
    pairing2 (scaledUltralimit 𝔘 lam y) (scaledUltralimit 𝔘 lam z) = ultrafilterLimit σ.𝒰 (fun J => pairing2 ((lam J : ℝ≥0)⁻¹ • y J) ((lam J : ℝ≥0)⁻¹ • z J)) ∧
      (𝔘.exists_filtration_ultralimit 1 (mass_le_one A)).choose (fun J => (lam J : ℝ≥0)⁻¹ • y J ⊞₂ (lam J : ℝ≥0)⁻¹ • z J) =
        scaledUltralimit 𝔘 lam y ⊞₂ scaledUltralimit 𝔘 lam z ∧
      ∀ a, (scaledUltralimit 𝔘 lam y).step a = ⨅ b ∈ Set.Iio a, 𝔘.cls fun J => ((lam J : ℝ≥0)⁻¹ • y J).step b :=
  (𝔘.exists_filtration_ultralimit 1 (mass_le_one A)).choose_spec _ _ fun ε hε => ⟨c, .of_forall fun J => by
    rw [Filtration2.SupportedIn.truncate_eq_self (hy.bounded2 J), Filtration2.SupportedIn.truncate_eq_self (hz.bounded2 J), dist_self, dist_self]
    exact ⟨hε.le, hε.le⟩⟩

theorem scaled_ultralimit_step (hl : AdmissibleScale σ lam) (hy : A.UniformlyBounded lam c y) (β : ℝ) :
    (scaledUltralimit 𝔘 lam y).step β = ⨅ b ∈ Set.Iio β, 𝔘.cls fun J => (y J).step (b * lam J) := by
  rw [(scaled_ultralimit_properties 𝔘 hy hy).2.2]
  exact iInf_congr fun b => iInf_congr fun _ =>
    𝔘.class_eq_of_eventually_eq (hl.eventually_ne_zero.mono fun J hIndexJ => Filtration2.step_inv_smul hIndexJ _ _)
theorem scaled_step_le_class_of_lt (hl : AdmissibleScale σ lam) (hy : A.UniformlyBounded lam c y) {b β : ℝ} (h : b < β) :
    (scaledUltralimit 𝔘 lam y).step β ≤ 𝔘.cls fun J => (y J).step (b * lam J) :=
  (scaled_ultralimit_step 𝔘 hl hy β).le.trans (iInf₂_le b h)
theorem class_le_scaled_step (hl : AdmissibleScale σ lam) (hy : A.UniformlyBounded lam c y) (β : ℝ) :
    (𝔘.cls fun J => (y J).step (β * lam J)) ≤ (scaledUltralimit 𝔘 lam y).step β := by
  rw [scaled_ultralimit_step 𝔘 hl hy]
  exact le_iInf₂ fun _ hb => OrderHomClass.mono 𝔘.cls fun J =>
    (y J).anti (mul_le_mul_of_nonneg_right (le_of_lt hb) (lam J).cast_nonneg)
theorem scaled_ultralimit_bounded (hl : AdmissibleScale σ lam) (hy : A.UniformlyBounded lam c y) : (scaledUltralimit 𝔘 lam y).SupportedIn c where
  low a ha := by
    refine top_le_iff.1 (𝔘.class_top.ge.trans (le_trans (𝔘.class_eq_of_eventually_eq ?_).le (class_le_scaled_step 𝔘 hl hy a)))
    filter_upwards [hl.eventually_ne_zero] with J hLamNeZero
    rw [← Filtration2.step_inv_smul hLamNeZero, (hy.bounded2 J).low a ha, Pi.top_apply]
  high a ha := by
    obtain ⟨b, h₁, h₂⟩ := exists_between ha
    refine le_bot_iff.1 ((scaled_step_le_class_of_lt 𝔘 hl hy h₂).trans ((𝔘.class_eq_of_eventually_eq ?_).trans 𝔘.class_bot).le)
    filter_upwards [hl.eventually_ne_zero] with J hLamNeZero
    rw [← Filtration2.step_inv_smul hLamNeZero, (hy.bounded2 J).high b h₁, Pi.bot_apply]
theorem tendsto_scaled_inner2 (hl : AdmissibleScale σ lam) (hy : A.UniformlyBounded lam c y) (hz : A.UniformlyBounded lam c z) :
    Tendsto (fun J => pairing2 (y J) (z J) / (lam J : ℝ) ^ 2) σ.𝒰 (𝓝 (pairing2 (scaledUltralimit 𝔘 lam y) (scaledUltralimit 𝔘 lam z))) := by
  have bound : ∀ J, |pairing2 ((lam J : ℝ≥0)⁻¹ • y J) ((lam J : ℝ≥0)⁻¹ • z J)| ≤ c * c := fun J =>
    (abs_inner_le_norm_mul_norm _ _).trans (mul_le_mul ((hy.bounded2 J).norm_le_of_boundedBy c.cast_nonneg (mass_le_one A J))
      ((hz.bounded2 J).norm_le_of_boundedBy c.cast_nonneg (mass_le_one A J)) (normOf_nonneg _) c.cast_nonneg)
  rw [(scaled_ultralimit_properties 𝔘 hy hz).1]
  refine (tendsto_ultrafilterLimit_of_bounded σ.𝒰 (.of_forall bound)).congr' (hl.eventually_ne_zero.mono fun J _ => ?_)
  simp only [inner_smul_smul, NNReal.coe_inv, NNReal.coe_natCast]
  ring
private theorem scaled_ultralimit_const_scale (hl : AdmissibleScale σ lam) : (scaledUltralimit 𝔘 lam fun J => (Filtration2.const (lam J) : A.M.F)) = Filtration2.const 1 := by
  have hy := UniformlyBounded.const A lam
  ext β
  rcases le_or_gt β 1 with h | h
  · rw [Filtration2.step_const_of_le h]
    refine top_le_iff.1 (𝔘.class_top.ge.trans (le_trans (congrArg _ (funext fun J => ?_)).ge (class_le_scaled_step 𝔘 hl hy β)))
    exact Filtration2.step_const_of_le (mul_le_of_le_one_left (lam J).cast_nonneg h)
  · rw [Filtration2.step_const_of_lt h, (scaled_ultralimit_bounded 𝔘 hl hy).high β (by simpa using h)]
theorem tendsto_scaled_degree (hl : AdmissibleScale σ lam) (hy : A.UniformlyBounded lam c y) :
    Tendsto (fun J => (y J).firstMoment / lam J) σ.𝒰 (𝓝 (scaledUltralimit 𝔘 lam y).firstMoment) := by
  have lim := tendsto_scaled_inner2 𝔘 hl ((UniformlyBounded.const A lam).of_le2 (Nat.le_add_left 1 c)) (hy.of_le2 (Nat.le_add_right c 1))
  rw [scaled_ultralimit_const_scale 𝔘 hl, Filtration2.inner_const_left, one_mul] at lim
  refine lim.congr' (hl.eventually_ne_zero.mono fun J hIndexJ => ?_)
  simp only [Filtration2.inner_const_left]
  field_simp
theorem scaled_ultralimit_add (hl : AdmissibleScale σ lam) (hy : A.UniformlyBounded lam c y) (hz : A.UniformlyBounded lam c z) :
    scaledUltralimit 𝔘 lam (fun J => y J ⊞₂ z J) = scaledUltralimit 𝔘 lam y ⊞₂ scaledUltralimit 𝔘 lam z := by
  have _ := hl
  rw [← (scaled_ultralimit_properties 𝔘 hy hz).2.1, scaledUltralimit]
  simp only [smul_box]
theorem tendsto_scaled_dist_smul (hl : AdmissibleScale σ lam) (hy : A.UniformlyBounded lam c y) (hz : A.UniformlyBounded lam c z) (ξ : ℝ≥0) :
    Tendsto (fun J => dist (ξ • y J) (z J) / lam J) σ.𝒰 (𝓝 (dist (ξ • scaledUltralimit 𝔘 lam y) (scaledUltralimit 𝔘 lam z))) := by
  have expand : ∀ {L : Type} [CompleteValuedLattice L] (a b : Filtration2 L), dist (ξ • a) b ^ 2 = ξ ^ 2 * pairing2 a a + pairing2 b b - 2 * ξ * pairing2 a b :=
    fun a b => by rw [dist_sq_eq_norm_sq_sub_inner, normOf_smul, inner_smul_left2, inner_self, inner_self]; ring
  have lim := ((((tendsto_scaled_inner2 𝔘 hl hy hy).const_mul ((ξ : ℝ) ^ 2)).add (tendsto_scaled_inner2 𝔘 hl hz hz)).sub
    ((tendsto_scaled_inner2 𝔘 hl hy hz).const_mul (2 * (ξ : ℝ)))).sqrt
  rw [← expand, Real.sqrt_sq dist_nonneg] at lim
  refine lim.congr fun J => ?_
  rw [← Real.sqrt_sq (div_nonneg dist_nonneg (lam J).cast_nonneg), div_pow, expand]
  congr 1
  ring
theorem scaled_ultralimit_action_step (hl : AdmissibleScale σ lam) (hy : A.UniformlyBounded lam c y) (g : ℕ → finiteRenamingGroup CoordSlot) {γ₀ : 𝔏 → 𝔏}
    (h : ∀ S, γ₀ (𝔘.cls S) = 𝔘.cls fun J => (A.act.hom (g J)).app Unit (S J)) (β : ℝ) :
    (scaledUltralimit 𝔘 lam fun J => A.toEquivariantModel.actOn (g J) (y J)).step β = γ₀ ((scaledUltralimit 𝔘 lam y).step β) := by
  obtain ⟨γ, hγ, distBound2⟩ := 𝔘.exists_orderHom_of_val_diff_le 𝔘 (fun J => (A.act.hom (g J)).app Unit) 1 (.of_forall fun J =>
    ⟨fun _ _ => (A.act.hom (g J)).mono, fun a b _ => by simp only [FiniteRankModel.val_eq_dim, A.hActDim, one_mul, le_refl]⟩)
  obtain rfl : γ₀ = γ := funext fun S => by
    obtain ⟨S, rfl⟩ := 𝔘.surj S
    rw [h, hγ]
  have anti : Antitone fun b : Set.Iio β => 𝔘.cls fun J => (y J).step (b * lam J) := fun _ _ hb =>
    OrderHomClass.mono 𝔘.cls fun J => (y J).anti (mul_le_mul_of_nonneg_right hb (lam J).cast_nonneg)
  rw [scaled_ultralimit_step 𝔘 hl hy, scaled_ultralimit_step 𝔘 hl (hy.actOn g), iInf_subtype', iInf_subtype',
    CompleteValuedLattice.map_iInf_directed γ.mono distBound2 anti.directed_ge]
  exact iInf_congr fun b => (hγ _).symm

theorem of_integral_support_bound {r : ℕ → ℕ} (hy : ∀ J, A.isFiniteBasic (y J) ∧ LocalModels.IsIntegerStep (y J) (r J) ∧ r J ≤ c * lam J) :
    A.UniformlyBounded lam c y := fun J => ⟨(hy J).1, (hy J).2.1.of_le2 (hy J).2.2⟩
theorem tendsto_degree_mul_log_div (hl : AdmissibleScale σ lam) (hz : A.UniformlyBounded lam c z) {x : ℕ → ℚ} {ξ : ℝ≥0}
    (hx : Tendsto (fun J => lam J * Real.log |(x J : ℝ)| / σ.u J) σ.𝒰 (𝓝 ξ)) :
    Tendsto (fun J => (z J).firstMoment * Real.log |(x J : ℝ)| / σ.u J) σ.𝒰 (𝓝 (ξ • scaledUltralimit 𝔘 lam z).firstMoment) := by
  rw [Filtration2.firstMoment_smul]
  refine (hx.mul (tendsto_scaled_degree 𝔘 hl hz)).congr' (hl.eventually_ne_zero.mono fun J hIndexJ => ?_)
  field_simp

theorem exists_stage_representative_of_log (hl : AdmissibleScale σ lam) {r : ℕ → ℕ} {x : ℕ → ℚ} {ξ : ℝ≥0}
    (hz : ∀ J, A.isFiniteBasic (z J) ∧ LocalModels.IsIntegerStep (z J) (r J) ∧ r J ≤ c * lam J ∧ 1 ≤ |x J|)
    (hx : Tendsto (fun J => lam J * Real.log |(x J : ℝ)| / σ.u J) σ.𝒰 (𝓝 ξ)) :
    ∃ l : StageRepresentative A σ, l.BoundedBelowByShift ∧ R.U l = ((ultralimitPlace R 𝔘).filtrationLift (ξ • scaledUltralimit 𝔘 lam z)).pt.1 ∧
      ∀ J U, A.Generated U →
        d.restrictedVolume (l.S J) (l.t J) U = d.restrictedVolume (stepTensor (z J) (r J)) (laurentEvaluation (x J) (r J)) U := by
  have T : LaurentStageData σ lam c z r x ξ :=
    ⟨hl.le, fun J => (hz J).1, fun J => (hz J).2.1, fun J => (hz J).2.2.1, fun J => (hz J).2.2.2, hx⟩
  have hs : A.UniformlyBounded lam c z := of_integral_support_bound fun J => ⟨T.fin J, T.int J, T.range J⟩
  refine ⟨T.laurentRepresentative, T.laurentRepresentative_boundedBelow, ?_, fun _ _ _ => rfl⟩
  have mem := (T.laurentRepresentative_boundedBelow.U R).1
  have hPure := fun S => ((ultralimitPlace R 𝔘).pure S).1
  have low : ∀ b b', b' < b →
      R.C.scale2 (-(ξ * b')) ((ultralimitPlace R 𝔘).placeImage ((scaledUltralimit 𝔘 lam z).step b)) ≤ R.U T.laurentRepresentative := fun b b' hb => by
    have word := fun J => (T.fin J).2 (b' * lam J)
    refine ((Closed2.scale_le_scale_iff _ (hPure _) (hPure _)).2 ((ultralimitPlace R 𝔘).placeImage.mono (scaled_step_le_class_of_lt 𝔘 hl hs hb))).trans ?_
    rw [ultralimitPlace_lift_cls R 𝔘 _ word]
    exact (R.shift4 _ _).ge.trans (R.mono (T.shift_sub_le_laurentRepresentative b' word fun _ => le_rfl))
  have le : ((ultralimitPlace R 𝔘).filtrationLift (ξ • scaledUltralimit 𝔘 lam z)).pt.1 ≤ R.U T.laurentRepresentative := by
    refine (ultralimitPlace R 𝔘).lift_point_le ((scaled_ultralimit_bounded 𝔘 hl hs).smul ξ) mem fun β => ?_
    rcases eq_or_ne ξ 0 with rfl | hξ
    · rw [MetricCone.zero_smul2, Filtration2.zero_step]
      split_ifs with hβ
      · have := low (-c) (-c - 1) (sub_one_lt _)
        rw [(scaled_ultralimit_bounded 𝔘 hl hs).low _ le_rfl] at this
        exact (Closed2.shift_antitone (by simpa using hβ) (hPure _)).trans this
      · rw [FiltrationPlace.lift_bot, Closed2.shift_bot]
        exact bot_le
    · have pos : (0 : ℝ) < ξ := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hξ)
      refine Closed2.le_of_forall_shift mem fun ε hε => ?_
      have := low (β / ξ) ((β - ε) / ξ) (by gcongr; linarith)
      rw [mul_div_cancel₀ _ pos.ne'] at this
      rw [Filtration2.smul_step_of_ne_zero hξ, show -β = -ε + -(β - ε) by ring, Closed2.shift_add5 _ _ (hPure _)]
      exact (Closed2.scale_le_scale_iff _ (R.C.scale_mem _ _ (hPure _)) (R.mem _)).2 this
  refine (Closed2.eq_of_le_of_volume_le ((ultralimitPlace R 𝔘).filtrationLift _).pt.2 mem le ?_).symm
  exact (T.relativeVolume_le R (tendsto_degree_mul_log_div 𝔘 hl hs hx)).trans ((ultralimitPlace R 𝔘).relativeVolume_filtrationLift _).ge
theorem tendsto_normalized_height {l : StageRepresentative A σ} (h : l.BoundedBelowByShift) (U : ℕ → A.M.Sub Unit) (hU : ∀ J, A.Generated (U J)) :
    Tendsto (fun J => d.restrictedVolume (l.S J) (l.t J) (U J) / σ.u J) σ.𝒰 (𝓝 (R.C.heightAt (R.U (sub2 U hU)) (R.U l))) := by
  obtain ⟨mem, ⟨φ₀, hφ₀⟩, volume3⟩ := h.U R
  obtain ⟨pure, rk⟩ := saturated_and_tendsto_val R U hU
  obtain ⟨C, hC⟩ := l.norm
  obtain ⟨φ, h₀, h₁, h₂⟩ : ∃ φ, 0 ≤ φ ∧ φ₀ ≤ φ ∧ C ≤ φ := ⟨max 0 (max φ₀ C), by simp, by simp, by simp⟩
  have value := (Closed2.mem_and_eq_volume_diff pure mem φ).2
  rw [← Closed2.heightAt_eq_of_le pure mem (Closed2.Bounded2.mono hφ₀ h₁).2, Closed2.pow_unit, mul_comm] at value
  have lim := (volume3.sub (tendsto_rationalVolume_join_shift R h hU φ)).add (rk.mul (σ.tendsto_log_rationalExp_div φ))
  have err := (((UltrafilterScale.CubicGrowthBound.const_mul2 l.rank 2).add σ.cubicGrowthBound_one).tendsto_rank_error_div_zero).const_mul 3
  rw [mul_zero] at err
  rw [value]
  refine lim.congr_dist (squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_ err)
  filter_upwards [hC, h.eventually_map_eq_top, σ.eventually_pos_scale] with J hEntryBound top hu
  have norm : entriesBoundedBy (l.t J) (rationalExp (σ.u J) φ) := fun k i => (hEntryBound k i).trans <| by
    rw [rationalExp, ite_eq_left h₀, Rat.cast_intCast]
    exact (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right h₂ hu.le)).trans (Int.le_ceil _)
  have hBlockErr := d.restrictedHeight_block_error_le (l.word J) top (hU J) (scaleFactor_pos (σ.u J) φ) norm
  rw [Fintype.card_fin] at hBlockErr
  rw [Real.dist_eq, ← mul_div_assoc, ← mul_div_assoc, ← sub_div, ← add_div, ← sub_div, abs_div, abs_of_pos hu,
    abs_sub_comm]
  gcongr

section Sum
variable {v : FiltrationPlace 𝔏} {n : v.T.toMeasuredLattice.X} {φ : ℝ} {χ : ℕ → A.M.Sub Unit → ℝ}
  (lim : ∀ U : ℕ → A.M.Sub Unit, (∀ J, A.Generated (U J)) →
    Tendsto (fun J => χ J (U J)) σ.𝒰 (𝓝 (v.T.heightAt (v.placeImage (𝔘.cls U)) n.pt.1)))
include lim

theorem eventually_step_variation_le (hy : ∀ J, A.isFiniteBasic (y J)) (hb : v.T.Bounded2 n.pt.1 φ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ J in (σ.𝒰 : Filter ℕ), ∀ a b, a ≤ b → |χ J ((y J).step a) - χ J ((y J).step b)| ≤
      φ * (val ((y J).step a) - val ((y J).step b)) + ε := by
  have hLip2 : ∀ J, ∃ a b, a ≤ b ∧ (|χ J ((y J).step a) - χ J ((y J).step b)| ≤
      φ * (val ((y J).step a) - val ((y J).step b)) + ε → ∀ a b, a ≤ b →
        |χ J ((y J).step a) - χ J ((y J).step b)| ≤ φ * (val ((y J).step a) - val ((y J).step b)) + ε) := fun J => by
    by_contra! h
    obtain ⟨-, a, b, hab, hStrict⟩ := h 0 0 le_rfl
    exact hStrict.not_ge (h a b hab).1
  choose a b hab hLip2 using hLip2
  have left := ((lim _ fun J => (hy J).2 (a J)).sub (lim _ fun J => (hy J).2 (b J))).abs
  have right := (((𝔘.tendsto_val_cls fun J => (y J).step (a J)).sub
    (𝔘.tendsto_val_cls fun J => (y J).step (b J))).const_mul φ).add_const ε
  have lt := (v.abs_heightAt_lift_sub hb
    (OrderHomClass.mono 𝔘.cls fun J => (y J).anti (hab J))).trans_lt (lt_add_of_pos_right _ hε)
  exact (left.eventually_lt right lt).mono fun J hVarLt => hLip2 J hVarLt.le

theorem tendsto_scaled_step_integral (hl : AdmissibleScale σ lam) (hy : A.UniformlyBounded lam c y) (hφ : 0 ≤ φ) (hb : v.T.Bounded2 n.pt.1 φ)
    (h0 : v.relativeVolume n = 0) (bot : ∀ J, χ J ⊥ = 0) (top : ∀ J, χ J ⊤ = 0) :
    Tendsto (fun J => ∫ a, χ J (((lam J : ℝ≥0)⁻¹ • y J).step a)) σ.𝒰 (𝓝 (v.b (scaledUltralimit 𝔘 lam y) n)) := by
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  obtain ⟨K, hK, small⟩ := ((eventually_ge_atTop (c + 1)).and ((tendsto_const_div_atTop_nhds_zero_nat
    ((c + 1) * (2 * dist n IntegrableChain.o + 2 * φ))).eventually_lt_const (show 0 < ε / 3 by positivity))).exists
  have hK' : (c : ℝ) + 1 ≤ K := by exact_mod_cast hK
  have hKPos : (0 : ℝ) < K := lt_of_lt_of_le (by positivity) hK'
  obtain ⟨δ, hδ, hDeltaMul2⟩ : ∃ δ : ℝ, 0 < δ ∧ K * δ = c + 1 := ⟨(c + 1) / K, by positivity, by field_simp⟩
  have δ₁ : δ ≤ 1 := le_of_mul_le_mul_left (by rw [hDeltaMul2, mul_one]; exact hK') hKPos
  rw [← hDeltaMul2, mul_assoc, mul_div_cancel_left₀ _ hKPos.ne'] at small
  have hStepFamily := v.pairing_riemann_sum (scaled_ultralimit_bounded 𝔘 hl hy) hδ hφ h0 hb
    (C := fun i => 𝔘.cls fun J => (y J).step (i * δ * lam J))
    (fun i => scaled_step_le_class_of_lt 𝔘 hl hy (by push_cast; linarith)) (fun i => class_le_scaled_step 𝔘 hl hy _) (K := K) (by linarith)
  have hSumTendsto := (tendsto_finsetSum (Finset.Ioc (-(K : ℤ)) K) fun i _ =>
    lim _ fun J => (hy J).1.2 (i * δ * lam J)).const_mul δ
  have hη : 0 < ε / 3 / (2 * (c + 1)) := by positivity
  filter_upwards [Metric.tendsto_nhds.1 hSumTendsto (ε / 3) (by positivity), hl.eventually_ne_zero,
    eventually_step_variation_le 𝔘 lim (fun J => (hy J).1.smul (lam J : ℝ≥0)⁻¹) hb hη] with J h₁ ne hStepVar
  have h₂ := (hy.bounded2 J).integral_step_sub_sum_bound ((hy J).1.smul _).1 hδ hφ (χ J) (bot J) (top J) hStepVar (K := K)
    (by linarith)
  have e : δ * (2 * K * (ε / 3 / (2 * (c + 1)))) = ε / 3 := by rw [← hDeltaMul2]; field_simp
  have m : mass2 (A.M.Sub Unit) = 1 := A.mass
  simp only [Filtration2.step_inv_smul ne _ (_ * δ), m, mul_add δ, e] at h₂
  rw [Real.dist_eq, abs_lt] at h₁ ⊢
  rw [abs_le] at h₂ hStepFamily
  constructor <;> linarith [h₁.1, h₁.2, h₂.1, h₂.2, hStepFamily.1, hStepFamily.2]
end Sum

theorem tendsto_weighted_step_sum_zero (hl : AdmissibleScale σ lam) {r : ℕ → ℕ} (hr : ∀ J, r J ≤ c * lam J) {a : ℕ → ℝ}
    (ha : Tendsto (fun J => a J / σ.u J) σ.𝒰 (𝓝 0)) : Tendsto (fun J =>
      (∑ i ∈ Finset.Ioc (-(r J : ℤ)) (r J), FiniteRankModel.relativeDimension ((y J).step i) * a J) / (lam J * σ.u J)) σ.𝒰 (𝓝 0) := by
  have lim := ha.abs.const_mul (2 * c : ℝ)
  rw [abs_zero, mul_zero] at lim
  refine squeeze_zero_norm' ?_ lim
  filter_upwards [hl.eventually_ne_zero] with J hLamNeZero
  have pos : (0 : ℝ) < lam J := by positivity
  have bound : ∑ i ∈ Finset.Ioc (-(r J : ℤ)) (r J), FiniteRankModel.relativeDimension ((y J).step i) ≤ 2 * c * lam J := by
    refine (Finset.sum_le_card_nsmul _ _ 1 fun i _ => (CompleteValuedLattice.val_le_total _).trans (mass_le_one A J)).trans ?_
    have := hr J
    rw [nsmul_eq_mul, mul_one, Int.card_Ioc, mul_assoc]
    exact_mod_cast (by omega : ((r J : ℤ) - -(r J : ℤ)).toNat ≤ 2 * (c * lam J))
  rw [← Finset.sum_mul, mul_div_mul_comm, Real.norm_eq_abs, abs_mul, abs_of_nonneg
    (div_nonneg (Finset.sum_nonneg fun i _ => FiniteRankModel.dim_nonneg _) pos.le)]
  exact mul_le_mul_of_nonneg_right ((div_le_iff₀ pos).2 bound) (abs_nonneg _)

theorem tendsto_centered_height_sum (hl : AdmissibleScale σ lam) {l : StageRepresentative A σ} (h : l.BoundedBelowByShift) {r : ℕ → ℕ}
    (hy : ∀ J, A.isFiniteBasic (y J) ∧ LocalModels.IsIntegerStep (y J) (r J) ∧ r J ≤ c * lam J) (n : R.C.X)
    (hn : n.pt.1 = R.C.scale2 (R.C.toMeasuredLattice.relativeVolume (R.U l)) (R.U l)) {a : ℕ → ℝ}
    (ha : Tendsto (fun J => a J / σ.u J) σ.𝒰 (𝓝 (R.C.toMeasuredLattice.relativeVolume (R.U l)))) :
    Tendsto (fun J => (∑ i ∈ Finset.Ioc (-(r J : ℤ)) (r J), (d.restrictedVolume (l.S J) (l.t J) ((y J).step i) -
      FiniteRankModel.relativeDimension ((y J).step i) * a J)) / (lam J * σ.u J)) σ.𝒰 (𝓝 ((ultralimitPlace R 𝔘).b (scaledUltralimit 𝔘 lam y) n)) := by
  obtain ⟨mem, ⟨φ, hφ⟩, volume3⟩ := h.U R
  let χ : ℕ → A.M.Sub Unit → ℝ := fun J U =>
    (d.restrictedVolume (l.S J) (l.t J) U - FiniteRankModel.relativeDimension U * d.rationalVolume (l.S J) (l.t J)) / σ.u J
  have bot : ∀ J, χ J ⊥ = 0 := fun J => by simp [χ, d.restrictedHeight_bot (l.word J), FiniteRankModel.dim_bot]
  have top : ∀ J, χ J ⊤ = 0 := fun J => by simp [χ, d.restrictedHeight_top, show FiniteRankModel.relativeDimension (⊤ : A.M.Sub Unit) = 1 from A.mass]
  have lim : ∀ U : ℕ → A.M.Sub Unit, (∀ J, A.Generated (U J)) →
      Tendsto (fun J => χ J (U J)) σ.𝒰 (𝓝 (R.C.heightAt ((ultralimitPlace R 𝔘).placeImage (𝔘.cls U)) n.pt.1)) := fun U hU => by
    obtain ⟨pure, rk⟩ := saturated_and_tendsto_val R U hU
    rw [ultralimitPlace_lift_cls R 𝔘 U hU, hn, ← neg_neg (R.C.toMeasuredLattice.relativeVolume _), Closed2.heightAt_shift pure mem, neg_mul, mul_comm]
    exact ((tendsto_normalized_height R h U hU).sub (rk.mul volume3)).congr fun J => by simp only [χ]; ring
  have hb : R.C.Bounded2 n.pt.1 (|φ| + |R.C.toMeasuredLattice.relativeVolume (R.U l)|) :=
    hn ▸ (Closed2.Bounded2.mono hφ (le_abs_self φ)).scale2 (R.mem l) _
  have h0 : (ultralimitPlace R 𝔘).relativeVolume n = 0 := by
    change R.C.toMeasuredLattice.relativeVolume n.pt.1 = 0
    rw [hn, Closed2.volume_shift _ mem]
    simp
  have main := tendsto_scaled_step_integral 𝔘 (v := ultralimitPlace R 𝔘) lim hl (of_integral_support_bound hy) (by positivity) hb h0 bot top
  have diff : Tendsto (fun J => (d.rationalVolume (l.S J) (l.t J) - a J) / σ.u J) σ.𝒰 (𝓝 0) := by
    simpa only [sub_div, sub_self] using volume3.sub ha
  have sum := main.add (tendsto_weighted_step_sum_zero (y := y) hl (fun J => (hy J).2.2) diff)
  rw [add_zero] at sum
  refine sum.congr' (hl.eventually_ne_zero.mono fun J hLamNeZero => ?_)
  simp only [Filtration2.step_inv_smul hLamNeZero]
  rw [Measure.integral_comp_mul_right (fun a => χ J ((y J).step a)), (hy J).2.1.integral_eq_sum _ (bot J) (top J),
    abs_of_nonneg (by positivity), smul_eq_mul, ← Finset.sum_div, ← div_eq_inv_mul, div_div, mul_comm (σ.u J),
    ← add_div, ← Finset.sum_add_distrib]
  exact congrArg (· / _) (Finset.sum_congr rfl fun i _ => by ring)

theorem tendsto_volume_centered_height_sum (hl : AdmissibleScale σ lam) {l : StageRepresentative A σ} (h : l.BoundedBelowByShift) {r : ℕ → ℕ}
    (hy : ∀ J, A.isFiniteBasic (y J) ∧ LocalModels.IsIntegerStep (y J) (r J) ∧ r J ≤ c * lam J) (n : R.C.X)
    (hn : n.pt.1 = R.C.scale2 (R.C.toMeasuredLattice.relativeVolume (R.U l)) (R.U l)) :
    Tendsto (fun J => (∑ i ∈ Finset.Ioc (-(r J : ℤ)) (r J), (d.restrictedVolume (l.S J) (l.t J) ((y J).step i) -
      FiniteRankModel.relativeDimension ((y J).step i) * (R.C.toMeasuredLattice.relativeVolume (R.U l) * σ.u J))) / (lam J * σ.u J)) σ.𝒰
      (𝓝 ((ultralimitPlace R 𝔘).b (scaledUltralimit 𝔘 lam y) n)) :=
  tendsto_centered_height_sum R 𝔘 hl h hy n hn <| tendsto_const_nhds.congr' <|
    σ.eventually_pos_scale.mono fun _ hu => (mul_div_cancel_right₀ _ hu.ne').symm

end StageRepresentative
end AuxiliaryTheory
