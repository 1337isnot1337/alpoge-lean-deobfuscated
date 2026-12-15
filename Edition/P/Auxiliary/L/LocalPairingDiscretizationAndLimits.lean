/- Reading edition
Expresses local pairings as averages over shifted integer discretizations and proves
convergence of truncated pairings and normalized jet integrals.
-/

module
public import P.Auxiliary.J.JetPairingTranslationAndScaling

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
open MetricCone CompleteCATZeroSpace
namespace LocalModels
variable {K : Type} [Field K] {M : FiniteRankModel.{0} K}

abbrev shiftDiscretize (z : M.F) (θ : ℝ) : M.F := (z.translate2 θ).discretize 1 0 one_pos

theorem shiftDiscretize_step (z : M.F) (θ a : ℝ) : (shiftDiscretize z θ).step a = z.step (⌈a⌉ - θ) := by
  simp [shiftDiscretize]

theorem truncate_discretize_isIntegerStep (z : M.F) (θ : ℝ) (n : ℕ) : IsIntegerStep ((shiftDiscretize z θ).truncate2 n) n := by
  refine ⟨fun a => ?_, ?_, ?_⟩ <;> simp only [Filtration2.step_truncate, shiftDiscretize_step, Int.ceil_intCast, NNReal.coe_natCast]
  · have e : ∀ k : ℤ, (a ≤ k) = (((⌈a⌉ : ℤ) : ℝ) ≤ k) := fun k => by rw [Int.cast_le, Int.ceil_le]
    simp only [← Int.cast_natCast (R := ℝ) n, ← Int.cast_neg, e]
  · simp
  · split_ifs <;> first | rfl | linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]

theorem truncate_step_mono {z z' : M.F} (h : ∀ a, z.step a ≤ z'.step a) (A : ℝ≥0) (a : ℝ) :
    (z.truncate2 A).step a ≤ (z'.truncate2 A).step a := by
  simp only [Filtration2.step_truncate]
  split_ifs <;> simp [h a]

theorem norm_truncate_discretize_le (z : M.F) {θ : ℝ} (hθ : θ ∈ Set.Ioc (0 : ℝ) 1) (n : ℕ) :
    norm2 ((shiftDiscretize z θ).truncate2 n) ≤ √M.mass2 + (norm2 z + √M.mass2) := by
  have h₁ : dist ((shiftDiscretize z θ).truncate2 n) 0 ≤ dist (shiftDiscretize z θ) 0 := by
    have := (Filtration2.lipschitz_truncate (L := M.Sub Unit) n).dist_le_mul (shiftDiscretize z θ) 0
    rwa [(Filtration2.zero_bounded.mono (n : ℝ≥0).coe_nonneg).truncate_eq_self, NNReal.coe_one, one_mul] at this
  have h₂ : dist (shiftDiscretize z θ) (z.translate2 θ) ≤ 1 * √M.mass2 := (dist_comm _ _).trans_le (Filtration2.dist_discretize_le one_pos _)
  have h₃ : dist (z.translate2 θ) z ≤ θ * √M.mass2 :=
    Filtration2.dist_le_of_le_translate hθ.1.le le_rfl fun a => z.anti (by linarith [hθ.1])
  show dist _ 0 ≤ √M.mass2 + (dist z 0 + √M.mass2)
  linarith [mul_le_of_le_one_left (Real.sqrt_nonneg M.mass2) hθ.2, dist_triangle (shiftDiscretize z θ) (z.translate2 θ) 0,
    dist_triangle (z.translate2 θ) z 0]

namespace SaturatedFamily
variable (𝔟 : SaturatedFamily M) {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0)
include hg

theorem localPairing_eq_truncated_of_integer {z : M.F} {R : ℕ} (hz : IsIntegerStep z R) : 𝔟.localPairing g z = 𝔟.truncatedLocalPairing g z R := by
  rw [𝔟.localPairing_eq_integral_of_bounded hg (supported_in_of_is_integer_step hz), truncatedLocalPairing, intervalIntegral.integral_congr_ae
    (g := fun _ => FiniteRankModel.size2 (M := M) (𝔟.jets g (2 * R) ⊓ jetStepSpace z R) - R * 𝔟.growthRate) (.of_forall fun a ha => ?_)]
  · simp
  rw [Set.uIoc_of_le (by linarith)] at ha
  have key : ∀ i : Fin (2 * R), z.step (a - (i : ℕ)) = z.step (R - (i : ℕ)) := fun i => by
    have c : ⌈a - ((i : ℕ) : ℝ)⌉ = (R : ℤ) - (i : ℕ) := by
      rw [Int.ceil_eq_iff]; push_cast; constructor <;> linarith [ha.1, ha.2]
    rw [hz.1, c]; push_cast; rfl
  simp only [jetProfile, jetIntersectionDim, jetStepSpace, key]

theorem localPairing_mono {z z' : M.F} (h : ∀ a, z.step a ≤ z'.step a) : 𝔟.localPairing g z ≤ 𝔟.localPairing g z' :=
  le_of_tendsto_of_tendsto' (𝔟.tendsto_jetPairing_div hg z) (𝔟.tendsto_jetPairing_div hg z') fun q =>
    div_le_div_of_nonneg_right (𝔟.jetEnergy_mono h q) q.cast_nonneg

theorem localPairing_zero : 𝔟.localPairing g 0 = 0 :=
  tendsto_nhds_unique (𝔟.tendsto_jetPairing_div hg 0) (by simp [SaturatedFamily.jetPairing_zero])

theorem tendsto_localPairing_truncate (z : M.F) : Tendsto (fun n : ℕ => 𝔟.localPairing g (z.truncate2 n)) atTop (𝓝 (𝔟.localPairing g z)) := by
  refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun n => ?_)
    (by simpa only [mul_zero] using (Filtration2.tendsto_dist_truncate z).const_mul √𝔟.growthRate))
  rw [Real.dist_eq, dist_comm z]
  exact 𝔟.localPairing_sub_le hg _ _

theorem localPairing_truncate_eq_average (z : M.F) (n : ℕ) :
    𝔟.localPairing g (z.truncate2 n) = ∫ θ in (0 : ℝ)..1, 𝔟.localPairing g ((shiftDiscretize z θ).truncate2 n) := by
  have hw : (z.truncate2 n).SupportedIn ((n : ℕ) : ℝ) := NNReal.coe_natCast n ▸ Filtration2.truncate_supportedIn z n
  have hIntegralEq : (∫ θ in (0 : ℝ)..1, (𝔟.jetProfile g (2 * n) (z.truncate2 n) (n - θ) - n * 𝔟.growthRate)) =
      ∫ a in (n - 1 : ℝ)..n, (𝔟.jetProfile g (2 * n) (z.truncate2 n) a - n * 𝔟.growthRate) := by
    simpa only [sub_zero] using
      intervalIntegral.integral_comp_sub_left (a := 0) (b := 1)
        (fun a => 𝔟.jetProfile g (2 * n) (z.truncate2 n) a - n * 𝔟.growthRate) (n : ℝ)
  rw [𝔟.localPairing_eq_integral_of_bounded hg hw, ← hIntegralEq]
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [compl_mem_ae_iff.2 (measure_singleton (1 : ℝ))] with θ h₁ hθ
  rw [Set.uIoc_of_le zero_le_one] at hθ
  obtain ⟨hθ₀, hθ₁⟩ := hθ
  have hThetaLtOne : θ < 1 := lt_of_le_of_ne hθ₁ h₁
  have key : ∀ i : Fin (2 * n),
      (z.truncate2 n).step (n - θ - (i : ℕ)) = ((shiftDiscretize z θ).truncate2 n).step (n - (i : ℕ)) := fun i => by
      have hi : ((i : ℕ) : ℝ) + 1 ≤ 2 * n := by exact_mod_cast i.2
      have hi₀ : (0 : ℝ) ≤ (i : ℕ) := Nat.cast_nonneg _
      have c : ⌈(n : ℝ) - ((i : ℕ) : ℝ)⌉ = (n : ℤ) - (i : ℕ) := by
        rw [Int.ceil_eq_iff]; push_cast; constructor <;> linarith
      simp only [Filtration2.step_truncate, shiftDiscretize_step, NNReal.coe_natCast, c]
      split_ifs <;> first | (exfalso; linarith) | (push_cast; congr 1; ring)
  rw [𝔟.localPairing_eq_truncated_of_integer hg (truncate_discretize_isIntegerStep z θ n), truncatedLocalPairing]
  simp only [jetProfile, jetIntersectionDim, jetStepSpace, key]

theorem localPairing_eq_discretized_average (z : M.F) : 𝔟.localPairing g z = ∫ θ in (0 : ℝ)..1, 𝔟.localPairing g (shiftDiscretize z θ) := by
  refine tendsto_nhds_unique (𝔟.tendsto_localPairing_truncate hg z)
    ((tendsto_congr fun n => (𝔟.localPairing_truncate_eq_average hg z n).symm).1 ?_)
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (fun _ => √𝔟.growthRate * (√M.mass2 + (norm2 z + √M.mass2))) (.of_forall fun n => ?_)
    (.of_forall fun n => .of_forall fun θ hθ => ?_) intervalIntegrable_const
    (.of_forall fun θ _ => 𝔟.tendsto_localPairing_truncate hg _)
  · refine (Monotone.measurable fun θ θ' h =>
      𝔟.localPairing_mono hg (truncate_step_mono (fun a => ?_) n)).aestronglyMeasurable
    rw [shiftDiscretize_step, shiftDiscretize_step]
    exact z.anti (by linarith)
  · rw [Set.uIoc_of_le zero_le_one] at hθ
    have := 𝔟.localPairing_sub_le hg ((shiftDiscretize z θ).truncate2 n) 0
    rw [𝔟.localPairing_zero hg, sub_zero, ← Real.norm_eq_abs] at this
    exact this.trans (mul_le_mul_of_nonneg_left (norm_truncate_discretize_le z hθ n) (Real.sqrt_nonneg _))

theorem localPairing_eq_genericFiber_gram {z : M.F} (h₀ : ∀ a ≤ 0, z.step a = ⊤) (h₁ : ∀ a > 1, z.step a = ⊥) :
    𝔟.localPairing g z = pairing2 (Filtration2.indicator2 (𝔟.eval2 (kernelVector g))) z := by
  have hz : z.SupportedIn ((1 : ℕ) : ℝ) :=
    ⟨fun a ha => h₀ a (by push_cast at ha; linarith), fun a ha => h₁ a (by exact_mod_cast ha)⟩
  have supp : Function.support (fun a => val (𝔟.eval2 (kernelVector g) ⊓ z.step a) -
      if a ≤ 0 then val (𝔟.eval2 (kernelVector g)) else 0) ⊆ Set.Ioc 0 1 := Function.support_subset_iff'.2 fun a hn => by
    rw [Set.mem_Ioc, not_and_or, not_lt, not_le] at hn
    rcases hn with h | h
    · rw [h₀ a h, inf_top_eq, ite_eq_left h, sub_self]
    · rw [h₁ a h, inf_bot_eq, CompleteValuedLattice.val_bot, ite_eq_right (by linarith), sub_zero]
  rw [𝔟.localPairing_eq_integral_of_bounded hg hz, Filtration2.inner_indicator_eq_integral, ← intervalIntegral.integral_eq_integral_of_support_subset supp]
  simp only [Nat.cast_one, sub_self, one_mul]
  refine intervalIntegral.integral_congr_ae (.of_forall fun a ha => ?_)
  rw [Set.uIoc_of_le zero_le_one] at ha
  show 𝔟.jetIntersectionDim g (1 + 1) _ - _ = _
  rw [𝔟.jet_intersection_dim_succ_of_top hg (q := 1) (by simp only [Nat.cast_one]; exact h₀ _ (by linarith [ha.2])),
    𝔟.jet_intersection_dim_one hg, ite_eq_right (by linarith [ha.1]), FiniteRankModel.val_eq_dim]
  simp

end SaturatedFamily

theorem SaturatedFiltration.jetPairing_eq_integral (c : SaturatedFiltration M) {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (z : M.F) (q : ℕ) :
    Integrable (fun a => (c.step a).jetPairing g z q - if a ≤ 0 then z.mean2 * q else 0) ∧
    pairing2 (shiftedJetFiltration z q) (c.jets g hg q) - pairing2 (shiftedJetFiltration (0 : M.F) q) (c.jets g hg q) =
      ∫ a, ((c.step a).jetPairing g z q - if a ≤ 0 then z.mean2 * q else 0) := by
  have hm : (shiftedJetFiltration z q).mean2 - (shiftedJetFiltration (0 : M.F) q).mean2 = z.mean2 * q := by
    have := SaturatedFamily.jetEnergy_const hg ⊤ z q
    rwa [SaturatedFamily.jetPairing, SaturatedFamily.jet_const _ hg, sigmaTensor_top, inner_comm _ (Filtration2.indicator2 ⊤), inner_comm _ (Filtration2.indicator2 ⊤), Filtration2.inner_indicator_top,
      Filtration2.inner_indicator_top, Filtration2.inner_indicator_top] at this
  have e : ∀ a, (c.step a).jetPairing g z q - (if a ≤ 0 then z.mean2 * q else 0) =
      (pairing2 (Filtration2.indicator2 ((c.jets g hg q).step a)) (shiftedJetFiltration z q) - if a ≤ 0 then (shiftedJetFiltration z q).mean2 else 0) -
      (pairing2 (Filtration2.indicator2 ((c.jets g hg q).step a)) (shiftedJetFiltration (0 : M.F) q) - if a ≤ 0 then (shiftedJetFiltration (0 : M.F) q).mean2 else 0) :=
    fun a => by
      rw [SaturatedFamily.jetPairing, SaturatedFiltration.jets, IsFiltration.toFiltration_step, inner_comm (shiftedJetFiltration z q), inner_comm (shiftedJetFiltration (0 : M.F) q)]
      split_ifs <;> linarith
  have i₁ := Filtration2.integrable_centered_inner_step (c.jets g hg q) (shiftedJetFiltration z q)
  have i₂ := Filtration2.integrable_centered_inner_step (c.jets g hg q) (shiftedJetFiltration (0 : M.F) q)
  simp only [e]
  refine ⟨i₁.sub i₂, ?_⟩
  rw [integral_sub i₁ i₂, ← Filtration2.inner_eq_integral_centered_step, ← Filtration2.inner_eq_integral_centered_step, inner_comm (shiftedJetFiltration z q),
    inner_comm (shiftedJetFiltration (0 : M.F) q)]

theorem SaturatedFiltration.tendsto_normalized_jet_integral (c : SaturatedFiltration M) {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (z : M.F) :
    Tendsto (fun q : ℕ => ∫ a, ((c.step a).jetPairing g z q - if a ≤ 0 then z.mean2 * q else 0) / q) atTop
      (𝓝 (c.localPairing g z)) := by
  obtain ⟨⟨lo, hlo⟩, hi, hhi⟩ := And.intro c.low c.high
  obtain ⟨R, hR, top, bot⟩ : ∃ R : ℝ, 0 < R ∧ (∀ a ≤ -R, c.step a = SaturatedFamily.const ⊤) ∧
      ∀ a ≥ R, c.step a = SaturatedFamily.const ⊥ := ⟨|lo| + |hi| + 1, by positivity,
    fun a ha => le_antisymm (SaturatedFamily.le_iff_pointwise.2 fun e => by rw [SaturatedFamily.const_top_apply]; exact le_top)
      (by rw [← hlo]; exact c.anti (by linarith [neg_abs_le lo, abs_nonneg hi])),
    fun a ha => le_antisymm (by rw [← hhi]; exact c.anti (by linarith [le_abs_self hi, abs_nonneg lo]))
      (SaturatedFamily.le_iff_pointwise.2 fun e => by rw [SaturatedFamily.const_bot_apply]; exact bot_le)⟩
  have out : ∀ (q : ℕ) a, a ∉ Set.Icc (-R) R →
      (c.step a).jetPairing g z q - (if a ≤ 0 then z.mean2 * q else 0) = 0 := fun q a ha => by
    rw [Set.mem_Icc, not_and_or, not_le, not_le] at ha
    rcases ha with ha | ha
    · rw [top a ha.le, SaturatedFamily.jetEnergy_const hg, Filtration2.inner_indicator_top, ite_eq_left (by linarith), sub_self]
    · rw [bot a ha.le, SaturatedFamily.jetEnergy_const hg, Filtration2.indicator_bot, gram_zero_left4, zero_mul, ite_eq_right (by linarith),
        sub_self]
  have hStepRatioBound : ∀ (q : ℕ) a, |(c.step a).jetPairing g z q / q| ≤ √M.mass2 * norm2 z := fun q a => by
    have := (c.step a).normalized_jetPairing_sub_le hg z 0 q
    rw [SaturatedFamily.jetPairing_zero, zero_div, sub_zero] at this
    exact this.trans (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (c.step a).growthRate_le_mass) dist_nonneg)
  have lim : c.localPairing g z = ∫ a, ((c.step a).localPairing g z - if a ≤ 0 then z.mean2 else 0) := by
    refine integral_congr_ae ?_
    filter_upwards [compl_mem_ae_iff.2 (measure_singleton (0 : ℝ))] with a ha
    rcases lt_or_gt_of_ne ha with h | h <;> simp [h, h.le, h.not_ge]
  rw [lim]
  refine tendsto_integral_of_dominated_convergence
    ((Set.Icc (-R) R).indicator fun _ => √M.mass2 * norm2 z + |z.mean2|)
    (fun q => ((c.jetPairing_eq_integral hg z q).1.div_const _).aestronglyMeasurable)
    ((integrableOn_const measure_Icc_lt_top.ne).integrable_indicator measurableSet_Icc)
    (fun q => .of_forall fun a => ?_) (.of_forall fun a => ?_)
  · by_cases ha : a ∈ Set.Icc (-R) R
    · rw [Set.indicator_of_mem ha, Real.norm_eq_abs, sub_div]
      refine (abs_sub _ _).trans (add_le_add (hStepRatioBound q a) ?_)
      split_ifs <;> rcases eq_or_ne (q : ℝ) 0 with h | h <;> simp [h]
    · rw [Set.indicator_of_notMem ha, out q a ha, zero_div, norm_zero]
  · refine (((c.step a).tendsto_jetPairing_div hg z).sub_const (if a ≤ 0 then z.mean2 else 0)).congr'
      ((eventually_ne_atTop 0).mono fun q hq => ?_)
    dsimp only
    split_ifs <;> simp [sub_div, hq]

end LocalModels
end AuxiliaryTheory
