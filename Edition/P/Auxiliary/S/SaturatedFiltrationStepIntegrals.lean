/- Reading edition
Develops the lattice of saturated families with meets, step integrals along saturated
filtrations, their linearity and limit properties, an intersection pairing, and monotone
rank-scaling maps relating that pairing to Gram pairings over projective points.
-/

module
public import P.Auxiliary.S.SaturatedFiltrationInvariants
public import P.Auxiliary.F.FiltrationIntegralLimits

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
open MetricCone CompleteCATZeroSpace
namespace LocalModels
variable {K : Type} [Field K] {M : FiniteRankModel.{0} K}

namespace SaturatedFamily
theorem le_const_top (𝔟 : SaturatedFamily M) : 𝔟 ≤ const ⊤ := le_iff_pointwise.2 fun e => by rw [const_top_apply]; exact le_top
theorem const_bot_le (𝔟 : SaturatedFamily M) : const ⊥ ≤ 𝔟 := le_iff_pointwise.2 fun e => by rw [const_bot_apply]; exact bot_le
theorem inter_le_left (𝔟 otherFamily4 : SaturatedFamily M) : 𝔟.inf2 otherFamily4 ≤ 𝔟 := le_iff_pointwise.2 fun _ => inf_le_left
theorem inter_le_right (𝔟 otherFamily4 : SaturatedFamily M) : 𝔟.inf2 otherFamily4 ≤ otherFamily4 := le_iff_pointwise.2 fun _ => inf_le_right
theorem inter_eq_left2 {𝔟 otherFamily4 : SaturatedFamily M} (h : 𝔟 ≤ otherFamily4) : 𝔟.inf2 otherFamily4 = 𝔟 :=
  le_antisymm (inter_le_left _ _) (le_iff_pointwise.2 fun e => le_inf le_rfl (le_iff_pointwise.1 h e))
theorem inter_eq_right2 {𝔟 otherFamily4 : SaturatedFamily M} (h : otherFamily4 ≤ 𝔟) : 𝔟.inf2 otherFamily4 = otherFamily4 :=
  le_antisymm (inter_le_right _ _) (le_iff_pointwise.2 fun e => le_inf (le_iff_pointwise.1 h e) le_rfl)
theorem rank_const_bot : (const (⊥ : M.Sub Unit)).growthRate = 0 := by rw [growthRate_const, FiniteRankModel.dim_bot]
end SaturatedFamily

namespace SaturatedFiltration
variable (c c' : SaturatedFiltration M)

def ratio_scalar_descends (χ : SaturatedFamily M → ℝ) : ℝ := ∫ a, (χ (c.step a) - if a ≤ 0 then χ (SaturatedFamily.const ⊤) else 0)

private theorem exists_step_eq_const_top_and_bot :
    (∃ a₀, ∀ a ≤ a₀, c.step a = SaturatedFamily.const ⊤) ∧ ∃ a₁, ∀ a ≥ a₁, c.step a = SaturatedFamily.const ⊥ := by
  obtain ⟨⟨a₀, h⟩, a₁, h'⟩ := And.intro c.low c.high
  exact ⟨⟨a₀, fun a ha => le_antisymm (SaturatedFamily.le_const_top _) (h ▸ c.anti ha)⟩,
    a₁, fun a ha => le_antisymm (h' ▸ c.anti ha) (SaturatedFamily.const_bot_le _)⟩

theorem integrable_step_sub_baseline {χ : SaturatedFamily M → ℝ} (h₀ : χ (SaturatedFamily.const ⊥) = 0) :
    Integrable fun a => χ (c.step a) - if a ≤ 0 then χ (SaturatedFamily.const ⊤) else 0 := by
  obtain ⟨⟨lo, hlo⟩, hi, hhi⟩ := c.exists_step_eq_const_top_and_bot
  exact integrable_comp_of_eventually_const c.anti c.fin hlo hhi χ h₀

theorem stepIntegral_congr {χ χ' : SaturatedFamily M → ℝ} (h : ∀ a, χ (c.step a) = χ' (c.step a)) : c.ratio_scalar_descends χ = c.ratio_scalar_descends χ' := by
  obtain ⟨a₀, h₀⟩ := c.low
  have ht : χ (SaturatedFamily.const ⊤) = χ' (SaturatedFamily.const ⊤) := by rw [← h₀]; exact h a₀
  simp only [ratio_scalar_descends, h, ht]

theorem stepIntegral_eq_zero {χ : SaturatedFamily M → ℝ} (h : ∀ 𝔟, χ 𝔟 = 0) : c.ratio_scalar_descends χ = 0 := by simp [ratio_scalar_descends, h]

theorem stepIntegral_mono {χ χ' : SaturatedFamily M → ℝ} (h₀ : χ (SaturatedFamily.const ⊥) = 0) (h₀' : χ' (SaturatedFamily.const ⊥) = 0)
    (top : χ (SaturatedFamily.const ⊤) = χ' (SaturatedFamily.const ⊤)) (h : ∀ a, χ (c.step a) ≤ χ' (c.step a)) :
    c.ratio_scalar_descends χ ≤ c.ratio_scalar_descends χ' :=
  integral_mono (c.integrable_step_sub_baseline h₀) (c.integrable_step_sub_baseline h₀') fun a => by
    rw [top]
    exact sub_le_sub_right (h a) _

theorem mul_linear (r : ℝ) (χ : SaturatedFamily M → ℝ) : r * c.ratio_scalar_descends χ = c.ratio_scalar_descends fun 𝔟 => r * χ 𝔟 := by
  simp only [ratio_scalar_descends, ← integral_const_mul, mul_sub, mul_ite, mul_zero]

private theorem pairing_finset_sum {ι : Type*} (s : Finset ι) {χ : ι → SaturatedFamily M → ℝ}
    (h₀ : ∀ i, χ i (SaturatedFamily.const ⊥) = 0) : c.ratio_scalar_descends (fun 𝔟 => ∑ i ∈ s, χ i 𝔟) = ∑ i ∈ s, c.ratio_scalar_descends (χ i) := by
  simp only [ratio_scalar_descends]
  rw [← integral_finsetSum s fun i _ => c.integrable_step_sub_baseline (h₀ i)]
  congr 1; funext a
  split_ifs <;> simp [Finset.sum_sub_distrib]

open Classical in
theorem stepIntegral_eq_sum_indicators {χ : SaturatedFamily M → ℝ} (h₀ : χ (SaturatedFamily.const ⊥) = 0) :
    c.ratio_scalar_descends χ = ∑ S ∈ c.fin.toFinset, χ S * c.ratio_scalar_descends fun 𝔟 => if 𝔟 = S then 1 else 0 := by
  have z : ∀ S, (fun S 𝔟 => χ S * if 𝔟 = S then (1 : ℝ) else 0) S (SaturatedFamily.const ⊥) = 0 := fun S => by
    by_cases hS : SaturatedFamily.const ⊥ = S
    · simp [← hS, h₀]
    · simp [hS]
  simp only [c.mul_linear]
  rw [← c.pairing_finset_sum _ z]
  exact c.stepIntegral_congr fun a => by simp [mul_ite, Finset.sum_ite_eq]

theorem tendsto_stepIntegral {ι : Type*} {l : Filter ι} {χ : ι → SaturatedFamily M → ℝ} {χ₀ : SaturatedFamily M → ℝ}
    (h₀ : ∀ i, χ i (SaturatedFamily.const ⊥) = 0) (h₀' : χ₀ (SaturatedFamily.const ⊥) = 0)
    (lim : ∀ a, Tendsto (fun i => χ i (c.step a)) l (𝓝 (χ₀ (c.step a)))) :
    Tendsto (fun i => c.ratio_scalar_descends (χ i)) l (𝓝 (c.ratio_scalar_descends χ₀)) := by
  rw [c.stepIntegral_eq_sum_indicators h₀']
  refine (tendsto_finsetSum _ fun S hS => ?_).congr fun i => (c.stepIntegral_eq_sum_indicators (h₀ i)).symm
  obtain ⟨a, rfl⟩ := c.fin.mem_toFinset.1 hS
  exact (lim a).mul_const _

theorem pairing_eq_stepIntegral {g : Matrix (Fin 2) (Fin 2) K} {z : M.F} (top : (SaturatedFamily.const ⊤).localPairing g z = z.mean2) :
    c.localPairing g z = c.ratio_scalar_descends (·.localPairing g z) := by
  rw [show c.localPairing g z = ∫ a, ((c.step a).localPairing g z - if a < 0 then z.mean2 else 0) from rfl]
  simp only [ratio_scalar_descends, top]
  refine integral_congr_ae ?_
  filter_upwards [(Set.countable_singleton (0 : ℝ)).ae_notMem volume] with a ha
  rcases lt_or_gt_of_ne (Set.mem_singleton_iff.not.1 ha) with h | h <;> simp [h, h.le, h.not_gt, h.not_ge]

def intersectionPairing : ℝ := c.ratio_scalar_descends fun 𝔟 => c'.ratio_scalar_descends fun otherFamily4 => (𝔟.inf2 otherFamily4).growthRate
end SaturatedFiltration

structure RankScalingMap {L : Type*} [CompleteValuedLattice L] (f : SaturatedFamily M → L) (q : ℝ) : Prop where
  mono : Monotone f
  top : f (SaturatedFamily.const ⊤) = ⊤
  val_eq : ∀ 𝔟, val (f 𝔟) = q * 𝔟.growthRate

theorem evaluation_bound_of_ne_zero {p : K × K} (hp : p ≠ 0) : RankScalingMap (fun 𝔟 : SaturatedFamily M => 𝔟.eval2 p) 1 where
  mono _ _ h := SaturatedFamily.eval_mono h p
  top := SaturatedFamily.eval_const2 ⊤ p
  val_eq 𝔟 := (𝔟.dim_eval_eq_growthRate hp).trans (one_mul _).symm

theorem matrix_action_bound_of_det_ne_zero {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (q : ℕ) :
    RankScalingMap (fun 𝔟 : SaturatedFamily M => 𝔟.jets g q) q where
  mono _ _ h := SaturatedFamily.jets_mono h g q
  top := by rw [SaturatedFamily.jet_const ⊤ hg, sigmaTensor_top]
  val_eq 𝔟 := 𝔟.val_jet hg q

namespace RankScalingMap
variable {L : Type*} [CompleteValuedLattice L] {f : SaturatedFamily M → L} {q : ℝ} (h : RankScalingMap f q) {c c' : SaturatedFiltration M} {x y : Filtration2 L}
include h

theorem scaled_inter_rank_le_val_inf (𝔟 otherFamily4 : SaturatedFamily M) : q * (𝔟.inf2 otherFamily4).growthRate ≤ val (f 𝔟 ⊓ f otherFamily4) := by
  rw [← h.val_eq]
  exact ValuedLattice.val_mono (le_inf (h.mono (SaturatedFamily.inter_le_left _ _)) (h.mono (SaturatedFamily.inter_le_right _ _)))
theorem scaled_inter_rank_eq_of_le {𝔟 otherFamily4 : SaturatedFamily M} (le : 𝔟 ≤ otherFamily4) :
    q * (𝔟.inf2 otherFamily4).growthRate = val (f 𝔟 ⊓ f otherFamily4) := by
  rw [SaturatedFamily.inter_eq_left2 le, inf_eq_left.2 (h.mono le), h.val_eq]
theorem scaled_inter_rank_eq_of_ge {𝔟 otherFamily4 : SaturatedFamily M} (le : otherFamily4 ≤ 𝔟) :
    q * (𝔟.inf2 otherFamily4).growthRate = val (f 𝔟 ⊓ f otherFamily4) := by
  rw [SaturatedFamily.inter_eq_right2 le, inf_eq_right.2 (h.mono le), h.val_eq]
theorem map_const_bot : f (SaturatedFamily.const ⊥) = ⊥ :=
  CompleteValuedLattice.eq_bot_of_val_nonpos (le_of_eq (by rw [h.val_eq, SaturatedFamily.rank_const_bot, mul_zero]))
theorem val_inf_map_bot_left (S : L) : val (f (SaturatedFamily.const ⊥) ⊓ S) = 0 := by rw [h.map_const_bot, bot_inf_eq, CompleteValuedLattice.val_bot]
theorem val_inf_map_bot_right (S : L) : val (S ⊓ f (SaturatedFamily.const ⊥)) = 0 := by rw [h.map_const_bot, inf_bot_eq, CompleteValuedLattice.val_bot]

theorem inner_eq_stepIntegral (hx : ∀ a, x.step a = f (c.step a)) (y : Filtration2 L) :
    pairing2 x y = c.ratio_scalar_descends fun 𝔟 => pairing2 (Filtration2.indicator2 (f 𝔟)) y := by
  rw [Filtration2.inner_eq_integral_centered_step]
  simp only [SaturatedFiltration.ratio_scalar_descends, hx, h.top, Filtration2.inner_indicator_top]

theorem inner_eq_double_stepIntegral (hx : ∀ a, x.step a = f (c.step a)) (hy : ∀ a, y.step a = f (c'.step a)) :
    pairing2 x y = c.ratio_scalar_descends fun 𝔟 => c'.ratio_scalar_descends fun otherFamily4 => val (f 𝔟 ⊓ f otherFamily4) := by
  rw [h.inner_eq_stepIntegral hx]
  congr 1; funext 𝔟
  rw [Filtration2.inner_indicator_eq_integral]
  simp only [SaturatedFiltration.ratio_scalar_descends, hy, h.top, inf_top_eq]

theorem scaled_intersectionPairing_le_inner (hx : ∀ a, x.step a = f (c.step a)) (hy : ∀ a, y.step a = f (c'.step a)) :
    q * c.intersectionPairing c' ≤ pairing2 x y := by
  rw [h.inner_eq_double_stepIntegral hx hy, SaturatedFiltration.intersectionPairing]
  simp only [c.mul_linear, c'.mul_linear]
  refine c.stepIntegral_mono (c'.stepIntegral_eq_zero fun _ => ?_) (c'.stepIntegral_eq_zero fun _ => h.val_inf_map_bot_left _)
    (c'.stepIntegral_congr fun _ => h.scaled_inter_rank_eq_of_ge (SaturatedFamily.le_const_top _)) fun a => ?_
  · rw [SaturatedFamily.inter_eq_left2 (SaturatedFamily.const_bot_le _), SaturatedFamily.rank_const_bot, mul_zero]
  refine c'.stepIntegral_mono ?_ (h.val_inf_map_bot_right _) (h.scaled_inter_rank_eq_of_le (SaturatedFamily.le_const_top _)) fun _ => h.scaled_inter_rank_le_val_inf _ _
  rw [SaturatedFamily.inter_eq_right2 (SaturatedFamily.const_bot_le _), SaturatedFamily.rank_const_bot, mul_zero]

theorem scaled_self_pairing_eq_norm_sq (hx : ∀ a, x.step a = f (c.step a)) : q * c.intersectionPairing c = norm2 x ^ 2 := by
  rw [← inner_self, h.inner_eq_double_stepIntegral hx hx, SaturatedFiltration.intersectionPairing]
  simp only [c.mul_linear]
  refine c.stepIntegral_congr fun a => c.stepIntegral_congr fun b => ?_
  rcases le_total a b with hab | hab
  · exact h.scaled_inter_rank_eq_of_ge (c.anti hab)
  · exact h.scaled_inter_rank_eq_of_le (c.anti hab)
end RankScalingMap

theorem SaturatedFiltration.tendsto_inner_eval_cofinite [Infinite K] (c c' : SaturatedFiltration M) :
    Tendsto (fun s : OnePoint K => pairing2 (c.eval2 (point2 s)) (c'.eval2 (point2 s))) cofinite (𝓝 (c.intersectionPairing c')) := by
  have e : ∀ s : OnePoint K, pairing2 (c.eval2 (point2 s)) (c'.eval2 (point2 s)) =
      c.ratio_scalar_descends fun 𝔟 => c'.ratio_scalar_descends fun otherFamily4 => FiniteRankModel.size2 (M := M) (𝔟.eval2 (point2 s) ⊓ otherFamily4.eval2 (point2 s)) := fun s =>
    (evaluation_bound_of_ne_zero (pointToModel_ne_zero s)).inner_eq_double_stepIntegral (fun _ => rfl) (fun _ => rfl)
  simp only [e, SaturatedFiltration.intersectionPairing]
  refine c.tendsto_stepIntegral (fun s => c'.stepIntegral_eq_zero fun _ => ?_) (c'.stepIntegral_eq_zero fun _ => ?_) fun a => ?_
  · rw [SaturatedFamily.eval_const2, bot_inf_eq, FiniteRankModel.dim_bot]
  · rw [SaturatedFamily.inter_eq_left2 (SaturatedFamily.const_bot_le _), SaturatedFamily.rank_const_bot]
  refine c'.tendsto_stepIntegral (fun s => ?_) ?_ fun b => SaturatedFamily.tendsto_val_inf_apply (c.deg a) (c'.deg b)
  · rw [SaturatedFamily.eval_const2, inf_bot_eq, FiniteRankModel.dim_bot]
  · rw [SaturatedFamily.inter_eq_right2 (SaturatedFamily.const_bot_le _), SaturatedFamily.rank_const_bot]

theorem tendsto_affine_of_onePoint {F : K × K → ℝ} {r : ℝ}
    (h : Tendsto (fun s : OnePoint K => F (point2 s)) cofinite (𝓝 r)) :
    Tendsto (fun s : K => F (s, 1)) cofinite (𝓝 r) :=
  h.comp OnePoint.coe_injective.tendsto_cofinite

theorem SaturatedFiltration.genericInner_eq_intersectionPairing [Infinite K] (c c' : SaturatedFiltration M) : c.genericInner c' = c.intersectionPairing c' :=
  (tendsto_affine_of_onePoint (F := fun p => pairing2 (c.eval2 p) (c'.eval2 p)) (c.tendsto_inner_eval_cofinite c')).limUnder_eq

end LocalModels
end AuxiliaryTheory
