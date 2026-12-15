/- Reading edition
Relates limits normalized by log uᵢ and by Jᵢ through rank depth, gives norm and distance
limits for representatives, and proves Lipschitz and continuity properties of Busemann
slopes in the model.
-/

module
public import P.Auxiliary.F.FiniteAndInfiniteStageSelection
public import P.Auxiliary.T.TotalVariationAndBoxLawLemmas

@[expose] public section

open Filter Topology
open scoped NNReal BigOperators
noncomputable section

namespace AuxiliaryTheory.EffectiveMixedShimuraModelForm

theorem Place2.withinBounds.tendsto_log_div_J {R : GrowthScale} {𝔭 : Place2} (h : 𝔭.withinBounds R) :
    Tendsto (fun i => Real.log (𝔭.u i) / R.J i) (R.U : Filter ℕ) (𝓝 (𝔭.depth R)) :=
  (GrowthScale.ExpBounded.tendsto_log_div h.2.1).1

theorem Place2.withinBounds.eventually_log_pos {R : GrowthScale} {𝔭 : Place2} (h : 𝔭.withinBounds R) : ∀ᶠ i in (R.U : Filter ℕ), 0 < Real.log (𝔭.u i) :=
  h.1.mono fun i hi => Real.log_pos (by exact_mod_cast hi)

namespace FinitePlace2
variable {R : GrowthScale} (S : FinitePlace2 R)

theorem tendsto_lam_atTop2 : Tendsto (fun i => (S.lam i : ℝ)) (R.U : Filter ℕ) atTop :=
  tendsto_natCast_atTop_atTop.comp (S.tendsto_lambda_atTop.mono_left R.hU)

theorem eventually_one_le_lam_and_J : ∀ᶠ i in (R.U : Filter ℕ), (1 : ℝ) ≤ S.lam i ∧ 1 ≤ R.J i :=
  (S.tendsto_lam_atTop2.eventually_ge_atTop 1).and (R.tendsto_scale_atTop.eventually_ge_atTop 1)

theorem tendsto_div_lam_sq_J {𝔭 : Place2} (h : 𝔭.withinBounds R) {f : ℕ → ℝ} {b : ℝ}
    (hf : Tendsto (fun i => f i / (Real.log (𝔭.u i) * (S.lam i : ℝ) ^ 2)) (R.U : Filter ℕ) (𝓝 b)) :
    Tendsto (fun i => f i / ((S.lam i : ℝ) ^ 2 * R.J i)) (R.U : Filter ℕ) (𝓝 (𝔭.depth R * b)) := by
  refine ((Place2.withinBounds.tendsto_log_div_J h).mul hf).congr' ?_
  filter_upwards [Place2.withinBounds.eventually_log_pos h, S.eventually_one_le_lam_and_J] with i hu ⟨hl, hIndexJ⟩
  have : (S.lam i : ℝ) ≠ 0 := by positivity
  field_simp

theorem tendsto_div_lam_sq_log {𝔭 : Place2} (h : 𝔭.withinBounds R) (hd : 0 < 𝔭.depth R) {f : ℕ → ℝ} {b : ℝ}
    (hf : Tendsto (fun i => f i / ((S.lam i : ℝ) ^ 2 * R.J i)) (R.U : Filter ℕ) (𝓝 b)) :
    Tendsto (fun i => f i / ((S.lam i : ℝ) ^ 2 * Real.log (𝔭.u i))) (R.U : Filter ℕ) (𝓝 (b / 𝔭.depth R)) := by
  refine (hf.div (Place2.withinBounds.tendsto_log_div_J h) hd.ne').congr' ?_
  filter_upwards [Place2.withinBounds.eventually_log_pos h, S.eventually_one_le_lam_and_J] with i hu ⟨hl, hIndexJ⟩
  have : (S.lam i : ℝ) ≠ 0 := by positivity
  simp only [Pi.div_apply]
  field_simp

variable {S}
theorem DegreeCompatible.tendsto_norm_div_lam {x : S.X} {y} (h : S.DegreeCompatible y x.1) :
    Tendsto (fun i => MetricCone.norm2 (y i) / S.lam i) (R.U : Filter ℕ) (𝓝 (norm2 x)) :=
  (FinitePlace2.DegreeCompatible.tendsto_scaled_norm h).1

theorem DegreeCompatible.tendsto_dist_div_lam {x z : S.X} {y y'} (h : S.DegreeCompatible y x.1) (h' : S.DegreeCompatible y' z.1) :
    Tendsto (fun i => dist (y i) (y' i) / S.lam i) (R.U : Filter ℕ) (𝓝 (dist x z)) :=
  FinitePlace2.DegreeCompatible.tendsto_dist_ultraproduct h h'

theorem exists_rep_integer_step {a : ℝ≥0} {x : S.X} (hx : x ∈ S.boundedStepPoints a) {c : ℕ} (hc : a ≤ c) :
    ∃ y, S.DegreeCompatible y x.1 ∧ S.ht y = S.D x ∧ ∀ i, LocalModels.IsIntegerStep (y i) (c * S.lam i) := by
  obtain ⟨y, hy, hD, hl⟩ := S.exists_integerStep_rep_ht_eq_D hx
  refine ⟨y, hy, hD, fun i => ?_⟩
  have hle : ⌈(a : ℝ) * S.lam i⌉₊ ≤ c * S.lam i := Nat.ceil_le.2 (by
    push_cast
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (Nat.cast_nonneg _))
  obtain ⟨h₁, h₂, h₃⟩ := hl i
  refine ⟨h₁, top_le_iff.1 (h₂.ge.trans ((y i).anti ?_)),
    le_bot_iff.1 (((y i).anti ?_).trans h₃.le)⟩
  · exact neg_le_neg (by exact_mod_cast hle)
  · exact_mod_cast Nat.add_le_add_right hle 1

theorem truncate_mem (a : ℝ≥0) (x : S.X) : S.truncate2 a x ∈ S.boundedStepPoints (2 * a) :=
  S.truncate_mem_boundedStepSet a x.1 x.2

namespace CATZeroModel.BoxEstimates
variable {v : S.CATZeroModel} (h : v.BoxEstimates)
include h

theorem pairing_zero_left (p : v.B) : v.busemannSlope 0 p = 0 := by
  have h₀ := h.busemann_smul_shift 0 0 p
  rwa [GramCone.zero_smul', NNReal.coe_zero, zero_mul] at h₀

theorem pairing_sub_le (x y : S.X) (p q : v.B) :
    v.busemannSlope x p - v.busemannSlope y q ≤ dist x y * dist p (v.ν 0) + norm2 y * dist p q := by
  have h₁ := h.abs_pairing_sub_le_of_volume_zero x y p (v.ν 0)
  have h₂ := h.abs_pairing_sub_le_of_volume_zero y 0 p q
  rw [h.slopeAtBase, h.slopeAtBase] at h₁
  rw [pairing_zero_left h, pairing_zero_left h] at h₂
  linarith

theorem tendsto_pairing2 {α : Type*} {l : Filter α} {x : α → S.X} {p : α → v.B} {x₀ p₀} (hx : Tendsto x l (𝓝 x₀))
    (hp : Tendsto p l (𝓝 p₀)) : Tendsto (fun a => v.busemannSlope (x a) (p a)) l (𝓝 (v.busemannSlope x₀ p₀)) := by
  have hlo : Tendsto (fun a => v.busemannSlope x₀ p₀ -
      (dist x₀ (x a) * dist p₀ (v.ν 0) + norm2 (x a) * dist p₀ (p a))) l (𝓝 (v.busemannSlope x₀ p₀)) := by
    simpa using (tendsto_const_nhds (x := v.busemannSlope x₀ p₀)).sub
      ((((tendsto_const_nhds (x := x₀)).dist hx).mul tendsto_const_nhds).add
        ((hx.dist (tendsto_const_nhds (x := (0 : S.X)))).mul ((tendsto_const_nhds (x := p₀)).dist hp)))
  have hTendsto : Tendsto (fun a => v.busemannSlope x₀ p₀ +
      (dist (x a) x₀ * dist (p a) (v.ν 0) + norm2 x₀ * dist (p a) p₀)) l (𝓝 (v.busemannSlope x₀ p₀)) := by
    simpa using (tendsto_const_nhds (x := v.busemannSlope x₀ p₀)).add
      (((hx.dist (tendsto_const_nhds (x := x₀))).mul (hp.dist (tendsto_const_nhds (x := v.ν 0)))).add
        (tendsto_const_nhds.mul (hp.dist (tendsto_const_nhds (x := p₀)))))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlo hTendsto (fun a => ?_) (fun a => ?_)
  · have := pairing_sub_le h x₀ (x a) p₀ (p a)
    dsimp only
    linarith
  · have := pairing_sub_le h (x a) x₀ (p a) p₀
    dsimp only
    linarith

theorem continuous_proj : Continuous v.ν :=
  (LipschitzWith.of_dist_le_mul fun x y => by
    rw [NNReal.coe_one, one_mul]
    exact h.dist_le3 x y).continuous

theorem tendsto_pairing_truncate (ξ : ℝ≥0) (y z : S.X) :
    Tendsto (fun a => v.busemannSlope (S.truncate2 a y) (v.ν (ξ • S.truncate2 a z))) atTop (𝓝 (v.busemannSlope y (v.ν (ξ • z)))) := by
  have hs : Continuous fun w : S.X => ξ • w :=
    (LipschitzWith.of_dist_le_mul fun a b => (GramCone.dist_smul_smul ξ a b).le).continuous
  exact tendsto_pairing2 h (S.tendsto_truncate2 y)
    (((continuous_proj h).comp hs).tendsto z |>.comp (S.tendsto_truncate2 z))
end CATZeroModel.BoxEstimates
end FinitePlace2

end AuxiliaryTheory.EffectiveMixedShimuraModelForm
