/- Reading edition
Develops vanishing criteria and joint second moment estimates for filtrations, then
constructs a common measurable flat representing finitely many compatible opposite pairs.
-/

module

public import P.Auxiliary.O.OppositeFiltrationsInCommonLpSpaces
public import P.Auxiliary.F.FiltrationInnerProductLayerCake

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory

theorem integral_mul_eq_zero_of_upper_rect {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} {f : Ω → ℝ}
    {G : Ω → ℝ × ℝ} (hf : Measurable f) (int : Integrable f ν) (hG : Measurable G)
    (h : ∀ a b, ∫ ω in G ⁻¹' (Ici a ×ˢ Ici b), f ω ∂ν = 0) {F : ℝ × ℝ → ℝ} (hF : Measurable F)
    (boundedBy_dual : Integrable (fun ω => f ω * F (G ω)) ν) : ∫ ω, f ω * F (G ω) ∂ν = 0 := by
  let part : (Ω → ℝ) → Measure (ℝ × ℝ) := fun u => (ν.withDensity fun ω => (u ω).toNNReal).map G
  have integral_frequencySlice : ∀ u, Measurable u → ∀ F : ℝ × ℝ → ℝ, Measurable F →
      ∫ p, F p ∂part u = ∫ ω, max (u ω) 0 * F (G ω) ∂ν := fun u hu F hF => by
    rw [integral_map hG.aemeasurable hF.aestronglyMeasurable, integral_withDensity_eq_integral_smul hu.real_toNNReal]
    rfl
  have split : ∀ F : ℝ × ℝ → ℝ, Measurable F → Integrable (fun ω => f ω * F (G ω)) ν →
      ∫ ω, f ω * F (G ω) ∂ν = ∫ p, F p ∂part f - ∫ p, F p ∂part (-f) := fun F hF hi => by
    have dom : ∀ u : Ω → ℝ, Measurable u → (∀ ω, |u ω| = |f ω|) →
        Integrable (fun ω => max (u ω) 0 * F (G ω)) ν := fun u hu e =>
      hi.mono ((hu.max measurable_const).mul (hF.comp hG)).aestronglyMeasurable (ae_of_all _ fun ω => by
        rw [norm_mul, norm_mul, Real.norm_of_nonneg (le_max_right _ _), Real.norm_eq_abs (f ω), ← e]
        exact mul_le_mul_of_nonneg_right (max_le (le_abs_self _) (abs_nonneg _)) (norm_nonneg _))
    rw [integral_frequencySlice f hf F hF, integral_frequencySlice (-f) hf.neg F hF,
      ← integral_sub (dom f hf fun _ => rfl) (dom (-f) hf.neg fun _ => abs_neg _)]
    simp only [← sub_mul, Pi.neg_apply, max_zero_sub_max_neg_zero_eq_self]
  have fin : ∀ u, Integrable u ν → IsFiniteMeasure (part u) := fun u hu =>
    have : IsFiniteMeasure (ν.withDensity fun ω => (u ω).toNNReal) := isFiniteMeasure_withDensity_ofReal hu.2
    inferInstanceAs (IsFiniteMeasure (Measure.map _ _))
  have := fin f int
  have := fin (-f) int.neg
  have eq : part f = part (-f) := Filtration2.measure_ext_Ici_prod_Ici fun a b => by
    have hs : MeasurableSet (Ici a ×ˢ Ici b) := measurableSet_Ici.prod measurableSet_Ici
    have e : ∀ ω, f ω * (Ici a ×ˢ Ici b).indicator 1 (G ω) = (G ⁻¹' (Ici a ×ˢ Ici b)).indicator f ω := fun ω => by
      by_cases hω : G ω ∈ Ici a ×ˢ Ici b
      · rw [indicator_of_mem hω, indicator_of_mem (mem_preimage.2 hω), Pi.one_apply, mul_one]
      · rw [indicator_of_notMem hω, indicator_of_notMem (mt mem_preimage.1 hω), mul_zero]
    have := split ((Ici a ×ˢ Ici b).indicator 1) (measurable_one.indicator hs)
      (by simpa only [e] using int.indicator (hG hs))
    simp only [e] at this
    rw [integral_indicator (hG hs), h, integral_indicator_one hs, integral_indicator_one hs] at this
    linarith
  rw [split F hF boundedBy_dual, eq, sub_self]

namespace Filtration2
open MetricCone
variable {L : Type*} [CompleteValuedLattice L]

private theorem eq_zero_of_ae_zero_left_continuous {f : ℝ → ℝ} (ae : f =ᵐ[volume] 0) {a : ℝ}
    (cont : Tendsto f (𝓝[<] a) (𝓝 (f a))) : f a = 0 := by
  refine tendsto_nhds_unique_of_frequently_eq cont tendsto_const_nhds
    ((nhdsLT_basis a).frequently_iff.2 fun l hl => ?_)
  by_contra! hNonzero
  have := measure_mono_null (s := Ioo l a) (fun b hb => hNonzero b hb) ae
  simp [hl.not_ge] at this

theorem gram_step_eq_zero_of_gram_eq_zero {x y : Filtration2 L} (hx : x.mean2 = 0) (h : ∀ a, 0 ≤ pairing2 (indicator2 (y.step a)) x) (h0 : pairing2 y x = 0)
    (a : ℝ) : pairing2 (indicator2 (y.step a)) x = 0 := by
  have int := integrable_centered_inner_step y x
  rw [inner_eq_integral_centered_step] at h0
  simp only [hx, ite_self, sub_zero] at int h0
  exact eq_zero_of_ae_zero_left_continuous ((integral_eq_zero_iff_of_nonneg h int).1 h0)
    (((continuous_inner2.comp (Continuous.prodMk_left x)).tendsto _).comp (tendsto_indicator_step_left y a))

theorem law_smul (c : ℝ≥0) (x : Filtration2 L) : (c • x).extendedGroupLaw = x.extendedGroupLaw.map fun t : ℝ => c * t :=
  compatible_group_law_unique _ fun a => by
    rw [map_measureReal_apply (by fun_prop) measurableSet_Ici]
    rcases eq_or_ne c 0 with rfl | hc
    · rw [MetricCone.zero_smul2, zero_step]
      split_ifs with h
      · rw [eq_univ_of_forall (s := _ ⁻¹' Ici a) fun t => by simpa using h, distribution_univ, mass2]
      · rw [eq_empty_of_forall_notMem (s := _ ⁻¹' Ici a) fun t => by simpa using h, measureReal_empty, CompleteValuedLattice.val_bot]
    · rw [smul_step_of_ne_zero hc, ← distribution_Ici, preimage_const_mul_Ici₀ _ (NNReal.coe_pos.2 (pos_iff_ne_zero.2 hc))]

theorem joint_measure_eq_prod_of_independent {x y : Filtration2 L} (h : ∀ a b, val (x.step a ⊓ y.step b) = val (x.step a) * val (y.step b)) :
    jointMeasure x y = x.extendedGroupLaw.prod y.extendedGroupLaw :=
  jointMeasure_unique _ _ fun a b => by rw [measureReal_prod_prod, distribution_Ici, distribution_Ici, h]

def tailSecondMoment (x y : Filtration2 L) (a : ℝ) : ℝ := ∫ p in univ ×ˢ Ici a, p.1 ^ 2 ∂jointMeasure x y

theorem tail_second_moment_nonneg (x y : Filtration2 L) (a : ℝ) : 0 ≤ tailSecondMoment x y a := integral_nonneg fun _ => sq_nonneg _

theorem tail_second_moment_le_norm_sq (x y : Filtration2 L) (a : ℝ) : tailSecondMoment x y a ≤ norm2 x ^ 2 := by
  rw [norm_sq_eq_integral_sq, ← map_fst_jointMeasure x y, integral_map measurable_fst.aemeasurable (by fun_prop)]
  exact setIntegral_le_integral (memLp_fst_jointMeasure x y).integrable_sq (ae_of_all _ fun _ => sq_nonneg _)

theorem tail_second_moment_of_independent {x y : Filtration2 L} (h : ∀ a b, val (x.step a ⊓ y.step b) = val (x.step a) * val (y.step b))
    (a : ℝ) : tailSecondMoment x y a = val (y.step a) * norm2 x ^ 2 := by
  have := setIntegral_prod_mul (μ := x.extendedGroupLaw) (ν := y.extendedGroupLaw) (fun s : ℝ => s ^ 2) (fun _ : ℝ => (1 : ℝ)) univ (Ici a)
  simp only [mul_one, setIntegral_univ, setIntegral_const, smul_eq_mul] at this
  rw [tailSecondMoment, joint_measure_eq_prod_of_independent h, this, distribution_Ici, norm_sq_eq_integral_sq, mul_comm]

structure Flat (L : Type*) [CompleteValuedLattice L] {Ω : Type} [MeasurableSpace Ω] (ν : Measure Ω) where
  Rep : (Ω → ℝ) → Filtration2 L → Prop
  measurable_coe_real : ∀ {f x}, Rep f x → Measurable f
  memLp : ∀ {f x}, Rep f x → MemLp f 2 ν
  ex : ∀ {f}, Measurable f → MemLp f 2 ν → ∃ x, Rep f x
  add : ∀ {f g x y}, Rep f x → Rep g y → Rep (fun ω => f ω + g ω) (x ⊞₂ y)
  smul : ∀ (c : ℝ≥0) {f x}, Rep f x → Rep (fun ω => c * f ω) (c • x)
  inner_eq_integral_mul : ∀ {f g x y}, Rep f x → Rep g y → pairing2 x y = ∫ ω, f ω * g ω ∂ν
  law : ∀ {f x}, Rep f x → x.extendedGroupLaw = ν.map f

theorem CompatibleOppositePairs.exists_flat_coordinate_representation {J : Type} [Fintype J] {x x' : J → Filtration2 L} (h : CompatibleOppositePairs x x') :
    ∃ (ν : Measure (J → ℝ)) (_ : IsFiniteMeasure ν) (Φ : Flat L ν), ∀ j, Φ.Rep (fun ω => ω j) (x j) := by
  obtain ⟨ν, fin, level2, iso, add, smul, coord, law, -⟩ := h.exists_lp_isometry_of_opposite_pairs
  have zero : level2 0 = 0 := by simpa using smul 0 0
  have inner_filtration : ∀ f g, pairing2 (level2 f) (level2 g) = ∫ ω, f ω * g ω ∂ν := fun f g => by
    have : pairing2 (level2 f) (level2 g) = inner ℝ g f := by
      rw [pairing2, norm2, norm2, ← zero, iso.dist_eq, iso.dist_eq, iso.dist_eq, dist_zero_right, dist_zero_right,
        dist_eq_norm, norm_sub_sq_real, real_inner_comm]
      ring
    rw [this, L2.inner_def]
    simp only [RCLike.inner_apply, conj_trivial]
  refine ⟨ν, fin, ⟨fun f y => Measurable f ∧ ∃ F : Lp ℝ 2 ν, F =ᵐ[ν] f ∧ level2 F = y, fun h => h.1, ?_, ?_, ?_, ?_,
    ?_, ?_⟩, fun j => ⟨measurable_pi_apply j, (coord j).imp fun F hF => ⟨hF.1, hF.2.1⟩⟩⟩
  · rintro f _ ⟨-, F, e, rfl⟩
    exact (Lp.memLp F).ae_eq e
  · exact fun hf h2 => ⟨_, hf, h2.toLp _, h2.coeFn_toLp, rfl⟩
  · rintro f g _ _ ⟨hf, F, e, rfl⟩ ⟨hg, G, e', rfl⟩
    exact ⟨hf.add hg, F + G, (Lp.coeFn_add F G).trans (e.add e'), add F G⟩
  · rintro c f _ ⟨hf, F, e, rfl⟩
    exact ⟨hf.const_mul _, (c : ℝ) • F, (Lp.coeFn_smul _ F).trans (e.const_smul (c : ℝ)), smul c F⟩
  · rintro f g _ _ ⟨-, F, e, rfl⟩ ⟨-, G, e', rfl⟩
    exact (inner_filtration F G).trans (integral_congr_ae (e.mul e'))
  · rintro f _ ⟨-, F, e, rfl⟩
    rw [law, Measure.map_congr e]

end Filtration2
end AuxiliaryTheory
