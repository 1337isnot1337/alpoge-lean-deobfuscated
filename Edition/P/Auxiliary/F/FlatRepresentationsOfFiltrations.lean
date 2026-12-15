/- Reading edition
Proves a vanishing lemma for integrals over quadrant preimages, computes tail second
moments for independent filtrations, and realizes compatible opposite pairs as coordinate
functions in an L² flat representation.
-/

module

public import P.Auxiliary.C.CompatibleOppositePairsL2Model
public import P.Auxiliary.G.GramPairingLayerCakeFormula

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory

theorem integral_mul_eq_zero_of_upper_rect {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    {f : Ω → ℝ} {G : Ω → ℝ × ℝ} (hf : Measurable f) (int : Integrable f ν) (hG : Measurable G)
    (h : ∀ a b, ∫ ω in G ⁻¹' (Ici a ×ˢ Ici b), f ω ∂ν = 0) {F : ℝ × ℝ → ℝ} (hF : Measurable F)
    (boundedBy_dual : Integrable (fun ω => f ω * F (G ω)) ν) : ∫ ω, f ω * F (G ω) ∂ν = 0 := by
  let μ₁ := (ν.withDensity fun ω => ENNReal.ofReal (f ω)).map G
  let μ₂ := (ν.withDensity fun ω => ENNReal.ofReal (-f ω)).map G
  have : IsFiniteMeasure (ν.withDensity fun ω => ENNReal.ofReal (f ω)) :=
    isFiniteMeasure_withDensity_ofReal int.2
  have : IsFiniteMeasure (ν.withDensity fun ω => ENNReal.ofReal (-f ω)) :=
    isFiniteMeasure_withDensity_ofReal int.neg.2
  have push : ∀ g : Ω → ℝ, Measurable g → ∀ H : ℝ × ℝ → ℝ, Measurable H →
      ∫ p, H p ∂(ν.withDensity fun ω => ENNReal.ofReal (g ω)).map G
        = ∫ ω, max (g ω) 0 * H (G ω) ∂ν := by
    intro g hg H hH
    rw [integral_map hG.aemeasurable hH.aestronglyMeasurable]
    erw [integral_withDensity_eq_integral_smul hg.real_toNNReal]
    simp [NNReal.smul_def, Real.coe_toNNReal']
  have split : ∀ H : ℝ × ℝ → ℝ, Measurable H → Integrable (fun ω => f ω * H (G ω)) ν →
      ∫ ω, f ω * H (G ω) ∂ν = ∫ p, H p ∂μ₁ - ∫ p, H p ∂μ₂ := by
    intro H hH hi
    have part : ∀ g : Ω → ℝ, Measurable g → (∀ ω, |g ω| ≤ |f ω|) →
        Integrable (fun ω => max (g ω) 0 * H (G ω)) ν := fun g hg hgf =>
      hi.norm.mono' ((hg.max measurable_const).mul (hH.comp hG)).aestronglyMeasurable
        (Eventually.of_forall fun ω => by
          simp only [norm_mul, Real.norm_eq_abs]; gcongr ?_ * _
          rcases le_total (g ω) 0 with hg0 | hg0 <;> simp [hg0, hgf ω])
    rw [push f hf H hH, push (fun ω => -f ω) hf.neg H hH,
      ← integral_sub (part f hf fun _ => le_rfl)
        (part (fun ω => -f ω) hf.neg fun _ => (abs_neg _).le)]
    congr 1 with ω
    rw [← sub_mul, max_zero_sub_max_neg_zero_eq_self]
  have eq : μ₁ = μ₂ := by
    refine Filtration2.measure_ext_Ici_prod_Ici fun a b => ?_
    have hQ : MeasurableSet (Ici a ×ˢ Ici b) := measurableSet_Ici.prod measurableSet_Ici
    have e : (fun ω => f ω * (Ici a ×ˢ Ici b).indicator 1 (G ω))
        = (G ⁻¹' (Ici a ×ˢ Ici b)).indicator f := by
      ext ω; simp only [Set.indicator, Pi.one_apply, mem_preimage]; split_ifs <;> simp
    have := split ((Ici a ×ˢ Ici b).indicator 1) (measurable_const.indicator hQ)
      (e ▸ int.indicator (hG hQ))
    rw [integral_indicator_one hQ, integral_indicator_one hQ, e, integral_indicator (hG hQ), h]
      at this
    linarith
  rw [split F hF boundedBy_dual, eq, sub_self]

namespace Filtration2
open MetricCone
variable {L : Type*} [CompleteValuedLattice L]

private theorem eq_zero_of_ae_zero_of_left_continuous {f : ℝ → ℝ} (ae : f =ᵐ[volume] 0) {a : ℝ}
    (cont : Tendsto f (𝓝[<] a) (𝓝 (f a))) : f a = 0 := by
  by_contra hNonzero
  obtain ⟨l, hl, hsub⟩ :=
    mem_nhdsLT_iff_exists_Ioo_subset.1 (cont.eventually (eventually_ne_nhds hNonzero))
  have hVolZero : volume (Ioo l a) = 0 :=
    measure_mono_null (fun b hb => by simpa using hsub hb) (ae_iff.1 ae)
  rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero] at hVolZero
  linarith [mem_Iio.1 hl]

theorem gram_step_eq_zero_of_gram_eq_zero {x y : Filtration2 L} (hx : x.mean2 = 0)
    (h : ∀ a, 0 ≤ pairing2 (indicator2 (y.step a)) x) (h0 : pairing2 y x = 0)
    (a : ℝ) : pairing2 (indicator2 (y.step a)) x = 0 := by
  let g : ℝ → ℝ := fun b => pairing2 (indicator2 (y.step b)) x
  have hg : (fun b => pairing2 (indicator2 (y.step b)) x - if b ≤ 0 then x.mean2 else 0) = g := by
    ext b; simp [g, hx]
  have int : Integrable g := hg ▸ integrable_centered_inner_step y x
  have hint : ∫ b, g b = 0 := by rw [← h0, inner_eq_integral_centered_step y x, hg]
  refine eq_zero_of_ae_zero_of_left_continuous ((integral_eq_zero_iff_of_nonneg (fun b => h b) int).1 hint) ?_
  exact ((continuous_inner2.comp (continuous_id.prodMk continuous_const)).tendsto _).comp
    (tendsto_indicator_step_left y a)

theorem law_smul (c : ℝ≥0) (x : Filtration2 L) : (c • x).extendedGroupLaw = x.extendedGroupLaw.map fun t : ℝ => c * t := by
  have hm : Measurable fun t : ℝ => (c : ℝ) * t := measurable_const.mul measurable_id
  refine (extendedGroupLaw_eq_of_tail (c • x) (μ := x.extendedGroupLaw.map fun t : ℝ => (c : ℝ) * t) fun a => ?_)
  rw [map_measureReal_apply hm measurableSet_Ici]
  rcases eq_or_ne c 0 with rfl | hc
  · rw [MetricCone.zero_smul2, zero_step]
    by_cases ha : a ≤ 0 <;> simp [ha, distribution_univ, mass2, CompleteValuedLattice.val_bot]
  · have hc' : (0 : ℝ) < c := by positivity
    have : (fun t : ℝ => (c : ℝ) * t) ⁻¹' Ici a = Ici (a / c) := by
      ext t; simp [div_le_iff₀' hc']
    rw [this, distribution_Ici, smul_step_of_ne_zero hc]

theorem joint_measure_eq_prod_of_independent {x y : Filtration2 L}
    (h : ∀ a b, val (x.step a ⊓ y.step b) = val (x.step a) * val (y.step b)) :
    jointMeasure x y = x.extendedGroupLaw.prod y.extendedGroupLaw := by
  refine (jointMeasure_unique x y (μ := x.extendedGroupLaw.prod y.extendedGroupLaw) fun a b => ?_)
  rw [measureReal_prod_prod, distribution_Ici, distribution_Ici, h]

def tailSecondMoment (x y : Filtration2 L) (a : ℝ) : ℝ := ∫ p in univ ×ˢ Ici a, p.1 ^ 2 ∂jointMeasure x y

theorem tail_second_moment_nonneg (x y : Filtration2 L) (a : ℝ) : 0 ≤ tailSecondMoment x y a :=
  integral_nonneg fun p => sq_nonneg p.1

theorem tail_second_moment_le_norm_sq (x y : Filtration2 L) (a : ℝ) : tailSecondMoment x y a ≤ norm2 x ^ 2 := by
  rw [norm_sq_eq_integral_sq, ← map_fst_jointMeasure x y, integral_map measurable_fst.aemeasurable (by fun_prop)]
  exact setIntegral_le_integral (memLp_fst_jointMeasure x y).integrable_sq
    (Eventually.of_forall fun p => sq_nonneg p.1)

theorem tail_second_moment_of_independent {x y : Filtration2 L}
    (h : ∀ a b, val (x.step a ⊓ y.step b) = val (x.step a) * val (y.step b))
    (a : ℝ) : tailSecondMoment x y a = val (y.step a) * norm2 x ^ 2 := by
  rw [tailSecondMoment, joint_measure_eq_prod_of_independent h, ← Measure.prod_restrict, Measure.restrict_univ,
    integral_fun_fst (fun t : ℝ => t ^ 2), measureReal_restrict_apply_univ, distribution_Ici, norm_sq_eq_integral_sq,
    smul_eq_mul]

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
    ∃ (ν : Measure (J → ℝ)) (_ : IsFiniteMeasure ν) (Φ : Flat L ν),
      ∀ j, Φ.Rep (fun ω => ω j) (x j) := by
  obtain ⟨ν, fin, embed, iso, hNormAdd, hSmulCompat, hCoord, hDistEq, -⟩ := h.exists_lp_isometry_of_opposite_pairs
  have exists_common_fixing_subgroup : embed 0 = 0 := by simpa using hSmulCompat 0 0
  have hNormEq7 : ∀ F, norm2 (embed F) = ‖F‖ := fun F => by
    rw [MetricCone.norm2, ← exists_common_fixing_subgroup, iso.dist_eq, dist_zero_right]
  have hGramInt : ∀ F G : Lp ℝ 2 ν, pairing2 (embed F) (embed G) = ∫ ω, F ω * G ω ∂ν := fun F G => by
    have hi : inner ℝ F G = ∫ ω, F ω * G ω ∂ν := by simp [L2.inner_def, mul_comm]
    rw [MetricCone.pairing2, hNormEq7, hNormEq7, iso.dist_eq, dist_eq_norm, norm_sub_sq_real, ← hi]; ring
  have toLp_eq : ∀ {g : (J → ℝ) → ℝ} (hg : MemLp g 2 ν) (F : Lp ℝ 2 ν),
      (F : (J → ℝ) → ℝ) =ᵐ[ν] g → hg.toLp g = F := fun hg F hF =>
    Lp.ext (hg.coeFn_toLp.trans hF.symm)
  refine ⟨ν, fin,
    { Rep := fun f z => Measurable f ∧ ∃ hf : MemLp f 2 ν, embed (hf.toLp f) = z
      measurable_coe_real := fun hz => hz.1
      memLp := fun hz => hz.2.1
      ex := fun estimates_of_tangent_lift hf => ⟨_, estimates_of_tangent_lift, hf, rfl⟩
      add := ?_
      smul := ?_
      inner_eq_integral_mul := ?_
      law := ?_ }, fun j => ?_⟩
  · rintro f g _ _ ⟨estimates_of_tangent_lift, hf, rfl⟩ ⟨gPre, hg, rfl⟩
    refine ⟨estimates_of_tangent_lift.add gPre, hf.add hg, ?_⟩
    rw [← hNormAdd, toLp_eq _ _]
    exact (Lp.coeFn_add _ _).trans (hf.coeFn_toLp.add hg.coeFn_toLp)
  · rintro c f _ ⟨estimates_of_tangent_lift, hf, rfl⟩
    refine ⟨measurable_const.mul estimates_of_tangent_lift, hf.const_mul _, ?_⟩
    rw [← hSmulCompat, toLp_eq _ _]
    exact (Lp.coeFn_smul _ _).trans (hf.coeFn_toLp.mono fun ω e => by simp [e])
  · rintro f g _ _ ⟨-, hf, rfl⟩ ⟨-, hg, rfl⟩
    rw [hGramInt]
    exact integral_congr_ae (hf.coeFn_toLp.mul hg.coeFn_toLp)
  · rintro f _ ⟨-, hf, rfl⟩
    rw [hDistEq]
    exact Measure.map_congr hf.coeFn_toLp
  · obtain ⟨F, hF, hx, -⟩ := hCoord j
    exact ⟨measurable_pi_apply j, (Lp.memLp F).ae_eq hF, by rw [toLp_eq _ F hF, hx]⟩

end Filtration2
end AuxiliaryTheory
