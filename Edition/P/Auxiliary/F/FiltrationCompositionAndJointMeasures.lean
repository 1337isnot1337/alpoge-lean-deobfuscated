/- Reading edition
Studies the sum of filtrations through step infima, translation and reparametrization by
monotone maps, and uses a coupling measure to show first moments are additive and to
identify comparable filtrations.
-/

module

public import P.Auxiliary.F.FiltrationJointMeasureGram

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
namespace Filtration2.FiltrationCalculus
variable {L : Type*} [CompleteValuedLattice L]

theorem inf_step_le_step_sum (x y : Filtration2 L) (a b : ℝ) : x.step a ⊓ y.step b ≤ (sum2 x y).step (a + b) := by
  rw [step_sum]
  exact le_iInf₂ fun c hc => le_iSup_of_le a
    (inf_le_inf_left _ (y.anti (by have := Set.mem_Iio.1 hc; linarith)))

theorem val_sum_le_log_card {x y z : Filtration2 L} (h : ∀ a b, x.step a ⊓ y.step b ≤ z.step (a + b)) :
    sum2 x y ≤ z := by
  intro c
  rw [step_sum, z.left c]
  exact iInf₂_mono fun c' _ => iSup_le fun a =>
    (h a (c' - a)).trans_eq (congrArg z.step (by ring))

theorem sum_mono2 {x x' y y' : Filtration2 L} (h : x ≤ x') (h' : y ≤ y') : sum2 x y ≤ sum2 x' y' :=
  val_sum_le_log_card fun a b => (inf_le_inf (h a) (h' b)).trans (inf_step_le_step_sum x' y' a b)

theorem sum_const2 (x : Filtration2 L) (c : ℝ) : sum2 x (const c) = x.translate2 c := by
  refine le_antisymm (val_sum_le_log_card fun a b => ?_) fun d => ?_
  · rw [step_translate, step_const]
    split_ifs with hb
    · exact inf_le_left.trans (x.anti (by linarith))
    · simp
  · simpa [step_translate, step_const_of_le] using inf_step_le_step_sum x (const c) (d - c) c

theorem sum_translate_left_le (x y : Filtration2 L) (c : ℝ) : sum2 (x.translate2 c) y ≤ (sum2 x y).translate2 c :=
  val_sum_le_log_card fun a b => by
    rw [step_translate, step_translate]
    exact (inf_step_le_step_sum x y (a - c) b).trans_eq (congrArg (sum2 x y).step (by ring))

theorem sum_translate_left (x y : Filtration2 L) (c : ℝ) : sum2 (x.translate2 c) y = (sum2 x y).translate2 c := by
  refine le_antisymm (sum_translate_left_le x y c) fun d => ?_
  simpa [translate2_translate2] using sum_translate_left_le (x.translate2 c) y (-c) (d - c)

section Comp
variable {φ : ℝ → ℝ} (h : MonotoneWithLinearGrowth φ) (x : Filtration2 L) {a : ℝ}

theorem step_le_step_comp {b : ℝ} (hb : a ≤ φ b) : x.step b ≤ (comp φ h x).step a := by
  rw [step_comp]
  exact le_iSup₂_of_le b hb le_rfl

theorem step_comp_of_iff {c : ℝ} (hc : ∀ b, a ≤ φ b ↔ c ≤ b) : (comp φ h x).step a = x.step c := by
  simp only [step_comp, hc]
  exact le_antisymm (iSup₂_le fun _ hb => x.anti hb) (le_iSup₂_of_le c (le_refl c) le_rfl)

theorem step_comp_eq_top (ha : ∀ b, a ≤ φ b) : (comp φ h x).step a = ⊤ := by
  simp [step_comp, ha, x.top]

theorem step_comp_eq_bot (ha : ∀ b, φ b < a) : (comp φ h x).step a = ⊥ := by
  simp [step_comp, fun b => not_le.2 (ha b)]

theorem step_comp_inf_le {S T : L} (hS : ∀ b, a ≤ φ b → x.step b ⊓ S ≤ T) :
    (comp φ h x).step a ⊓ S ≤ T := by
  rw [step_comp, iSup_subtype', inf_comm]
  rcases isEmpty_or_nonempty {b // b ∈ {b : ℝ | a ≤ φ b}} with hB | hB
  · simp
  exact (CompleteValuedLattice.inf_iSup_directed (x.anti.comp_monotone (Subtype.mono_coe _)).directed_le
    S).trans_le (iSup_le fun b => (inf_comm _ _).trans_le (hS b b.2))

end Comp

private theorem step_comp_inf_comp_le_comp_max {φ ψ χ : ℝ → ℝ} (hφ : MonotoneWithLinearGrowth φ) (hψ : MonotoneWithLinearGrowth ψ) (hχ : MonotoneWithLinearGrowth χ) (x : Filtration2 L)
    {a b c : ℝ} (hc : ∀ s t, a ≤ φ s → b ≤ ψ t → c ≤ χ (max s t)) :
    (comp φ hφ x).step a ⊓ (comp ψ hψ x).step b ≤ (comp χ hχ x).step c :=
  step_comp_inf_le hφ x fun s hs => by
    rw [inf_comm]
    refine step_comp_inf_le hψ x fun t ht => ?_
    refine le_trans ?_ (step_le_step_comp hχ x (hc s t hs ht))
    rcases le_total s t with hst | hst <;> simp [hst]

theorem comp_id2 (h : MonotoneWithLinearGrowth id) (x : Filtration2 L) : comp id h x = x :=
  Filtration2.ext (funext fun a => step_comp_of_iff h x (c := a) fun _ => Iff.rfl)

theorem scale_eq_comp (t : ℝ≥0) (h : MonotoneWithLinearGrowth fun a => t * a) (x : Filtration2 L) : scale_transfer_props t x = comp _ h x := by
  refine Filtration2.ext (funext fun a => ?_)
  simp only [transformed_filtration_eq, step_const]
  split_ifs with ht ha
  · exact (step_comp_eq_top h x fun b => by simpa [ht] using ha).symm
  · exact (step_comp_eq_bot h x fun b => by simpa [ht] using not_le.1 ha).symm
  · have ht' : (0 : ℝ) < t := NNReal.coe_pos.2 (pos_iff_ne_zero.2 ht)
    exact (step_comp_of_iff h x fun b => (div_le_iff₀' ht').symm).symm

theorem truncate_eq_comp (A : ℝ≥0) (h : MonotoneWithLinearGrowth fun a => max (-A) (min A a)) (x : Filtration2 L) :
    truncate2 A x = comp _ h x := by
  refine Filtration2.ext (funext fun a => ?_)
  rw [step_truncate]
  have hA : (0 : ℝ) ≤ A := A.coe_nonneg
  split_ifs with h1 h2
  · exact (step_comp_eq_top h x fun b => le_max_of_le_left h1).symm
  · refine (step_comp_of_iff h x fun b => ⟨fun hb => ?_, fun hb => ?_⟩).symm
    · exact ((le_max_iff.1 hb).resolve_left h1).trans (min_le_right _ _)
    · exact le_max_of_le_right (le_min h2 hb)
  · exact (step_comp_eq_bot h x fun b =>
      (max_le (by linarith) (min_le_left _ _)).trans_lt (not_le.1 h2)).symm

theorem discretize_eq_comp {δ θ : ℝ} (hδ : 0 < δ) (h : MonotoneWithLinearGrowth fun a => θ + δ * ⌊(a - θ) / δ⌋) (x : Filtration2 L) :
    discretize δ θ hδ x = comp _ h x := by
  refine Filtration2.ext (funext fun a => ?_)
  rw [step_discretize]
  refine (step_comp_of_iff h x fun b => ?_).symm
  rw [← sub_le_iff_le_add', ← div_le_iff₀' hδ, ← Int.ceil_le, Int.le_floor, le_div_iff₀' hδ,
    le_sub_iff_add_le']

theorem ae_fst_le_snd_add_of_le_translate {x y : Filtration2 L} {δ : ℝ} (h : x ≤ y.translate2 δ) :
    ∀ᵐ p ∂jointMeasure x y, p.1 ≤ p.2 + δ := by
  have h0 : ∀ q : ℚ, jointMeasure x y (Ici (q : ℝ) ×ˢ Iio ((q : ℝ) - δ)) = 0 := fun q => by
    have hs : Ici (q : ℝ) ×ˢ Iio ((q : ℝ) - δ) =
        Ici (q : ℝ) ×ˢ univ \ Ici (q : ℝ) ×ˢ Ici ((q : ℝ) - δ) := by
      ext; simp +contextual [Prod.le_def, lt_sub_iff_add_lt]
    rw [← measureReal_eq_zero_iff, hs, measureReal_sdiff (prod_mono subset_rfl (subset_univ _))
      (measurableSet_Ici.prod measurableSet_Ici), jointMeasure_Ici_prod_univ, jointMeasure_Ici_prod_Ici,
      inf_eq_left.2 ((h q).trans_eq (by simp)), sub_self]
  refine ae_iff.2 (measure_mono_null (fun p hp => ?_) (measure_iUnion_null h0))
  obtain ⟨q, hpLtQ, hQLt⟩ := exists_rat_btwn (not_le.1 hp)
  exact mem_iUnion.2 ⟨q, hQLt.le, mem_Iio.2 (by linarith)⟩

theorem integrable_fst (x y : Filtration2 L) : Integrable (fun p : ℝ × ℝ => p.1) (jointMeasure x y) :=
  (memLp_fst_jointMeasure x y).integrable one_le_two

theorem integrable_snd (x y : Filtration2 L) : Integrable (fun p : ℝ × ℝ => p.2) (jointMeasure x y) :=
  (memLp_snd_jointMeasure x y).integrable one_le_two

theorem degree_eq_integral_fst (x y : Filtration2 L) : x.mean2 = ∫ p, p.1 ∂jointMeasure x y := by
  rw [mean2, ← map_fst_jointMeasure x y, integral_map measurable_fst.aemeasurable (by fun_prop)]

theorem degree_eq_integral_snd (x y : Filtration2 L) : y.mean2 = ∫ p, p.2 ∂jointMeasure x y := by
  rw [mean2, ← map_snd_jointMeasure x y, integral_map measurable_snd.aemeasurable (by fun_prop)]

theorem eq_of_le_of_degree_ge {x y : Filtration2 L} (h : x ≤ y) (hm : y.mean2 ≤ x.mean2) : x = y := by
  have hle : ∀ᵐ p ∂jointMeasure x y, p.1 ≤ p.2 := by
    simpa using ae_fst_le_snd_add_of_le_translate (x := x) (y := y) (δ := 0) (by simpa using h)
  have heq := (integral_eq_iff_of_ae_le (integrable_fst x y) (integrable_snd x y) hle).1
    (le_antisymm (integral_mono_ae (integrable_fst x y) (integrable_snd x y) hle)
      (by rwa [← degree_eq_integral_fst, ← degree_eq_integral_snd]))
  refine Filtration2.ext (funext fun a => ValuedLattice.eq_of_le_of_val_le (h a) ?_)
  rw [← jointMeasure_univ_prod_Ici x y a, ← jointMeasure_Ici_prod_univ x y a]
  exact (congrArg ENNReal.toReal (measure_congr
    (eventuallyEqSet_iff.2 (heq.mono fun p hp => by simp [hp])))).symm.le

theorem degree_sum (x y : Filtration2 L) : (sum2 x y).mean2 = x.mean2 + y.mean2 := by
  rw [mean2, measure_sum, integral_map (by fun_prop) (by fun_prop),
    integral_add (integrable_fst x y) (integrable_snd x y), ← degree_eq_integral_fst, ← degree_eq_integral_snd]

theorem distribution_comp {φ : ℝ → ℝ} (h : MonotoneWithLinearGrowth φ) (x : Filtration2 L) : (comp φ h x).extendedGroupLaw = x.extendedGroupLaw.map φ := by
  have hφ : Measurable φ := h.mono.measurable
  rw [extendedGroupLaw, jointMeasure_comp φ φ h h x x, Measure.map_map measurable_fst (by fun_prop), extendedGroupLaw,
    Measure.map_map hφ measurable_fst]
  rfl

theorem integrable_profile {φ : ℝ → ℝ} (h : MonotoneWithLinearGrowth φ) (x : Filtration2 L) : Integrable φ x.extendedGroupLaw := by
  obtain ⟨C, hC⟩ := h.linear_growth
  refine Integrable.mono'
    (((integrable_const 1).add ((memLp_two_id2 x).integrable one_le_two).abs).const_mul C)
    h.mono.measurable.aestronglyMeasurable (ae_of_all _ fun a => ?_)
  simpa [Real.norm_eq_abs] using hC a

theorem firstMoment_comp {φ : ℝ → ℝ} (h : MonotoneWithLinearGrowth φ) (x : Filtration2 L) : (comp φ h x).mean2 = ∫ a, φ a ∂x.extendedGroupLaw := by
  rw [mean2, distribution_comp, integral_map h.mono.measurable.aemeasurable (by fun_prop)]

private theorem firstMoment_comp_add {φ ψ : ℝ → ℝ} (hφ : MonotoneWithLinearGrowth φ) (hψ : MonotoneWithLinearGrowth ψ) (h : MonotoneWithLinearGrowth (φ + ψ))
    (x : Filtration2 L) : (comp (φ + ψ) h x).mean2 = (comp φ hφ x).mean2 + (comp ψ hψ x).mean2 := by
  rw [firstMoment_comp, firstMoment_comp, firstMoment_comp]
  exact integral_add (integrable_profile hφ x) (integrable_profile hψ x)

theorem sum_comp_sum_comp (φ ψ : ℝ → ℝ) (hφ : MonotoneWithLinearGrowth φ) (hψ : MonotoneWithLinearGrowth ψ) (h : MonotoneWithLinearGrowth (φ + ψ)) (V x : Filtration2 L) :
    sum2 (comp φ hφ V) (sum2 (comp ψ hψ V) x) = sum2 (comp (φ + ψ) h V) x := by
  refine (eq_of_le_of_degree_ge (val_sum_le_log_card fun a b => step_comp_inf_le h V fun s hs => ?_) ?_).symm
  · have hs' : a ≤ φ s + ψ s := hs
    refine le_trans ?_ ((inf_step_le_step_sum _ _ (φ s) (ψ s + b)).trans ((sum2 _ _).anti (by linarith)))
    exact le_inf (inf_le_left.trans (step_le_step_comp hφ V le_rfl))
      ((inf_le_inf_right _ (step_le_step_comp hψ V le_rfl)).trans (inf_step_le_step_sum _ x (ψ s) b))
  · rw [degree_sum, degree_sum, degree_sum, firstMoment_comp_add hφ hψ, add_assoc]

theorem sum_comp_comp (φ ψ : ℝ → ℝ) (hφ : MonotoneWithLinearGrowth φ) (hψ : MonotoneWithLinearGrowth ψ) (h : MonotoneWithLinearGrowth (φ + ψ)) (x : Filtration2 L) :
    sum2 (comp φ hφ x) (comp ψ hψ x) = comp (φ + ψ) h x := by
  refine eq_of_le_of_degree_ge (val_sum_le_log_card fun a b => step_comp_inf_comp_le_comp_max hφ hψ h x fun s t hs ht => ?_) ?_
  · exact add_le_add (hs.trans (hφ.mono (le_max_left s t))) (ht.trans (hψ.mono (le_max_right s t)))
  · rw [degree_sum, firstMoment_comp_add hφ hψ]

end Filtration2.FiltrationCalculus
end AuxiliaryTheory
