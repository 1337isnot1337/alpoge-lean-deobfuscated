/- Reading edition
Introduces antitone tail profiles and their quantile functions, building joint quantile
measures whose quadrant masses are minima, proving integrability, additivity of quantile
products and a Cauchy–Schwarz inequality.
-/

module
public import P.Auxiliary.J.JointMeasureMarginalsAndMoments

@[expose] public section

open MeasureTheory Set
noncomputable section
namespace AuxiliaryTheory.PartitionQuantiles

structure IsTailProfile (E : ℝ) (e : ℝ → ℝ) : Prop where
  anti : Antitone e
  left : ∀ t, ∃ ε > 0, ∀ s ∈ Ioc (t - ε) t, e s = e t
  low : ∃ a, ∀ t ≤ a, e t = E
  high : ∃ b, ∀ t, b ≤ t → e t = 0

def quantile (e : ℝ → ℝ) (h : ℝ) : ℝ := sSup {t | h ≤ e t}

theorem quantile_eq_of_superlevel_iff {e : ℝ → ℝ} {h a : ℝ} (ha : ∀ t, h ≤ e t ↔ t ≤ a) : quantile e h = a := by
  rw [quantile, show {t | h ≤ e t} = Iic a from Set.ext ha, csSup_Iic]

namespace IsTailProfile
variable {E F G : ℝ} {e e' f f' g g' : ℝ → ℝ}

theorem le (p : IsTailProfile E e) (t : ℝ) : e t ≤ E :=
  p.low.elim fun a ha => (p.anti (min_le_left t a)).trans_eq (ha _ (min_le_right t a))

theorem nonneg2 (p : IsTailProfile E e) (t : ℝ) : 0 ≤ e t :=
  p.high.elim fun b hb => (hb _ (le_max_right t b)).symm.le.trans (p.anti (le_max_left t b))

theorem total_nonneg2 (p : IsTailProfile E e) : 0 ≤ E :=
  p.low.elim fun a ha => (p.nonneg2 a).trans_eq (ha a le_rfl)

theorem le_quantile_iff (p : IsTailProfile E e) {h : ℝ} (hh : h ∈ Ioc 0 E) (t : ℝ) : t ≤ quantile e h ↔ h ≤ e t := by
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := And.intro p.low p.high
  have ne : {s | h ≤ e s}.Nonempty := ⟨a, hh.2.trans_eq (ha a le_rfl).symm⟩
  have bdd : BddAbove {s | h ≤ e s} :=
    ⟨b, fun s (hs : h ≤ e s) => not_lt.1 fun hbs => by linarith [hb s hbs.le, hh.1]⟩
  have mem : h ≤ e (quantile e h) := by
    obtain ⟨ε, hε, hc⟩ := p.left (quantile e h)
    obtain ⟨s, hs, lt⟩ := exists_lt_of_lt_csSup ne (sub_lt_self (quantile e h) hε)
    exact (hc s ⟨lt, le_csSup bdd hs⟩) ▸ hs
  exact ⟨fun ht => mem.trans (p.anti ht), fun ht => le_csSup bdd ht⟩

theorem quantile_antitone_on (p : IsTailProfile E e) : AntitoneOn (quantile e) (Ioc 0 E) := fun _ hh _ hh' le =>
  (p.le_quantile_iff hh _).2 (le.trans ((p.le_quantile_iff hh' _).1 le_rfl))

theorem quantile_aemeasurable (p : IsTailProfile E e) : AEMeasurable (quantile e) (volume.restrict (Ioc 0 E)) :=
  aemeasurable_restrict_of_antitoneOn measurableSet_Ioc p.quantile_antitone_on

theorem finite_bddAbove (p : IsTailProfile E e) : ∃ C, ∀ h ∈ Ioc 0 E, |quantile e h| ≤ C := by
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := And.intro p.low p.high
  refine ⟨max |a| |b|, fun h hh => abs_le.2 ⟨?_, ?_⟩⟩
  · linarith [(p.le_quantile_iff hh a).2 (hh.2.trans_eq (ha a le_rfl).symm), neg_abs_le a, le_max_left |a| |b|]
  · have : quantile e h < b := not_le.1 fun hbq => by linarith [hb _ hbq, hh.1, (p.le_quantile_iff hh _).1 le_rfl]
    linarith [le_abs_self b, le_max_right |a| |b|]

theorem integrable_on_quantile_mul (p : IsTailProfile E e) (p' : IsTailProfile E e') :
    IntegrableOn (fun h => quantile e h * quantile e' h) (Ioc 0 E) := by
  obtain ⟨⟨C, hC⟩, ⟨C', hC'⟩⟩ := And.intro p.finite_bddAbove p'.finite_bddAbove
  refine Integrable.of_bound (p.quantile_aemeasurable.mul p'.quantile_aemeasurable).aestronglyMeasurable (C * C')
    ((ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all _ fun h hh => ?_))
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul (hC h hh) (hC' h hh) (abs_nonneg _) ((abs_nonneg _).trans (hC h hh))

theorem interval_integrable_quantile_mul (p : IsTailProfile E e) (p' : IsTailProfile E e') :
    IntervalIntegrable (fun h => quantile e h * quantile e' h) volume 0 E :=
  (intervalIntegrable_iff_integrableOn_Ioc_of_le p.total_nonneg2).2 (p.integrable_on_quantile_mul p')

def extendedGroupLaw (E : ℝ) (e e' : ℝ → ℝ) : Measure (ℝ × ℝ) :=
  (volume.restrict (Ioc 0 E)).map fun h => (quantile e h, quantile e' h)

instance : IsFiniteMeasure (extendedGroupLaw E e e') := by unfold extendedGroupLaw; infer_instance
private theorem aemeasurable_quantile_pair (p : IsTailProfile E e) (p' : IsTailProfile E e') :
    AEMeasurable (fun h => (quantile e h, quantile e' h)) (volume.restrict (Ioc 0 E)) :=
  p.quantile_aemeasurable.prodMk p'.quantile_aemeasurable

theorem joint_measure_upper_rectangle (p : IsTailProfile E e) (p' : IsTailProfile E e') (s t : ℝ) :
    (extendedGroupLaw E e e').real (Ici s ×ˢ Ici t) = min (e s) (e' t) := by
  have hQuantilePreimageInter : (fun h => (quantile e h, quantile e' h)) ⁻¹' (Ici s ×ˢ Ici t) ∩ Ioc 0 E = Ioc 0 (min (e s) (e' t)) := by
    ext h
    simp only [mem_inter_iff, mem_preimage, mem_prod, mem_Ici, mem_Ioc, le_min_iff]
    exact ⟨fun ⟨⟨hs, ht⟩, h0, hE⟩ =>
        ⟨h0, (p.le_quantile_iff ⟨h0, hE⟩ s).1 hs, (p'.le_quantile_iff ⟨h0, hE⟩ t).1 ht⟩,
      fun ⟨h0, hs, ht⟩ => have hE := hs.trans (p.le s)
        ⟨⟨(p.le_quantile_iff ⟨h0, hE⟩ s).2 hs, (p'.le_quantile_iff ⟨h0, hE⟩ t).2 ht⟩, h0, hE⟩⟩
  rw [extendedGroupLaw, measureReal_def, Measure.map_apply_of_aemeasurable (aemeasurable_quantile_pair p p')
    (measurableSet_Ici.prod measurableSet_Ici), Measure.restrict_apply' measurableSet_Ioc, hQuantilePreimageInter,
    Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal (le_min (p.nonneg2 s) (p'.nonneg2 t))]

theorem integrable_law_iff (p : IsTailProfile E e) (p' : IsTailProfile E e') :
    Integrable (fun z : ℝ × ℝ => z.1 * z.2) (extendedGroupLaw E e e') :=
  (integrable_map_measure (by fun_prop : Continuous fun z : ℝ × ℝ => z.1 * z.2).aestronglyMeasurable
    (aemeasurable_quantile_pair p p')).2 (p.integrable_on_quantile_mul p')

theorem integral_law_eq_integral_comp (p : IsTailProfile E e) (p' : IsTailProfile E e') :
    ∫ z, z.1 * z.2 ∂extendedGroupLaw E e e' = ∫ h in (0 : ℝ)..E, quantile e h * quantile e' h := by
  rw [extendedGroupLaw, integral_map (aemeasurable_quantile_pair p p')
    (by fun_prop : Continuous fun z : ℝ × ℝ => z.1 * z.2).aestronglyMeasurable,
    intervalIntegral.integral_of_le p.total_nonneg2]

theorem integral_quantile_mul_add_of_min_add (hProfileE : IsTailProfile E e) (pe' : IsTailProfile E e') (pf : IsTailProfile F f) (pf' : IsTailProfile F f')
    (hProfileG : IsTailProfile G g) (hProfileGPrime : IsTailProfile G g') (h : ∀ s t, min (g s) (g' t) = min (e s) (e' t) + min (f s) (f' t)) :
    ∫ h in (0 : ℝ)..G, quantile g h * quantile g' h =
      (∫ h in (0 : ℝ)..E, quantile e h * quantile e' h) + ∫ h in (0 : ℝ)..F, quantile f h * quantile f' h := by
  have hl : extendedGroupLaw G g g' = extendedGroupLaw E e e' + extendedGroupLaw F f f' := Filtration2.measure_ext_Ici_prod_Ici fun s t => by
    rw [measureReal_add_apply, hProfileG.joint_measure_upper_rectangle hProfileGPrime, hProfileE.joint_measure_upper_rectangle pe', pf.joint_measure_upper_rectangle pf', h]
  rw [← hProfileG.integral_law_eq_integral_comp hProfileGPrime, ← hProfileE.integral_law_eq_integral_comp pe', ← pf.integral_law_eq_integral_comp pf', hl,
    integral_add_measure (hProfileE.integrable_law_iff pe') (pf.integrable_law_iff pf')]

theorem integral_quantile_sq_add (hProfileE : IsTailProfile E e) (pf : IsTailProfile F f) (hProfileG : IsTailProfile G g) (h : ∀ t, g t = e t + f t) :
    ∫ h in (0 : ℝ)..G, quantile g h * quantile g h =
      (∫ h in (0 : ℝ)..E, quantile e h * quantile e h) + ∫ h in (0 : ℝ)..F, quantile f h * quantile f h :=
  integral_quantile_mul_add_of_min_add hProfileE hProfileE pf pf hProfileG hProfileG fun s t => by
    rcases le_total s t with st | st
    · rw [min_eq_right (hProfileG.anti st), min_eq_right (hProfileE.anti st), min_eq_right (pf.anti st), h]
    · rw [min_eq_left (hProfileG.anti st), min_eq_left (hProfileE.anti st), min_eq_left (pf.anti st), h]

theorem profile_of_integral_quantile_sq_zero (p : IsTailProfile E e) (h : ∫ h in (0 : ℝ)..E, quantile e h * quantile e h = 0) :
    (∀ t, 0 < t → e t = 0) ∧ ∀ t ≤ 0, e t = E := by
  rw [intervalIntegral.integral_of_le p.total_nonneg2,
    integral_eq_zero_iff_of_nonneg (fun x => mul_self_nonneg _) (p.integrable_on_quantile_mul p)] at h
  have h := (ae_restrict_iff' measurableSet_Ioc).1 h
  have key : ∀ c d, 0 ≤ c → c < d → d ≤ E → ∃ x ∈ Ioc c d, quantile e x = 0 := fun c d hc hcd hd => by
    by_contra! hNonzero
    refine (ENNReal.ofReal_pos.2 (sub_pos.2 hcd)).ne' ((Real.volume_Ioc (a := c) (b := d)).symm.trans <|
      measure_mono_null (fun x hx => ?_) (ae_iff.1 h))
    simp only [mem_ofPred_eq, Pi.zero_apply, mul_self_eq_zero, not_imp]
    exact ⟨⟨hc.trans_lt hx.1, hx.2.trans hd⟩, hNonzero x hx⟩
  refine ⟨fun t ht => ?_, fun t ht => ?_⟩
  · by_contra hNonzero
    obtain ⟨x, hx, hq⟩ := key 0 (e t) le_rfl ((p.nonneg2 t).lt_of_ne' hNonzero) (p.le t)
    linarith [(p.le_quantile_iff ⟨hx.1, hx.2.trans (p.le t)⟩ t).2 hx.2]
  · by_contra hNonzero
    obtain ⟨x, hx, hq⟩ := key (e t) E (p.nonneg2 t) ((p.le t).lt_of_ne hNonzero) le_rfl
    linarith [not_le.1 ((p.le_quantile_iff ⟨(p.nonneg2 t).trans_lt hx.1, hx.2⟩ t).not.2 (not_le.2 hx.1))]

theorem integral_sub_sq_eq (p : IsTailProfile E e) (p' : IsTailProfile E e') (c : ℝ) :
    ∫ h in (0 : ℝ)..E, (c * quantile e h - quantile e' h) ^ 2 = c ^ 2 * (∫ h in (0 : ℝ)..E, quantile e h * quantile e h) +
      (∫ h in (0 : ℝ)..E, quantile e' h * quantile e' h) - 2 * c * ∫ h in (0 : ℝ)..E, quantile e h * quantile e' h := by
  have hq : (fun h => (c * quantile e h - quantile e' h) ^ 2) = fun h =>
      c ^ 2 * (quantile e h * quantile e h) + quantile e' h * quantile e' h - 2 * c * (quantile e h * quantile e' h) := by
    funext h
    ring
  have hScaledQuantileSqIntegrable := (p.interval_integrable_quantile_mul p).const_mul (c ^ 2)
  rw [hq, intervalIntegral.integral_sub (hScaledQuantileSqIntegrable.add (p'.interval_integrable_quantile_mul p'))
    ((p.interval_integrable_quantile_mul p').const_mul _), intervalIntegral.integral_add hScaledQuantileSqIntegrable (p'.interval_integrable_quantile_mul p'),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]

theorem integral_quantile_mul_sq_le (p : IsTailProfile E e) (p' : IsTailProfile E e') :
    (∫ h in (0 : ℝ)..E, quantile e h * quantile e' h) ^ 2 ≤
      (∫ h in (0 : ℝ)..E, quantile e h * quantile e h) * ∫ h in (0 : ℝ)..E, quantile e' h * quantile e' h := by
  have hd := discrim_le_zero (K := ℝ) (a := ∫ h in (0 : ℝ)..E, quantile e h * quantile e h)
    (b := -2 * ∫ h in (0 : ℝ)..E, quantile e h * quantile e' h) (c := ∫ h in (0 : ℝ)..E, quantile e' h * quantile e' h)
    fun c => by
      have := intervalIntegral.integral_nonneg (μ := volume) p.total_nonneg2
        fun h _ => sq_nonneg (c * quantile e h - quantile e' h)
      rw [p.integral_sub_sq_eq p' c] at this
      nlinarith [this]
  rw [discrim] at hd
  nlinarith [hd]

end IsTailProfile
end AuxiliaryTheory.PartitionQuantiles
