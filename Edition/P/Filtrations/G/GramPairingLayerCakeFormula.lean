/- Reading edition
Expresses the Gram pairing as an integral over levels of indicator pairings, using a
centered cut-out kernel and Fubini, and proves left continuity of step valuations along
with almost-everywhere equality criteria.
-/

module

public import P.Auxiliary.J.JointMeasureTranslationAndIndicators
public import P.Auxiliary.V.ValuedLatticeDistanceBasics

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.Filtration2.FiltrationGeometry
open MetricCone
variable {L : Type*} [CompleteValuedLattice L]

private def signedStep2 (s a : ℝ) : ℝ := (if a ≤ s then 1 else 0) - if a ≤ 0 then 1 else 0

private theorem signed_indicator_and_abs_eq (s : ℝ) :
    (signedStep2 s = fun a => (Ioc 0 s).indicator 1 a - (Ioc s 0).indicator 1 a) ∧
      ∀ a, |signedStep2 s a| = (Ioc 0 s).indicator 1 a + (Ioc s 0).indicator 1 a := by
  refine ⟨funext fun a => ?_, fun a => ?_⟩ <;>
    simp only [signedStep2, indicator_apply, mem_Ioc, Pi.one_apply] <;>
    rcases le_or_gt a 0 with h | h <;> rcases le_or_gt a s with h' | h' <;>
    simp [h, h', not_lt.2, not_le.2]

private theorem integrable_indicator_Ioc (a b : ℝ) : Integrable ((Ioc a b).indicator (1 : ℝ → ℝ)) :=
  (integrable_indicator_iff measurableSet_Ioc).2 <| integrableOn_const measure_Ioc_lt_top.ne

private theorem integral_indicator_Ioc (a b : ℝ) :
    ∫ t, (Ioc a b).indicator (1 : ℝ → ℝ) t = max (b - a) 0 := by
  rw [integral_indicator_one measurableSet_Ioc, Real.volume_real_Ioc]

private theorem integrable_signed_indicator2 (s : ℝ) : Integrable (signedStep2 s) := by
  rw [(signed_indicator_and_abs_eq s).1]; exact (integrable_indicator_Ioc _ _).sub (integrable_indicator_Ioc _ _)

private theorem integral_signedStep2 (s : ℝ) : ∫ a, signedStep2 s a = s := by
  rw [(signed_indicator_and_abs_eq s).1, integral_sub (integrable_indicator_Ioc _ _) (integrable_indicator_Ioc _ _), integral_indicator_Ioc,
    integral_indicator_Ioc, sub_zero, zero_sub, max_zero_sub_max_neg_zero_eq_self]

private theorem integral_abs_signedStep2 (s : ℝ) : ∫ a, |signedStep2 s a| = |s| := by
  simp only [(signed_indicator_and_abs_eq s).2]
  rw [integral_add (integrable_indicator_Ioc _ _) (integrable_indicator_Ioc _ _), integral_indicator_Ioc, integral_indicator_Ioc, sub_zero,
    zero_sub, max_zero_add_max_neg_zero_eq_abs_self]

private theorem integrable_signedStep_mul (x y : Filtration2 L) :
    Integrable (fun q : (ℝ × ℝ) × ℝ => signedStep2 q.1.1 q.2 * q.1.2) ((jointMeasure x y).prod volume) := by
  have hm : Measurable fun q : (ℝ × ℝ) × ℝ => signedStep2 q.1.1 q.2 * q.1.2 :=
    ((Measurable.ite (measurableSet_le measurable_snd measurable_fst.fst) measurable_const
      measurable_const).sub (Measurable.ite (measurableSet_le measurable_snd measurable_const)
      measurable_const measurable_const)).mul measurable_fst.snd
  refine (integrable_prod_iff hm.aestronglyMeasurable).2
    ⟨ae_of_all _ fun p => (integrable_signed_indicator2 p.1).mul_const p.2, ?_⟩
  refine (integrable_fst_mul_snd x y).abs.congr (ae_of_all _ fun p => ?_)
  simp only [norm_mul, Real.norm_eq_abs, integral_mul_const, integral_abs_signedStep2, abs_mul]

private theorem gram_boolIndicator_eq_integral (x y : Filtration2 L) (a : ℝ) :
    pairing2 (indicator2 (x.step a)) y - (if a ≤ 0 then y.mean2 else 0) = ∫ p, signedStep2 p.1 a * p.2 ∂jointMeasure x y := by
  have h1 : Integrable (fun p : ℝ × ℝ => if a ≤ p.1 then p.2 else 0) (jointMeasure x y) := by
    refine ((integrable_snd x y).indicator
      (measurableSet_le (measurable_const (a := a)) measurable_fst)).congr
      (ae_of_all _ fun p => ?_)
    simp only [indicator_apply, mem_ofPred_eq]
  have h2 : Integrable (fun p : ℝ × ℝ => if a ≤ 0 then p.2 else 0) (jointMeasure x y) := by
    split_ifs
    exacts [integrable_snd x y, integrable_zero _ _ _]
  have : ∀ p : ℝ × ℝ,
      signedStep2 p.1 a * p.2 = (if a ≤ p.1 then p.2 else 0) - if a ≤ 0 then p.2 else 0 := by
    intro p; unfold signedStep2; split_ifs <;> ring
  rw [integral_congr_ae (ae_of_all _ this), integral_sub h1 h2, inner_indicator_step_eq_integral, degree_eq_integral_snd x y]
  split_ifs <;> simp

theorem integrable_centered_inner_step (x y : Filtration2 L) :
    Integrable fun a => pairing2 (indicator2 (x.step a)) y - if a ≤ 0 then y.mean2 else 0 :=
  (integrable_signedStep_mul x y).integral_prod_right.congr (ae_of_all _ fun a => (gram_boolIndicator_eq_integral x y a).symm)

theorem inner_eq_integral_centered_step (x y : Filtration2 L) :
    pairing2 x y = ∫ a, (pairing2 (indicator2 (x.step a)) y - if a ≤ 0 then y.mean2 else 0) := by
  calc pairing2 x y = ∫ p, p.1 * p.2 ∂jointMeasure x y := inner_eq_integral_mul x y
    _ = ∫ p, (∫ a, signedStep2 p.1 a * p.2) ∂jointMeasure x y := by
        refine integral_congr_ae (ae_of_all _ fun p => ?_)
        simp only [integral_mul_const, integral_signedStep2]
    _ = ∫ a, ∫ p, signedStep2 p.1 a * p.2 ∂jointMeasure x y := integral_integral_swap (integrable_signedStep_mul x y)
    _ = _ := integral_congr_ae (ae_of_all _ fun a => (gram_boolIndicator_eq_integral x y a).symm)

theorem integrable_centered_val_inf_step (S : L) (x : Filtration2 L) :
    Integrable fun a => val (S ⊓ x.step a) - if a ≤ 0 then val S else 0 := by
  simpa only [inner_indicator_indicator, degree_indicator, inf_comm] using integrable_centered_inner_step x (indicator2 S)

theorem inner_indicator_eq_integral (S : L) (x : Filtration2 L) :
    pairing2 (indicator2 S) x = ∫ a, (val (S ⊓ x.step a) - if a ≤ 0 then val S else 0) := by
  rw [inner_comm, inner_eq_integral_centered_step]
  simp only [inner_indicator_indicator, degree_indicator, inf_comm]

theorem dist_indicator_sq (S T : L) : dist (indicator2 S) (indicator2 T) ^ 2 = ValuedLattice.dist2 S T := by
  have h := inner_indicator_indicator S T
  simp only [MetricCone.pairing2] at h
  rw [ValuedLattice.dist_eq_val_sub_two_inf]
  linarith [norm_indicator_sq S, norm_indicator_sq T]

private theorem exists_lt_val_step_lt (x : Filtration2 L) (a : ℝ) {u : ℝ} (hu : val (x.step a) < u) :
    ∃ b < a, val (x.step b) < u := by
  obtain ⟨c, hc, hlim⟩ := ValuedLattice.down (fun n : ℕ => x.step (a - 1 / ((n : ℝ) + 1)))
    (fun m n h => x.anti (by gcongr)) ⟨0, by rintro _ ⟨n, rfl⟩; exact val_nonneg _⟩
  have hca : c ≤ x.step a := by
    rw [x.left a]
    refine le_iInf₂ fun b hb => ?_
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 (mem_Iio.1 hb))
    exact (hc n).trans (x.anti (by linarith))
  obtain ⟨n, hn⟩ := (hlim.eventually (gt_mem_nhds ((val_mono hca).trans_lt hu))).exists
  exact ⟨_, by simp only [sub_lt_self_iff]; positivity, hn⟩

theorem tendsto_val_step_left (x : Filtration2 L) (a : ℝ) :
    Tendsto (fun b => val (x.step b)) (𝓝[<] a) (𝓝 (val (x.step a))) := by
  refine tendsto_order.2 ⟨fun u hu => eventually_nhdsWithin_of_forall fun b hb =>
    hu.trans_le (val_mono (x.anti (le_of_lt hb))), fun u hu => ?_⟩
  obtain ⟨b, hb, hbu⟩ := exists_lt_val_step_lt x a hu
  filter_upwards [Ioo_mem_nhdsLT hb] with c hc using (val_mono (x.anti hc.1.le)).trans_lt hbu

theorem tendsto_indicator_step_left (x : Filtration2 L) (a : ℝ) :
    Tendsto (fun b => indicator2 (x.step b)) (𝓝[<] a) (𝓝 (indicator2 (x.step a))) := by
  rw [tendsto_iff_dist_tendsto_zero]
  have h := ((tendsto_val_step_left x a).sub_const (val (x.step a))).sqrt
  rw [sub_self, Real.sqrt_zero] at h
  refine h.congr' (eventually_nhdsWithin_of_forall fun b hb => ?_)
  have hle : x.step a ≤ x.step b := x.anti hb.le
  dsimp only
  rw [← Real.sqrt_sq (dist_nonneg (x := indicator2 (x.step b))), dist_indicator_sq, ValuedLattice.dist2,
    sup_eq_left.2 hle, inf_eq_right.2 hle]

theorem tendsto_gram_indicator_step_left (x y : Filtration2 L) (a : ℝ) :
    Tendsto (fun b => pairing2 (indicator2 (x.step b)) y) (𝓝[<] a) (𝓝 (pairing2 (indicator2 (x.step a)) y)) := by
  have h := tendsto_indicator_step_left x a
  simp only [MetricCone.pairing2, MetricCone.norm2]
  exact ((((h.dist tendsto_const_nhds).pow 2).add tendsto_const_nhds).sub
    ((h.dist tendsto_const_nhds).pow 2)).div_const 2

theorem tendsto_val_inf_step_left (S : L) (x : Filtration2 L) (a : ℝ) :
    Tendsto (fun b => val (S ⊓ x.step b)) (𝓝[<] a) (𝓝 (val (S ⊓ x.step a))) := by
  simpa only [inner_indicator_indicator, inf_comm] using tendsto_gram_indicator_step_left x (indicator2 S) a

theorem le_of_ae_le_of_tendsto_left {f g : ℝ → ℝ} {a u v : ℝ} (ae : ∀ᵐ b, b < a → f b ≤ g b)
    (hf : Tendsto f (𝓝[<] a) (𝓝 u)) (hg : Tendsto g (𝓝[<] a) (𝓝 v)) : u ≤ v := by
  by_contra! h
  obtain ⟨m, hvm, hmLt⟩ := exists_between h
  obtain ⟨l, hl, hsub⟩ := mem_nhdsLT_iff_exists_Ioo_subset.1
    ((hg.eventually (gt_mem_nhds hvm)).and (hf.eventually (lt_mem_nhds hmLt)))
  have := ae_restrict_neBot.2 (by simp [Real.volume_Ioo, mem_Iio.1 hl] : volume (Ioo l a) ≠ 0)
  obtain ⟨b, hb, hfg⟩ := ((ae_restrict_mem (μ := volume) (measurableSet_Ioo (a := l) (b := a))).and
    (ae_restrict_of_ae ae)).exists
  exact ((hsub hb).1.trans (hsub hb).2).not_ge (hfg hb.2)

theorem eq_of_ae_eq_of_tendsto_left {f g : ℝ → ℝ} (ae : f =ᵐ[volume] g) {a : ℝ}
    (hf : Tendsto f (𝓝[<] a) (𝓝 (f a))) (hg : Tendsto g (𝓝[<] a) (𝓝 (g a))) : f a = g a :=
  le_antisymm (le_of_ae_le_of_tendsto_left (ae.mono fun _ h _ => h.le) hf hg)
    (le_of_ae_le_of_tendsto_left (ae.mono fun _ h _ => h.ge) hg hf)

theorem ae_eq_of_ae_le_integral_ge {f g : ℝ → ℝ} (hf : Integrable f) (hg : Integrable g)
    (le : ∀ᵐ a, f a ≤ g a)
    (h : ∫ a, g a ≤ ∫ a, f a) : f =ᵐ[volume] g :=
  (integral_eq_iff_of_ae_le hf hg le).1 (le_antisymm (integral_mono_ae hf hg le) h)

theorem integratedDegree_eq_integral_of_int {deg : L → ℝ} {x : Filtration2 L}
    (int : Integrable fun a => deg (x.step a) - if a ≤ 0 then deg ⊤ else 0) :
    integratedDegree deg x = ∫ a, (deg (x.step a) - if a ≤ 0 then deg ⊤ else 0) := by
  rw [integratedDegree, ← integral_add_compl measurableSet_Ioi int, compl_Ioi]
  congr 1
  · exact setIntegral_congr_fun measurableSet_Ioi fun a ha => by simp [not_le.2 (mem_Ioi.1 ha)]
  · exact setIntegral_congr_fun measurableSet_Iic fun a ha => by simp [mem_Iic.1 ha]

theorem inner_indicator_top (x : Filtration2 L) : pairing2 (indicator2 ⊤) x = x.mean2 := by
  rw [indicator_top, inner_const_left, one_mul]

theorem inner_eq_indicator_extension (z x : Filtration2 L) : pairing2 z x = integratedDegree (fun S => pairing2 (indicator2 S) x) z := by
  have h := integratedDegree_eq_integral_of_int (deg := fun S => pairing2 (indicator2 S) x) (x := z)
    (by simpa only [inner_indicator_top] using integrable_centered_inner_step z x)
  simp only [inner_indicator_top] at h
  rw [h, inner_eq_integral_centered_step]

end AuxiliaryTheory.Filtration2.FiltrationGeometry
