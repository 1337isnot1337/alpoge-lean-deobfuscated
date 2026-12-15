/- Reading edition
Defines Lipschitz envelopes of lower semicontinuous submodular functions on lattices and
proves they increase to the original function. The integrals of such functions over
filtration steps are shown to be subadditive.
-/

module

public import P.PrimeCoordinates.B.BoundedFiltrationsDiscretizationAndIntegrals

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates
open MetricCone Filtration2 ValuedLattice
variable {L : Type*} [CompleteValuedLattice L]
structure LowerSemiSubmodular (D : L → ℝ≥0∞) : Prop where
  bot : D ⊥ = 0
  top : D ⊤ = 0
  sub : ∀ x y, D (x ⊔ y) + D (x ⊓ y) ≤ D x + D y
  hLowerSemicont2 : ∀ (x : ℕ → L) (y : L) (c : ℝ≥0∞), Tendsto (fun i => dist2 (x i) y) atTop (𝓝 0) →
    (∀ i, D (x i) ≤ c) → D y ≤ c
structure LipschitzSubmodular (N : ℝ) (f : L → ℝ) : Prop where
  bot : f ⊥ = 0
  top : f ⊤ = 0
  sub : ∀ x y, f (x ⊔ y) + f (x ⊓ y) ≤ f x + f y
  distBound2 : ∀ x y, f x - f y ≤ N * dist2 x y
namespace LipschitzSubmodular
variable {N : ℝ} {f : L → ℝ} {x y : Filtration2 L} {R : ℝ}
private theorem antitone_add_val_step (hf : LipschitzSubmodular N f) (x : Filtration2 L) :
    Antitone fun a => f (x.step a) + N * val (x.step a) := fun a b h => by
  have := hf.distBound2 (x.step b) (x.step a)
  rw [valDist_of_le (x.anti h)] at this
  linarith
theorem measurable_comp_step (hf : LipschitzSubmodular N f) (x : Filtration2 L) : Measurable fun a => f (x.step a) := by
  convert (hf.antitone_add_val_step x).measurable.sub
    ((Antitone.measurable fun _ _ h => ValuedLattice.val_mono (x.anti h)).const_mul N) using 1
  ext; simp
theorem intervalIntegrable_step (hf : LipschitzSubmodular N f) (x : Filtration2 L) (a b : ℝ) :
    IntervalIntegrable (fun c => f (x.step c)) volume a b := by
  convert ((hf.antitone_add_val_step x).intervalIntegrable (a := a) (b := b)).sub
    ((intervalIntegrable_val_step x a b).const_mul N) using 1
  ext; simp
theorem support_step_subset_Ioc (hf : LipschitzSubmodular N f) (hx : IsBoundedBy x R) :
    (Function.support fun a => f (x.step a)) ⊆ Ioc (-R) R := fun a ha =>
  ⟨lt_of_not_ge fun h => ha (by simp [hx.step_eq_top_of_le_neg h, hf.top]),
    le_of_not_gt fun h => ha (by simp [hx.2 a h, hf.bot])⟩
theorem integrable_step (hf : LipschitzSubmodular N f) (hx : IsBoundedBy x R) : Integrable fun a => f (x.step a) :=
  (integrableOn_iff_integrable_of_support_subset (hf.support_step_subset_Ioc hx)).1
    (hf.intervalIntegrable_step x (-R) R).1
private theorem integratedDegree_neg_eq (hf : LipschitzSubmodular N f) (hx : IsBoundedBy x R) :
    integratedDegree (fun S => -f S) x = -∫ a, f (x.step a) := by
  have hi := hf.integrable_step hx
  rw [integratedDegree, ← intervalIntegral.integral_Iic_add_Ioi (b := 0) hi.integrableOn hi.integrableOn]
  simp [hf.top, integral_neg, add_comm]
private theorem abs_integral_sub_le_of_le (hf : LipschitzSubmodular N f) (hN : 0 ≤ N) (hm : mass2 L = 1)
    (hx : IsBoundedBy x R) (hy : IsBoundedBy y R) (h : ∀ a, x.step a ≤ y.step a) :
    |(∫ a, f (x.step a)) - ∫ a, f (y.step a)| ≤ N * dist y x := by
  have hR := hx.nonneg2 hm
  have e : ∀ z : Filtration2 L, IsBoundedBy z R → ∫ a, f (z.step a) = ∫ a in -R..R, f (z.step a) := by
    intro z hz
    rw [intervalIntegral.integral_of_le (by linarith),
      setIntegral_eq_integral_of_forall_compl_eq_zero fun a ha =>
        Function.notMem_support.1 fun h' => ha (hf.support_step_subset_Ioc hz h')]
  rw [e x hx, e y hy, ← intervalIntegral.integral_sub (hf.intervalIntegrable_step x _ _)
    (hf.intervalIntegrable_step y _ _)]
  have hI := (hf.intervalIntegrable_step x (-R) R).sub (hf.intervalIntegrable_step y (-R) R)
  have hV := ((intervalIntegrable_val_step y (-R) R).sub
    (intervalIntegrable_val_step x _ _)).const_mul N
  calc _ ≤ ∫ a in -R..R, N * (val (y.step a) - val (x.step a)) := by
        refine (intervalIntegral.abs_integral_le_integral_abs (by linarith)).trans
          (intervalIntegral.integral_mono_on (by linarith) hI.abs hV fun a _ => ?_)
        have h₂ := hf.distBound2 (y.step a) (x.step a)
        rw [valDist_comm] at h₂
        rw [← valDist_of_le (h a), abs_le]
        constructor <;> linarith [hf.distBound2 (x.step a) (y.step a)]
    _ ≤ N * dist y x := by
        rw [intervalIntegral.integral_const_mul]
        exact mul_le_mul_of_nonneg_left (integral_val_step_sub_le_dist hm hR hx hy) hN
theorem integral_add_le (hf : LipschitzSubmodular N f) (hN : 0 ≤ N) (hm : mass2 L = 1) (hx : IsBoundedBy x R)
    (hy : IsBoundedBy y R) :
    ∫ a, f ((x ⊞₂ y).step a) ≤ (∫ a, f (x.step a)) + ∫ a, f (y.step a) := by
  have hR := hx.nonneg2 hm
  have key : ∀ δ (hδ : 0 < δ), ∫ a, f ((x ⊞₂ y).step a) ≤
      (∫ a, f (x.step a)) + (∫ a, f (y.step a)) + 4 * N * δ := fun δ hδ => by
    have hxDisc := hx.discretize hδ; have hyDisc := hy.discretize hδ
    have hc := integratedDegree_box_ge (fun S => -f S) (by simp [hf.bot])
      (fun a b => by linarith [hf.sub a b]) (hx.finite_range_discretize hδ) (hy.finite_range_discretize hδ)
    rw [integratedDegree_neg_eq hf hxDisc, integratedDegree_neg_eq hf hyDisc, integratedDegree_neg_eq hf (hxDisc.box_same_radius hyDisc)] at hc
    have d : ∀ z : Filtration2 L, N * dist z (z.discretize δ 0 hδ) ≤ N * δ := fun z =>
      mul_le_mul_of_nonneg_left (by simpa [hm] using dist_discretize_le hδ z) hN
    have e₁ := hf.abs_integral_sub_le_of_le hN hm hxDisc (hx.of_radius_le (by linarith)) (discretize_step_le hδ x)
    have e₂ := hf.abs_integral_sub_le_of_le hN hm hyDisc (hy.of_radius_le (by linarith)) (discretize_step_le hδ y)
    have e₃ := hf.abs_integral_sub_le_of_le hN hm (hxDisc.box_same_radius hyDisc) ((hx.box_same_radius hy).of_radius_le (by linarith))
      (box_step_mono (discretize_step_le hδ x) (discretize_step_le hδ y))
    have d₃ := mul_le_mul_of_nonneg_left (dist_box_eq_of_compatible x y (x.discretize δ 0 hδ) (y.discretize δ 0 hδ)) hN
    rw [abs_le] at e₁ e₂ e₃
    linarith [d x, d y]
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨δ, hδ, h⟩ := exists_pos_mul_lt hε (4 * N)
  linarith [key δ hδ]
end LipschitzSubmodular
def lipschitzEnvelope (D : L → ℝ≥0∞) (N : ℕ) (x : L) : ℝ≥0∞ := ⨅ y, D y + ENNReal.ofReal (N * dist2 x y)
theorem lipschitzEnvelope_le (D : L → ℝ≥0∞) (N : ℕ) (x : L) : lipschitzEnvelope D N x ≤ D x :=
  (iInf_le (fun y => D y + ENNReal.ofReal (N * dist2 x y)) x).trans (by simp [valDist_self])
theorem lipschitzEnvelope_monotone (D : L → ℝ≥0∞) (x : L) : Monotone fun N => lipschitzEnvelope D N x := fun _ _ h =>
  iInf_mono fun y => add_le_add le_rfl
    (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (Nat.cast_le.2 h) (valDist_nonneg x y)))
theorem lipschitzEnvelope_le_add_dist (D : L → ℝ≥0∞) (N : ℕ) (x x' : L) :
    lipschitzEnvelope D N x ≤ lipschitzEnvelope D N x' + ENNReal.ofReal (N * dist2 x x') := by
  rw [lipschitzEnvelope, lipschitzEnvelope, ENNReal.iInf_add]
  refine iInf_mono fun y => ?_
  rw [add_assoc]
  refine add_le_add le_rfl ((ENNReal.ofReal_le_ofReal ?_).trans ENNReal.ofReal_add_le)
  rw [← mul_add]; exact mul_le_mul_of_nonneg_left (by linarith [valDist_triangle x x' y]) N.cast_nonneg
namespace LowerSemiSubmodular
variable {D : L → ℝ≥0∞}
theorem lipschitzEnvelope_ne_top (hD : LowerSemiSubmodular D) (N : ℕ) (x : L) : lipschitzEnvelope D N x ≠ ∞ :=
  ne_top_of_le_ne_top (by rw [hD.bot, zero_add]; exact ENNReal.ofReal_ne_top)
    (iInf_le (fun y => D y + ENNReal.ofReal (N * dist2 x y)) ⊥)
private theorem lipschitzEnvelope_submodular (hD : LowerSemiSubmodular D) (N : ℕ) (x x' : L) :
    lipschitzEnvelope D N (x ⊔ x') + lipschitzEnvelope D N (x ⊓ x') ≤ lipschitzEnvelope D N x + lipschitzEnvelope D N x' := by
  refine ENNReal.le_iInf_add_iInf fun y y' =>
    (add_le_add (iInf_le _ (y ⊔ y')) (iInf_le _ (y ⊓ y'))).trans ?_
  rw [add_add_add_comm, add_add_add_comm (D y), ← ENNReal.ofReal_add
    (mul_nonneg N.cast_nonneg (valDist_nonneg _ _)) (mul_nonneg N.cast_nonneg (valDist_nonneg _ _)),
    ← mul_add]
  refine add_le_add (hD.sub y y') ((ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
    (dist_sup_inf_le_add x y x' y') N.cast_nonneg)).trans ?_)
  rw [mul_add]; exact ENNReal.ofReal_add_le
theorem lipschitzEnvelope_lipschitzSubmodular (hD : LowerSemiSubmodular D) (N : ℕ) : LipschitzSubmodular N fun x => (lipschitzEnvelope D N x).toReal where
  bot := by simp only [le_zero_iff.1 ((lipschitzEnvelope_le D N ⊥).trans_eq hD.bot), ENNReal.toReal_zero]
  top := by simp only [le_zero_iff.1 ((lipschitzEnvelope_le D N ⊤).trans_eq hD.top), ENNReal.toReal_zero]
  sub a b := by
    have t := hD.lipschitzEnvelope_ne_top N
    rw [← ENNReal.toReal_add (t _) (t _)]
    exact ENNReal.toReal_le_add (hD.lipschitzEnvelope_submodular N a b) (t _) (t _)
  distBound2 a b := by
    have h := ENNReal.toReal_le_add (lipschitzEnvelope_le_add_dist D N a b) (hD.lipschitzEnvelope_ne_top N b)
      ENNReal.ofReal_ne_top
    rw [ENNReal.toReal_ofReal (mul_nonneg N.cast_nonneg (valDist_nonneg a b))] at h
    linarith
theorem iSup_lipschitzEnvelope_eq (hD : LowerSemiSubmodular D) (x : L) : ⨆ N, lipschitzEnvelope D N x = D x := by
  set c := ⨆ N, lipschitzEnvelope D N x
  refine le_antisymm (iSup_le fun N => lipschitzEnvelope_le D N x)
    (ENNReal.le_of_forall_pos_le_add fun ε hε hc => ?_)
  have := fun N : ℕ => iInf_lt_iff.1 ((le_iSup (fun N => lipschitzEnvelope D N x) N).trans_lt
    (ENNReal.lt_add_right hc.ne (ENNReal.coe_ne_zero.2 hε.ne')))
  choose y hy using this
  refine hD.hLowerSemicont2 y x _ ?_ fun N => le_self_add.trans (hy N).le
  refine squeeze_zero' (Eventually.of_forall fun N => valDist_nonneg _ _) ?_
    (tendsto_const_div_atTop_nhds_zero_nat (c + ε).toReal)
  filter_upwards [eventually_gt_atTop 0] with N hN
  have h := (ENNReal.ofReal_lt_iff_lt_toReal (mul_nonneg N.cast_nonneg (valDist_nonneg _ _))
    (ENNReal.add_ne_top.2 ⟨hc.ne, ENNReal.coe_ne_top⟩)).1
    (le_add_self.trans_lt (hy N))
  rw [valDist_comm, le_div_iff₀ (by positivity)]
  linarith
private theorem measurable_lipschitzEnvelope_step (hD : LowerSemiSubmodular D) (N : ℕ) (x : Filtration2 L) :
    Measurable fun a => lipschitzEnvelope D N (x.step a) := by
  simpa [ENNReal.ofReal_toReal, hD.lipschitzEnvelope_ne_top] using
    ((hD.lipschitzEnvelope_lipschitzSubmodular N).measurable_comp_step x).ennreal_ofReal
theorem measurable_comp_step (hD : LowerSemiSubmodular D) (x : Filtration2 L) : Measurable fun a => D (x.step a) := by
  simpa only [hD.iSup_lipschitzEnvelope_eq] using Measurable.iSup fun N => hD.measurable_lipschitzEnvelope_step N x
private theorem lintegral_lipschitzEnvelope_eq_ofReal (hD : LowerSemiSubmodular D) (N : ℕ) {x : Filtration2 L} {R : ℝ} (hx : IsBoundedBy x R) :
    ∫⁻ a, lipschitzEnvelope D N (x.step a) = ENNReal.ofReal (∫ a, (lipschitzEnvelope D N (x.step a)).toReal) := by
  rw [ofReal_integral_eq_lintegral_ofReal ((hD.lipschitzEnvelope_lipschitzSubmodular N).integrable_step hx)
    (ae_of_all _ fun _ => ENNReal.toReal_nonneg)]
  simp [ENNReal.ofReal_toReal, hD.lipschitzEnvelope_ne_top]
theorem lintegral_add_le (hD : LowerSemiSubmodular D) (hm : mass2 L = 1) {x y : Filtration2 L} {R : ℝ}
    (hx : IsBoundedBy x R) (hy : IsBoundedBy y R) :
    ∫⁻ a, D ((x ⊞₂ y).step a) ≤ (∫⁻ a, D (x.step a)) + ∫⁻ a, D (y.step a) := by
  have e : ∀ z : Filtration2 L, ∫⁻ a, D (z.step a) = ⨆ N, ∫⁻ a, lipschitzEnvelope D N (z.step a) := fun z => by
    simp_rw [← hD.iSup_lipschitzEnvelope_eq]
    exact lintegral_iSup (fun N => hD.measurable_lipschitzEnvelope_step N z) fun N M h a => lipschitzEnvelope_monotone D _ h
  rw [e, e, e]
  refine iSup_le fun N => le_trans ?_ (add_le_add (le_iSup _ N) (le_iSup _ N))
  rw [hD.lintegral_lipschitzEnvelope_eq_ofReal N (hx.box_same_radius hy), hD.lintegral_lipschitzEnvelope_eq_ofReal N hx, hD.lintegral_lipschitzEnvelope_eq_ofReal N hy]
  exact (ENNReal.ofReal_le_ofReal
    ((hD.lipschitzEnvelope_lipschitzSubmodular N).integral_add_le (Nat.cast_nonneg N) hm hx hy)).trans ENNReal.ofReal_add_le
end LowerSemiSubmodular

end AuxiliaryTheory.PrimeCoordinates
