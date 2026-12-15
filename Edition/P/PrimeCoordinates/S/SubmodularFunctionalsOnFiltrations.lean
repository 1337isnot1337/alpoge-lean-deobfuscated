/- Reading edition
Introduces submodular lattice functionals vanishing at ⊥ and ⊤, proves integrability and
subadditivity of their integrals along filtration steps, and approximates lower
semicontinuous ones by Lipschitz inf-convolution envelopes.
-/

module

public import P.PrimeCoordinates.B.BoundedFiltrationIntegralEstimates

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
  lowerSemicontinuous : ∀ (x : ℕ → L) (y : L) (c : ℝ≥0∞), Tendsto (fun i => dist2 (x i) y) atTop (𝓝 0) → (∀ i, D (x i) ≤ c) → D y ≤ c

structure LipschitzSubmodular (N : ℝ) (f : L → ℝ) : Prop where
  bot : f ⊥ = 0
  top : f ⊤ = 0
  sub : ∀ x y, f (x ⊔ y) + f (x ⊓ y) ≤ f x + f y
  distBound2 : ∀ x y, f x - f y ≤ N * dist2 x y

namespace LipschitzSubmodular
variable {N : ℝ} {f : L → ℝ} {x y : Filtration2 L} {R : ℝ}

private theorem antitone_add_val_step (hf : LipschitzSubmodular N f) (x : Filtration2 L) : Antitone fun a => f (x.step a) + N * val (x.step a) := by
  intro a b hab
  have h := hf.distBound2 (x.step b) (x.step a)
  rw [valDist_of_le (x.anti hab)] at h
  dsimp only
  linarith

private theorem antitone_val_step (x : Filtration2 L) : Antitone fun a => val (x.step a) := fun _ _ h =>
  ValuedLattice.val_mono (x.anti h)

theorem measurable_comp_step (hf : LipschitzSubmodular N f) (x : Filtration2 L) : Measurable fun a => f (x.step a) := by
  simpa using (hf.antitone_add_val_step x).measurable.fun_sub ((antitone_val_step x).measurable.const_mul N)

theorem intervalIntegrable_step (hf : LipschitzSubmodular N f) (x : Filtration2 L) (a b : ℝ) :
    IntervalIntegrable (fun c => f (x.step c)) volume a b := by
  simpa using (hf.antitone_add_val_step x).intervalIntegrable.sub ((intervalIntegrable_val_step x a b).const_mul N)

theorem support_step_subset_Ioc (hf : LipschitzSubmodular N f) (hx : IsBoundedBy x R) : (Function.support fun a => f (x.step a)) ⊆ Ioc (-R) R := by
  intro a ha
  refine ⟨lt_of_not_ge fun h => ha ?_, le_of_not_gt fun h => ha ?_⟩
  · simp only [hx.step_eq_top_of_le_neg h, hf.top]
  · simp only [hx.2 a h, hf.bot]

theorem integrable_centered_step (hf : LipschitzSubmodular N f) (hx : IsBoundedBy x R) : Integrable fun a => f (x.step a) :=
  (integrableOn_iff_integrable_of_support_subset (hf.support_step_subset_Ioc hx)).1 (hf.intervalIntegrable_step x (-R) R).1

private theorem integratedDegree_neg_eq (hf : LipschitzSubmodular N f) (hx : IsBoundedBy x R) :
    integratedDegree (fun S => -f S) x = -∫ a, f (x.step a) := by
  simp only [integratedDegree, hf.top, neg_zero, sub_zero, integral_neg]
  rw [← neg_add, add_comm, intervalIntegral.integral_Iic_add_Ioi (hf.integrable_centered_step hx).integrableOn
    (hf.integrable_centered_step hx).integrableOn]

private theorem abs_integral_sub_le_of_le (hf : LipschitzSubmodular N f) (hN : 0 ≤ N) (hm : mass2 L = 1) (hx : IsBoundedBy x R)
    (hy : IsBoundedBy y R) (h : ∀ a, x.step a ≤ y.step a) :
    |(∫ a, f (x.step a)) - ∫ a, f (y.step a)| ≤ N * dist y x := by
  have hR : -R ≤ R := by linarith [hx.nonneg2 hm]
  have hi := (intervalIntegrable_val_step y (-R) R).sub (intervalIntegrable_val_step x (-R) R)
  rw [← intervalIntegral.integral_eq_integral_of_support_subset (hf.support_step_subset_Ioc hx),
    ← intervalIntegral.integral_eq_integral_of_support_subset (hf.support_step_subset_Ioc hy),
    ← intervalIntegral.integral_sub (hf.intervalIntegrable_step x _ _) (hf.intervalIntegrable_step y _ _)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (integral_val_step_sub_le_dist hm (hx.nonneg2 hm) hx hy) hN)
  rw [← intervalIntegral.integral_const_mul, ← Real.norm_eq_abs]
  refine intervalIntegral.norm_integral_le_of_norm_le hR (ae_of_all _ fun a _ => ?_) (hi.const_mul N)
  have h₁ := hf.distBound2 (x.step a) (y.step a)
  have h₂ := hf.distBound2 (y.step a) (x.step a)
  rw [valDist_comm] at h₂
  rw [valDist_of_le (h a)] at h₁ h₂
  exact abs_le.2 ⟨by linarith, h₁⟩

theorem integral_add_le (hf : LipschitzSubmodular N f) (hN : 0 ≤ N) (hm : mass2 L = 1) (hx : IsBoundedBy x R) (hy : IsBoundedBy y R) :
    ∫ a, f ((x ⊞₂ y).step a) ≤ (∫ a, f (x.step a)) + ∫ a, f (y.step a) := by
  have hR := hx.nonneg2 hm
  have key : ∀ δ > 0, ∫ a, f ((x ⊞₂ y).step a) ≤ (∫ a, f (x.step a)) + (∫ a, f (y.step a)) + 4 * N * δ := by
    intro δ hδ
    have hx' := hx.discretize hδ
    have hy' := hy.discretize hδ
    have fin := integratedDegree_box_ge (fun S => -f S) (by simp [hf.bot]) (fun a b => by linarith [hf.sub a b])
      (hx.finite_range_discretize hδ) (hy.finite_range_discretize hδ)
    rw [hf.integratedDegree_neg_eq hx', hf.integratedDegree_neg_eq hy', hf.integratedDegree_neg_eq (hx'.box_same_radius hy')] at fin
    have hxDistDiscretize : dist x (x.discretize δ 0 hδ) ≤ δ := by simpa [hm] using dist_discretize_le (θ := 0) hδ x
    have hyDistDiscretize : dist y (y.discretize δ 0 hδ) ≤ δ := by simpa [hm] using dist_discretize_le (θ := 0) hδ y
    have hDistSumBound := (dist_box_eq_of_compatible x y _ _).trans (add_le_add hxDistDiscretize hyDistDiscretize)
    have ex := hf.abs_integral_sub_le_of_le hN hm hx' (hx.of_radius_le (by linarith)) (discretize_step_le hδ x)
    have hyIntegralBound := hf.abs_integral_sub_le_of_le hN hm hy' (hy.of_radius_le (by linarith)) (discretize_step_le hδ y)
    have hBoxIntegralBound := hf.abs_integral_sub_le_of_le hN hm (hx'.box_same_radius hy') ((hx.box_same_radius hy).of_radius_le (by linarith))
      (box_step_mono (discretize_step_le hδ x) (discretize_step_le hδ y))
    linarith [(abs_le.1 ex).2, (abs_le.1 hyIntegralBound).2, (abs_le.1 hBoxIntegralBound).1, mul_le_mul_of_nonneg_left hxDistDiscretize hN,
      mul_le_mul_of_nonneg_left hyDistDiscretize hN, mul_le_mul_of_nonneg_left hDistSumBound hN]
  refine le_of_forall_pos_le_add fun ε hε => (key (ε / (4 * N + 1)) (by positivity)).trans ?_
  gcongr
  rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
  nlinarith

end LipschitzSubmodular

def lipschitzEnvelope (D : L → ℝ≥0∞) (N : ℕ) (x : L) : ℝ≥0∞ := ⨅ y, D y + ENNReal.ofReal (N * dist2 x y)

theorem lipschitzEnvelope_le (D : L → ℝ≥0∞) (N : ℕ) (x : L) : lipschitzEnvelope D N x ≤ D x :=
  iInf_le_of_le x (by simp [valDist_self])

theorem lipschitzEnvelope_monotone (D : L → ℝ≥0∞) (x : L) : Monotone fun N => lipschitzEnvelope D N x := fun _ _ h =>
  iInf_mono fun y => by gcongr; exact dist_nonneg2 x y

private theorem ofReal_add_scaled_dist (N : ℕ) (x y x' y' : L) : ENNReal.ofReal (N * dist2 x y + N * dist2 x' y') =
    ENNReal.ofReal (N * dist2 x y) + ENNReal.ofReal (N * dist2 x' y') :=
  ENNReal.ofReal_add (mul_nonneg N.cast_nonneg (dist_nonneg2 _ _)) (mul_nonneg N.cast_nonneg (dist_nonneg2 _ _))

theorem lipschitzEnvelope_le_add_dist (D : L → ℝ≥0∞) (N : ℕ) (x x' : L) :
    lipschitzEnvelope D N x ≤ lipschitzEnvelope D N x' + ENNReal.ofReal (N * dist2 x x') := by
  rw [lipschitzEnvelope, lipschitzEnvelope, ENNReal.iInf_add]
  refine iInf_mono fun y => ?_
  rw [add_assoc, ← ofReal_add_scaled_dist, ← mul_add, add_comm (dist2 x' y)]
  gcongr
  exact valDist_triangle x x' y

namespace LowerSemiSubmodular
variable {D : L → ℝ≥0∞}

theorem lipschitzEnvelope_ne_top (hD : LowerSemiSubmodular D) (N : ℕ) (x : L) : lipschitzEnvelope D N x ≠ ∞ :=
  ne_top_of_le_ne_top (by rw [hD.bot, zero_add]; exact ENNReal.ofReal_ne_top)
    (iInf_le (fun y => D y + ENNReal.ofReal (N * dist2 x y)) ⊥)

private theorem lipschitzEnvelope_submodular (hD : LowerSemiSubmodular D) (N : ℕ) (x x' : L) :
    lipschitzEnvelope D N (x ⊔ x') + lipschitzEnvelope D N (x ⊓ x') ≤ lipschitzEnvelope D N x + lipschitzEnvelope D N x' := by
  refine ENNReal.le_iInf_add_iInf fun y y' => ?_
  refine (add_le_add (iInf_le _ (y ⊔ y')) (iInf_le _ (y ⊓ y'))).trans ?_
  rw [add_add_add_comm, add_add_add_comm (D y), ← ofReal_add_scaled_dist, ← ofReal_add_scaled_dist, ← mul_add, ← mul_add]
  exact add_le_add (hD.sub y y') (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_left (dist_sup_inf_le_add x y x' y') N.cast_nonneg))

theorem lipschitzEnvelope_lipschitzSubmodular (hD : LowerSemiSubmodular D) (N : ℕ) : LipschitzSubmodular N fun x => (lipschitzEnvelope D N x).toReal where
  bot := by rw [le_zero_iff.1 ((lipschitzEnvelope_le D N ⊥).trans hD.bot.le), ENNReal.toReal_zero]
  top := by rw [le_zero_iff.1 ((lipschitzEnvelope_le D N ⊤).trans hD.top.le), ENNReal.toReal_zero]
  sub x y := by
    rw [← ENNReal.toReal_add (hD.lipschitzEnvelope_ne_top N _) (hD.lipschitzEnvelope_ne_top N _),
      ← ENNReal.toReal_add (hD.lipschitzEnvelope_ne_top N _) (hD.lipschitzEnvelope_ne_top N _)]
    exact ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hD.lipschitzEnvelope_ne_top N _, hD.lipschitzEnvelope_ne_top N _⟩) (hD.lipschitzEnvelope_submodular N x y)
  distBound2 x y := by
    have h := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hD.lipschitzEnvelope_ne_top N _, ENNReal.ofReal_ne_top⟩)
      (lipschitzEnvelope_le_add_dist D N x y)
    rw [ENNReal.toReal_add (hD.lipschitzEnvelope_ne_top N _) ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal (mul_nonneg N.cast_nonneg (dist_nonneg2 _ _))] at h
    linarith

theorem iSup_lipschitzEnvelope_eq (hD : LowerSemiSubmodular D) (x : L) : ⨆ N, lipschitzEnvelope D N x = D x := by
  refine le_antisymm (iSup_le fun N => lipschitzEnvelope_le D N x) (le_of_forall_gt_imp_ge_of_dense fun c hc => ?_)
  rcases eq_or_ne c ∞ with rfl | hc'
  · exact le_top
  choose y hy using fun N => iInf_lt_iff.1 ((le_iSup (fun N => lipschitzEnvelope D N x) N).trans_lt hc)
  refine hD.lowerSemicontinuous y x c ?_ fun N => le_self_add.trans (hy N).le
  refine squeeze_zero' (Eventually.of_forall fun N => dist_nonneg2 _ _) ?_
    (tendsto_const_div_atTop_nhds_zero_nat c.toReal)
  filter_upwards [eventually_gt_atTop 0] with N hN
  rw [le_div_iff₀ (Nat.cast_pos.2 hN), mul_comm, valDist_comm]
  exact (ENNReal.ofReal_le_iff_le_toReal hc').1 (le_add_self.trans (hy N).le)

private theorem measurable_lipschitzEnvelope_step (hD : LowerSemiSubmodular D) (N : ℕ) (x : Filtration2 L) :
    Measurable fun a => lipschitzEnvelope D N (x.step a) := by
  simpa [ENNReal.ofReal_toReal (hD.lipschitzEnvelope_ne_top N _)] using ((hD.lipschitzEnvelope_lipschitzSubmodular N).measurable_comp_step x).ennreal_ofReal

theorem measurable_comp_step (hD : LowerSemiSubmodular D) (x : Filtration2 L) : Measurable fun a => D (x.step a) := by
  simpa [hD.iSup_lipschitzEnvelope_eq] using Measurable.iSup fun N => hD.measurable_lipschitzEnvelope_step N x

private theorem lintegral_lipschitzEnvelope_eq_ofReal (hD : LowerSemiSubmodular D) (N : ℕ) {x : Filtration2 L} {R : ℝ} (hx : IsBoundedBy x R) :
    ∫⁻ a, lipschitzEnvelope D N (x.step a) = ENNReal.ofReal (∫ a, (lipschitzEnvelope D N (x.step a)).toReal) := by
  rw [ofReal_integral_eq_lintegral_ofReal ((hD.lipschitzEnvelope_lipschitzSubmodular N).integrable_centered_step hx)
    (ae_of_all _ fun _ => ENNReal.toReal_nonneg)]
  simp only [ENNReal.ofReal_toReal (hD.lipschitzEnvelope_ne_top N _)]

theorem lintegral_add_le (hD : LowerSemiSubmodular D) (hm : mass2 L = 1) {x y : Filtration2 L} {R : ℝ} (hx : IsBoundedBy x R)
    (hy : IsBoundedBy y R) : ∫⁻ a, D ((x ⊞₂ y).step a) ≤ (∫⁻ a, D (x.step a)) + ∫⁻ a, D (y.step a) := by
  have sup : ∫⁻ a, D ((x ⊞₂ y).step a) = ⨆ N, ∫⁻ a, lipschitzEnvelope D N ((x ⊞₂ y).step a) := by
    rw [← lintegral_iSup (fun N => hD.measurable_lipschitzEnvelope_step N _) fun _ _ h a => lipschitzEnvelope_monotone D _ h]
    simp only [hD.iSup_lipschitzEnvelope_eq]
  rw [sup]
  refine iSup_le fun N => le_trans ?_
    (add_le_add (lintegral_mono fun a => lipschitzEnvelope_le D N _) (lintegral_mono fun a => lipschitzEnvelope_le D N _))
  rw [hD.lintegral_lipschitzEnvelope_eq_ofReal N hx, hD.lintegral_lipschitzEnvelope_eq_ofReal N hy, hD.lintegral_lipschitzEnvelope_eq_ofReal N (hx.box_same_radius hy)]
  exact (ENNReal.ofReal_le_ofReal ((hD.lipschitzEnvelope_lipschitzSubmodular N).integral_add_le N.cast_nonneg hm hx hy)).trans
    ENNReal.ofReal_add_le

end LowerSemiSubmodular

end AuxiliaryTheory.PrimeCoordinates
