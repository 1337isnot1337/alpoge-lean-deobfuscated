import RationalAbc.LocalEstimate.GeometryLattices
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

/-!
# Real filtrations on a complete valued lattice

A filtration is an antitone family of subspaces indexed by the reals.
At each index its value is the infimum of all preceding values.
Its supremum and infimum are the top and bottom of the lattice.
On the positive ray the first moment of the valuation is finite.
On the negative ray the corresponding condition uses the deficit
from the total valuation.

P.M81685 states these requirements and defines a candidate distance.
The metric axioms come later, in P.M53332. P.M29834 and P.M39137
verify the filtration conditions under changes of scale, sums,
lattice operations and level transformations. P.M92571 shows that a
finite-range filtration is determined by finitely many ordered levels.
P.M59505 packages these constructions and restricts a filtration to an
interval by taking the meet with the upper endpoint and then the join
with the lower endpoint.
-/

noncomputable section
namespace RationalAbcReading.LocalGeometry

-- Project 11 · P.M50206
section
namespace LinearSystems

namespace ValuedLattice
variable {L : Type*} [Lattice L] [ValuedLattice L]

theorem val_le_of_le {a b : L} (h : a ≤ b) : val a ≤ val b := ValuedLattice.strict.monotone h

theorem distance_eq_add_sub_twice_inf (a b : L) : latticeDistance a b = val a + val b - 2 * val (a ⊓ b) := by
  have := ValuedLattice.valuation_sup_add_inf a b
  rw [latticeDistance]; linarith

theorem latticeDistance_nonneg (a b : L) : 0 ≤ latticeDistance a b :=
  sub_nonneg.2 (val_le_of_le (inf_le_left.trans le_sup_left))

theorem abs_val_sub_le_dist (a b : L) : |val a - val b| ≤ latticeDistance a b := by
  have h₁ := val_le_of_le (inf_le_left : a ⊓ b ≤ a)
  have h₂ := val_le_of_le (inf_le_right : a ⊓ b ≤ b)
  rw [distance_eq_add_sub_twice_inf, abs_le]
  constructor <;> linarith

theorem dist_sup_add_dist_inf_le (a b c : L) : latticeDistance (a ⊔ c) (b ⊔ c) + latticeDistance (a ⊓ c) (b ⊓ c) ≤ latticeDistance a b := by
  have h₁ : val ((a ⊓ b) ⊔ c) ≤ val ((a ⊔ c) ⊓ (b ⊔ c)) :=
    val_le_of_le (le_inf (sup_le_sup_right inf_le_left c) (sup_le_sup_right inf_le_right c))
  have h₂ : val ((a ⊓ c) ⊔ (b ⊓ c)) ≤ val ((a ⊔ b) ⊓ c) :=
    val_le_of_le (sup_le (inf_le_inf_right c le_sup_left) (inf_le_inf_right c le_sup_right))
  have h₃ := ValuedLattice.valuation_sup_add_inf (a ⊔ b) c
  have h₄ := ValuedLattice.valuation_sup_add_inf (a ⊓ b) c
  rw [latticeDistance, latticeDistance, latticeDistance, ← sup_sup_distrib_right, ← inf_inf_distrib_right]
  linarith

theorem dist_sup_inf_le_add (a b a' b' : L) :
    latticeDistance (a ⊔ a') (b ⊔ b') + latticeDistance (a ⊓ a') (b ⊓ b') ≤ latticeDistance a b + latticeDistance a' b' := by
  have h₁ := dist_sup_add_dist_inf_le a b a'
  have h₂ := dist_sup_add_dist_inf_le a' b' b
  rw [sup_comm a' b, sup_comm b' b, inf_comm a' b, inf_comm b' b] at h₂
  have h₃ := distance_triangle (a ⊔ a') (b ⊔ a') (b ⊔ b')
  have h₄ := distance_triangle (a ⊓ a') (b ⊓ a') (b ⊓ b')
  linarith

theorem abs_val_inf_sub_le_dist (u a b : L) : |val (u ⊓ a) - val (u ⊓ b)| ≤ latticeDistance a b := by
  have h₁ := dist_sup_add_dist_inf_le a b u
  have h₂ := latticeDistance_nonneg (a ⊔ u) (b ⊔ u)
  have h₃ := abs_val_sub_le_dist (a ⊓ u) (b ⊓ u)
  rw [inf_comm u a, inf_comm u b]
  linarith

theorem val_inf_add_le_val_inf_sup (u a b : L) :
    val (u ⊓ a) + val (u ⊓ b) ≤ val (u ⊓ (a ⊔ b)) + val (u ⊓ (a ⊓ b)) := by
  have h₁ := ValuedLattice.valuation_sup_add_inf (u ⊓ a) (u ⊓ b)
  have h₂ : val ((u ⊓ a) ⊔ (u ⊓ b)) ≤ val (u ⊓ (a ⊔ b)) := val_le_of_le le_inf_sup
  rw [← inf_inf_distrib_left] at h₁
  linarith

theorem val_inf_sub_le_of_le (u : L) {a b : L} (h : a ≤ b) : val (u ⊓ b) - val (u ⊓ a) ≤ val b - val a := by
  have h₁ := abs_val_inf_sub_le_dist u a b
  rw [valDist_of_le h, abs_sub_comm] at h₁
  exact (le_abs_self _).trans h₁

end ValuedLattice

namespace CompleteValuedLattice
variable {L : Type*} [CompleteValuedLattice L]

theorem eq_bot_of_nonpositive_value {a : L} (h : val a ≤ 0) : a = ⊥ :=
  (ValuedLattice.eq_of_le_of_val_le bot_le (h.trans_eq CompleteValuedLattice.val_bot.symm)).symm

theorem eq_top_of_total_le_val {a : L} (h : totalValue L ≤ val a) : a = ⊤ := ValuedLattice.eq_of_le_of_val_le le_top h

end CompleteValuedLattice
end LinearSystems
end

-- Project 11 · P.M81685
section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
namespace LinearSystems
universe u

@[ext] structure LatticeFiltration (L : Type*) [CompleteValuedLattice L] where
  step : ℝ → L
  anti : Antitone step
  left : ∀ a, step a = ⨅ b ∈ Set.Iio a, step b
  top : ⨆ a, step a = ⊤
  bot : ⨅ a, step a = ⊥
  integrablePositive : IntegrableOn (fun a => a * val (step a)) (Set.Ioi 0)
  integrableNegative : IntegrableOn (fun a => a * (totalValue L - val (step a))) (Set.Iio 0)

structure IsFiltration {L : Type*} [CompleteValuedLattice L] (step : ℝ → L) : Prop where
  anti : Antitone step
  left : ∀ a, step a = ⨅ b ∈ Set.Iio a, step b
  top : ⨆ a, step a = ⊤
  bot : ⨅ a, step a = ⊥
  integrablePositive : IntegrableOn (fun a => a * val (step a)) (Set.Ioi 0)
  integrableNegative : IntegrableOn (fun a => a * (totalValue L - val (step a))) (Set.Iio 0)

namespace LatticeFiltration
variable {L : Type*} [CompleteValuedLattice L]
@[reducible] def ofLaws (s : ℝ → L) (h : IsFiltration s) : LatticeFiltration L := ⟨s, h.anti, h.left, h.top, h.bot, h.integrablePositive, h.integrableNegative⟩
theorem isFiltration_step (x : LatticeFiltration L) : IsFiltration x.step := ⟨x.anti, x.left, x.top, x.bot, x.integrablePositive, x.integrableNegative⟩
def shiftedRelativeIntegral (x y : LatticeFiltration L) (r : ℝ) : ℝ := ∫ a, ValuedLattice.rel (x.step a) (y.step (a - r))
def filtrationDist (x y : LatticeFiltration L) : ℝ := √(2 * ∫ r in Set.Ioi (0:ℝ), (shiftedRelativeIntegral x y r + shiftedRelativeIntegral y x r))
end LatticeFiltration

end LinearSystems
end

-- Project 11 · P.M29834
section
open Filter Topology MeasureTheory Set
open scoped NNReal
namespace LinearSystems.FiltrationCriteria
open ValuedLattice CompleteValuedLattice

structure HasIntegrableTail (w : ℝ → ℝ) : Prop where
  lim : Tendsto w atTop (𝓝 0)
  int : ∃ r, IntegrableOn (fun a => a * w a) (Ioi r)

theorem HasIntegrableTail.zero : HasIntegrableTail fun _ => 0 := ⟨tendsto_const_nhds, 0, by simp⟩

theorem HasIntegrableTail.add {u w : ℝ → ℝ} (hu : HasIntegrableTail u) (hw : HasIntegrableTail w) : HasIntegrableTail fun a => u a + w a := by
  obtain ⟨r, hr⟩ := hu.int
  obtain ⟨t, ht⟩ := hw.int
  refine ⟨by simpa using hu.lim.add hw.lim, max r t, ?_⟩
  simp only [mul_add]
  exact (hr.mono_set (Ioi_subset_Ioi (le_max_left r t))).add (ht.mono_set (Ioi_subset_Ioi (le_max_right r t)))

theorem HasIntegrableTail.const_mul {w : ℝ → ℝ} (hw : HasIntegrableTail w) (C : ℝ) : HasIntegrableTail fun a => C * w a := by
  obtain ⟨r, hr⟩ := hw.int
  refine ⟨by simpa using hw.lim.const_mul C, r, ?_⟩
  simp only [mul_left_comm _ C]
  exact hr.const_mul C

theorem HasIntegrableTail.div_argument {w : ℝ → ℝ} (hw : HasIntegrableTail w) {k : ℝ} (hk : 0 < k) : HasIntegrableTail fun a => w (a / k) := by
  obtain ⟨r, hr⟩ := hw.int
  refine ⟨hw.lim.comp (tendsto_id.atTop_div_const hk), r * k, ?_⟩
  have h := (integrableOn_Ioi_comp_mul_right_iff (fun a => a * w a) (r * k) (inv_pos.2 hk)).2
    (by rwa [mul_inv_cancel_right₀ hk.ne'])
  refine IntegrableOn.congr_fun (h.const_mul k) (fun a _ => ?_) measurableSet_Ioi
  simp only [div_eq_mul_inv]
  field_simp

theorem HasIntegrableTail.integrableOn_of_eventually_le {v w : ℝ → ℝ} (hw : HasIntegrableTail w) (anti : Antitone v) (nonneg : ∀ a, 0 ≤ v a)
    (le : ∀ᶠ a in atTop, v a ≤ w a) : IntegrableOn (fun a => a * v a) (Ioi 0) := by
  obtain ⟨r, hr⟩ := hw.int
  obtain ⟨t, ht⟩ := eventually_atTop.1 le
  set R := max 0 (max r t)
  have hR : 0 ≤ R := le_max_left _ _
  have hrR : r ≤ R := (le_max_left _ _).trans (le_max_right _ _)
  have htLeR : t ≤ R := (le_max_right _ _).trans (le_max_right _ _)
  have integrableCompact : IntegrableOn (fun a => a * v a) (Icc 0 R) :=
    ((anti.antitoneOn _).integrableOn_isCompact isCompact_Icc).continuousOn_mul continuousOn_id isCompact_Icc
  have integrableTail : IntegrableOn (fun a => a * v a) (Ioi R) := by
    refine Integrable.mono' (hr.mono_set (Ioi_subset_Ioi hrR))
      (measurable_id.mul anti.measurable).aestronglyMeasurable
      (ae_restrict_of_forall_mem measurableSet_Ioi fun a ha => ?_)
    have ha₀ : 0 ≤ a := hR.trans (le_of_lt ha)
    rw [Real.norm_of_nonneg (mul_nonneg ha₀ (nonneg a))]
    exact mul_le_mul_of_nonneg_left (ht a (htLeR.trans (le_of_lt ha))) ha₀
  refine (integrableCompact.union integrableTail).mono_set fun a ha => ?_
  rcases le_or_gt a R with h | h
  · exact Or.inl ⟨le_of_lt ha, h⟩
  · exact Or.inr h

variable {L : Type*} [CompleteValuedLattice L]

theorem integrableOn_neg_iff_reflect (v : ℝ → ℝ) :
    IntegrableOn (fun a => a * v a) (Iio 0) ↔ IntegrableOn (fun a => a * v (-a)) (Ioi 0) := by
  constructor
  · intro h
    rw [← neg_zero] at h
    simpa using h.comp_neg_Ioi.neg
  · intro h
    rw [← neg_zero] at h
    simpa using h.comp_neg_Iio.neg

theorem hasIntegrableTail_val_step (x : LatticeFiltration L) : HasIntegrableTail fun a => val (x.step a) := by
  refine ⟨?_, 0, x.integrablePositive⟩
  have := tendsto_val_iInf x.anti
  rwa [x.bot, val_bot] at this

theorem hasIntegrableTail_total_sub_val (x : LatticeFiltration L) : HasIntegrableTail fun a => totalValue L - val (x.step (-a)) := by
  refine ⟨?_, 0, (integrableOn_neg_iff_reflect _).1 x.integrableNegative⟩
  have mono : Monotone fun a => x.step (-a) := fun a b h => x.anti (neg_le_neg h)
  have top : ⨆ a, x.step (-a) = ⊤ := by rw [← x.top]; exact neg_surjective.iSup_comp x.step
  have := (tendsto_val_iSup mono).const_sub (totalValue L)
  rwa [top, totalValue, sub_self] at this

def LeftInfBound (s : ℝ → L) : Prop := ∀ a, ⨅ b ∈ Iio a, s b ≤ s a

theorem is_filtration_of_tail_bounds {s : ℝ → L} (anti : Antitone s) (left : LeftInfBound s) {u w : ℝ → ℝ} (hu : HasIntegrableTail u)
    (hw : HasIntegrableTail w) (hi : ∀ᶠ a in atTop, val (s a) ≤ u a) (lo : ∀ᶠ a in atTop, totalValue L - val (s (-a)) ≤ w a) :
    IsFiltration s where
  anti := anti
  left a := le_antisymm (le_iInf₂ fun _ hb => anti (le_of_lt hb)) (left a)
  top := by
    refine eq_top_of_total_le (sub_nonpos.1 (ge_of_tendsto hw.lim (lo.mono fun a ha => le_trans ?_ ha)))
    exact sub_le_sub_left (val_mono (le_iSup s (-a))) _
  bot := eq_bot_of_val_nonpos (ge_of_tendsto hu.lim (hi.mono fun a ha => (val_mono (iInf_le s a)).trans ha))
  integrablePositive := hu.integrableOn_of_eventually_le (fun _ _ h => val_mono (anti h)) (fun _ => val_nonneg _) hi
  integrableNegative := (integrableOn_neg_iff_reflect fun a => totalValue L - val (s a)).2 <|
    hw.integrableOn_of_eventually_le (fun _ _ h => sub_le_sub_left (val_mono (anti (neg_le_neg h))) _)
      (fun _ => sub_nonneg.2 (val_le_total _)) lo

theorem is_filtration_of_scaled_bounds {s : ℝ → L} (anti : Antitone s) (left : LeftInfBound s) (x y : LatticeFiltration L) {k : ℝ} (hk : 0 < k)
    (hi : ∀ᶠ a in atTop, s a ≤ x.step (a / k)) (lo : ∀ᶠ a in atTop, y.step (-(a / k)) ≤ s (-a)) : IsFiltration s :=
  is_filtration_of_tail_bounds anti left ((hasIntegrableTail_val_step x).div_argument hk) ((hasIntegrableTail_total_sub_val y).div_argument hk) (hi.mono fun _ h => val_mono h)
    (lo.mono fun _ h => sub_le_sub_left (val_mono h) _)

theorem is_filtration_of_eventually_extreme {s : ℝ → L} (anti : Antitone s) (left : LeftInfBound s)
    (hi : ∀ᶠ a in atTop, s a = ⊥) (lo : ∀ᶠ a in atTop, s (-a) = ⊤) : IsFiltration s :=
  is_filtration_of_tail_bounds anti left .zero .zero (hi.mono fun _ h => by rw [h, val_bot])
    (lo.mono fun _ h => by rw [h, totalValue, sub_self])

theorem left_inf_bound_of_eventually_le {s : ℝ → L} (h : ∀ a, ∀ᶠ b in 𝓝[<] a, s b ≤ s a) : LeftInfBound s := fun a => by
  obtain ⟨b, hb, hba⟩ := ((h a).and self_mem_nhdsWithin).exists
  exact iInf₂_le_of_le b hba hb

theorem eventually_le_iff_left (a c : ℝ) : ∀ᶠ b in 𝓝[<] a, b ≤ c ↔ a ≤ c := by
  rcases le_or_gt a c with h | h
  · filter_upwards [self_mem_nhdsWithin] with b hb
    exact iff_of_true ((le_of_lt hb).trans h) h
  · filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds h)] with b hb
    exact iff_of_false (not_le.2 hb) h.not_ge

theorem le_step_of_forall_lt (x : LatticeFiltration L) {S : L} {a : ℝ} (h : ∀ b < a, S ≤ x.step b) : S ≤ x.step a := by
  rw [x.left a]
  exact le_iInf₂ h

theorem directed_ge_steps_below (x : LatticeFiltration L) (a : ℝ) : Directed (· ≥ ·) fun b : Iio a => x.step b :=
  Antitone.directed_ge fun _ _ h => x.anti h

theorem step_eq_iInf_subtype (x : LatticeFiltration L) (a : ℝ) : x.step a = ⨅ b : Iio a, x.step b := by
  rw [x.left a, iInf_subtype']

theorem valid_reparametrize (x : LatticeFiltration L) {g : ℝ → ℝ} (mono : Monotone g) (left : ∀ a, ∀ b < g a, ∃ c < a, b ≤ g c)
    {k : ℝ} (hk : 0 < k) (hi : ∀ᶠ a in atTop, a / k ≤ g a) (lo : ∀ᶠ a in atTop, g (-a) ≤ -(a / k)) :
    IsFiltration fun a => x.step (g a) := by
  refine is_filtration_of_scaled_bounds (x.anti.comp_monotone mono) (fun a => le_step_of_forall_lt x fun b hb => ?_) x x hk
    (hi.mono fun _ h => x.anti h) (lo.mono fun _ h => x.anti h)
  obtain ⟨c, hc, hbc⟩ := left a b hb
  exact iInf₂_le_of_le c hc (x.anti hbc)

end LinearSystems.FiltrationCriteria
end

-- Project 11 · P.M39137
section
open Filter Topology MeasureTheory Set
open scoped NNReal
namespace LinearSystems.FiltrationCriteria
open ValuedLattice CompleteValuedLattice

variable {L : Type*} [CompleteValuedLattice L]

theorem valid_threshold (c : ℝ) : IsFiltration (L := L) fun a => if a ≤ c then ⊤ else ⊥ := by
  refine is_filtration_of_eventually_extreme (fun a b h => ?_) (left_inf_bound_of_eventually_le fun a => ?_) ?_ ?_
  · by_cases hb : b ≤ c
    · simp [h.trans hb]
    · simp [hb]
  · filter_upwards [eventually_le_iff_left a c] with b hb
    simp [hb]
  · filter_upwards [eventually_gt_atTop c] with a ha
    simp [ha.not_ge]
  · filter_upwards [eventually_ge_atTop (-c)] with a ha
    simp [neg_le.1 ha]

theorem valid_indicator (S : L) : IsFiltration fun a : ℝ => if a ≤ 0 then ⊤ else if a ≤ 1 then S else ⊥ := by
  refine is_filtration_of_eventually_extreme (fun a b h => ?_) (left_inf_bound_of_eventually_le fun a => ?_) ?_ ?_
  · by_cases ha : a ≤ 0
    · simp [ha]
    · have hb : ¬ b ≤ 0 := fun hb => ha (h.trans hb)
      by_cases hb₁ : b ≤ 1
      · simp [ha, hb, hb₁, h.trans hb₁]
      · simp [hb, hb₁]
  · filter_upwards [eventually_le_iff_left a 0, eventually_le_iff_left a 1] with b hb₀ hb₁
    simp [hb₀, hb₁]
  · filter_upwards [eventually_gt_atTop 1] with a ha
    simp [ha.not_ge, (one_pos.trans ha).not_ge]
  · filter_upwards [eventually_ge_atTop 0] with a ha
    simp [ha]

theorem valid_finite_sup {ι : Type*} (s : Finset ι) (S : ι → L) (β : ι → ℝ) (h : ⨆ i ∈ s, S i = ⊤) :
    IsFiltration fun a => ⨆ i ∈ s, ⨆ _ : a ≤ β i, S i := by
  refine is_filtration_of_eventually_extreme (fun a b hab => ?_) (left_inf_bound_of_eventually_le fun a => ?_) ?_ ?_
  · exact iSup₂_mono fun i _ => iSup_const_mono hab.trans
  · filter_upwards [(eventually_all_finset s).2 fun i _ => eventually_le_iff_left a (β i)] with b hb
    exact iSup₂_mono fun i hi => iSup_const_mono (hb i hi).1
  · filter_upwards [(eventually_all_finset s).2 fun i _ => eventually_gt_atTop (β i)] with a ha
    exact iSup₂_eq_bot.2 fun i hi => iSup_neg (ha i hi).not_ge
  · filter_upwards [(eventually_all_finset s).2 fun i _ => eventually_ge_atTop (-β i)] with a ha
    rw [← h]
    exact iSup_congr fun i => iSup_congr fun hi => iSup_pos (neg_le.1 (ha i hi))

theorem valid_translate (x : LatticeFiltration L) (c : ℝ) : IsFiltration fun a => x.step (a - c) := by
  refine valid_reparametrize x (fun a b h => sub_le_sub_right h c) (fun a b hb => ⟨b + c, by linarith, by simp⟩)
    two_pos ?_ ?_
  · filter_upwards [eventually_ge_atTop (2 * c)] with a ha
    linarith
  · filter_upwards [eventually_ge_atTop (-(2 * c))] with a ha
    linarith

theorem valid_dilate (x : LatticeFiltration L) {t : ℝ} (ht : 0 < t) : IsFiltration fun a => x.step (a / t) :=
  valid_reparametrize x (fun _ _ h => div_le_div_of_nonneg_right h ht.le)
    (fun _ b hb => ⟨b * t, (lt_div_iff₀ ht).1 hb, by rw [mul_div_cancel_right₀ _ ht.ne']⟩) ht
    (.of_forall fun _ => le_rfl) (.of_forall fun a => (neg_div t a).le)

theorem valid_discretize {δ : ℝ} (θ : ℝ) (hδ : 0 < δ) (x : LatticeFiltration L) :
    IsFiltration fun a => x.step (θ + δ * ⌈(a - θ) / δ⌉) := by
  have up (a : ℝ) : a ≤ θ + δ * ⌈(a - θ) / δ⌉ := by
    have := (div_le_iff₀' hδ).1 (Int.le_ceil ((a - θ) / δ))
    linarith
  have down (a : ℝ) : θ + δ * ⌈(a - θ) / δ⌉ < a + δ := by
    have := (lt_div_iff₀' hδ).1 (sub_lt_iff_lt_add.2 (Int.ceil_lt_add_one ((a - θ) / δ)))
    linarith
  refine valid_reparametrize x (fun a b h => ?_) (fun a b _ => ?_) two_pos ?_ ?_
  · gcongr
  · obtain ⟨c, hc, hca⟩ := exists_between (sub_lt_iff_lt_add.2 (down a))
    have : ⌈(a - θ) / δ⌉ - 1 < ⌈(c - θ) / δ⌉ := by
      rw [Int.lt_ceil, lt_div_iff₀' hδ]
      push_cast
      linarith
    have : (⌈(a - θ) / δ⌉ : ℝ) ≤ ⌈(c - θ) / δ⌉ := by exact_mod_cast Int.sub_one_lt_iff.1 this
    exact ⟨c, hca, by nlinarith⟩
  · filter_upwards [eventually_ge_atTop 0] with a ha
    linarith [up a]
  · filter_upwards [eventually_ge_atTop (2 * δ)] with a ha
    linarith [down (-a)]

theorem valid_map_bounded {L' : Type*} [CompleteValuedLattice L'] {f : L → L'} (hf : Monotone f) {C : ℝ}
    (hVal : ∀ a b, b ≤ a → val (f a) - val (f b) ≤ C * (val a - val b)) (ht : f ⊤ = ⊤) (hb : f ⊥ = ⊥) (x : LatticeFiltration L) :
    IsFiltration fun a => f (x.step a) := by
  refine is_filtration_of_tail_bounds (hf.comp_antitone x.anti) (fun a => ?_) ((hasIntegrableTail_val_step x).const_mul C)
    ((hasIntegrableTail_total_sub_val x).const_mul C) (.of_forall fun a => ?_) (.of_forall fun a => ?_)
  · rw [step_eq_iInf_subtype x a, map_iInf_directed hf hVal (directed_ge_steps_below x a), iInf_subtype']
  · simpa only [hb, val_bot, sub_zero] using hVal (x.step a) ⊥ bot_le
  · simpa only [ht, totalValue] using hVal ⊤ (x.step (-a)) le_top

theorem valid_sup (x y : LatticeFiltration L) : IsFiltration fun a => x.step a ⊔ y.step a := by
  refine is_filtration_of_tail_bounds (x.anti.sup y.anti) (fun a => ?_) ((hasIntegrableTail_val_step x).add (hasIntegrableTail_val_step y)) (hasIntegrableTail_total_sub_val x)
    (.of_forall fun a => ?_) (.of_forall fun a => sub_le_sub_left (val_mono le_sup_left) _)
  · rw [step_eq_iInf_subtype y a, sup_iInf_directed (directed_ge_steps_below y a)]
    refine le_iInf fun c => ?_
    rw [sup_comm (x.step a), step_eq_iInf_subtype x a, sup_iInf_directed (directed_ge_steps_below x a)]
    refine le_iInf fun b => iInf₂_le_of_le (max b.1 c.1) (mem_Iio.mpr (max_lt (mem_Iio.mp b.2) (mem_Iio.mp c.2))) ?_
    rw [sup_comm (y.step c)]
    exact sup_le_sup (x.anti (le_max_left _ _)) (y.anti (le_max_right _ _))
  · linarith [valuation_sup_add_inf (x.step a) (y.step a), val_nonneg (x.step a ⊓ y.step a)]

theorem valid_inf (x y : LatticeFiltration L) : IsFiltration fun a => x.step a ⊓ y.step a := by
  refine is_filtration_of_tail_bounds (x.anti.inf y.anti) (fun a => ?_) (hasIntegrableTail_val_step x) ((hasIntegrableTail_total_sub_val x).add (hasIntegrableTail_total_sub_val y))
    (.of_forall fun a => val_mono inf_le_left) (.of_forall fun a => ?_)
  · exact le_inf (le_step_of_forall_lt x fun b hb => iInf₂_le_of_le b hb inf_le_left)
      (le_step_of_forall_lt y fun b hb => iInf₂_le_of_le b hb inf_le_right)
  · linarith [valuation_sup_add_inf (x.step (-a)) (y.step (-a)), val_le_total (x.step (-a) ⊔ y.step (-a))]

theorem valid_truncate (A : ℝ) (x : LatticeFiltration L) :
    IsFiltration fun a => if a ≤ -A then ⊤ else if a ≤ A then x.step a else ⊥ := by
  convert valid_sup (.ofLaws _ (valid_threshold (-A))) (.ofLaws _ (valid_inf x (.ofLaws _ (valid_threshold A)))) using 2 with a
  dsimp only
  split_ifs <;> simp

theorem valid_sum (x y : LatticeFiltration L) :
    IsFiltration fun c => ⨅ c' ∈ Iio c, ⨆ a, x.step a ⊓ y.step (c' - a) := by
  refine is_filtration_of_scaled_bounds (fun a b h => biInf_mono fun c hc => lt_of_lt_of_le hc h) (fun c => ?_)
    (.ofLaws _ (valid_sup x y)) (.ofLaws _ (valid_inf x y)) four_pos ?_ ?_
  · refine le_iInf₂ fun c' hc' => ?_
    obtain ⟨b, hb, hbc⟩ := exists_between (mem_Iio.1 hc')
    exact iInf₂_le_of_le b hbc (iInf₂_le c' hb)
  · filter_upwards [eventually_gt_atTop 0] with c hc
    refine iInf₂_le_of_le (c / 2) (half_lt_self hc) (iSup_le fun a => ?_)
    rcases le_total a (c / 4) with h | h
    · exact inf_le_right.trans ((y.anti (by linarith)).trans le_sup_right)
    · exact inf_le_left.trans ((x.anti h).trans le_sup_left)
  · filter_upwards [eventually_gt_atTop 0] with c hc
    refine le_iInf₂ fun c' hc' => le_iSup_of_le (-(c / 4)) (inf_le_inf_left _ (y.anti ?_))
    linarith [mem_Iio.1 hc']

theorem left_inf_bound_level_sets {φ : ℝ → ℝ} (mono : Monotone φ) (x : LatticeFiltration L) :
    LeftInfBound fun a => ⨆ b ∈ {b | a ≤ φ b}, x.step b := by
  intro a
  have below {b : ℝ} (hb : φ b < a) :
      ⨅ c ∈ Iio a, ⨆ b' ∈ {b' | c ≤ φ b'}, x.step b' ≤ ⨆ b' ∈ Ioi b, x.step b' := by
    obtain ⟨c, hc, hca⟩ := exists_between hb
    exact iInf₂_le_of_le c hca (biSup_mono fun b' hb' => mono.reflect_lt (hc.trans_le hb'))
  have hInfSupLeStep {b : ℝ} (hb : φ b < a) : ⨅ c ∈ Iio a, ⨆ b' ∈ {b' | c ≤ φ b'}, x.step b' ≤ x.step b :=
    (below hb).trans (iSup₂_le fun _ h => x.anti (le_of_lt h))
  rcases {b | a ≤ φ b}.eq_empty_or_nonempty with emp | ne
  · refine le_trans ?_ bot_le
    rw [← x.bot]
    exact le_iInf fun b => hInfSupLeStep (not_le.1 (eq_empty_iff_forall_notMem.1 emp b))
  by_cases bdd : BddBelow {b | a ≤ φ b}
  · have hGreatestLowerBound := isGLB_csInf ne bdd
    rcases le_or_gt a (φ (sInf {b | a ≤ φ b})) with h | h
    · refine le_iSup₂_of_le _ h (le_step_of_forall_lt x fun b hb => hInfSupLeStep (not_le.1 fun hab => hb.not_ge (hGreatestLowerBound.1 hab)))
    · refine (below h).trans (biSup_mono fun b hb => ?_)
      obtain ⟨c, hc, hcb⟩ := (isGLB_lt_iff hGreatestLowerBound).1 hb
      exact le_trans hc (mono hcb.le)
  · refine le_top.trans ?_
    rw [← x.top]
    refine iSup_le fun b => ?_
    obtain ⟨c, hc, hcb⟩ := not_bddBelow_iff.1 bdd b
    exact le_iSup₂_of_le c hc (x.anti hcb.le)

theorem valid_level_transform {φ : ℝ → ℝ} (mono : Monotone φ) {C : ℝ} (linearGrowth : ∀ a, |φ a| ≤ C * (1 + |a|)) (x : LatticeFiltration L) :
    IsFiltration fun a => ⨆ b ∈ {b | a ≤ φ b}, x.step b := by
  have hC : 0 ≤ C := by simpa using (abs_nonneg _).trans (linearGrowth 0)
  have hk : 0 < 2 * C + 1 := by linarith
  have small : ∀ᶠ a in atTop, |φ (a / (2 * C + 1))| < a ∧ |φ (-(a / (2 * C + 1)))| < a := by
    filter_upwards [eventually_gt_atTop (2 * C)] with a ha
    have pos : 0 ≤ a / (2 * C + 1) := div_nonneg (by linarith) hk.le
    have hGrowthLtLevel : C * (1 + a / (2 * C + 1)) < a := by
      have : (2 * C + 1) * (a / (2 * C + 1)) = a := mul_div_cancel₀ a hk.ne'
      linarith
    refine ⟨(linearGrowth _).trans_lt ?_, (linearGrowth _).trans_lt ?_⟩
    · rwa [abs_of_nonneg pos]
    · rwa [abs_neg, abs_of_nonneg pos]
  refine is_filtration_of_scaled_bounds (fun a b h => biSup_mono fun c hc => h.trans hc) (left_inf_bound_level_sets mono x) x x hk ?_ ?_
  · filter_upwards [small] with a ha
    exact iSup₂_le fun b hb => x.anti (mono.reflect_lt ((abs_lt.1 ha.1).2.trans_le hb)).le
  · filter_upwards [small] with a ha
    exact le_iSup₂_of_le _ (abs_lt.1 ha.2).1.le le_rfl

end LinearSystems.FiltrationCriteria
end

-- Project 11 · P.M92571
section
open Filter Topology MeasureTheory Set
open scoped NNReal
namespace LinearSystems.FiltrationCriteria
open ValuedLattice CompleteValuedLattice

variable {L : Type*} [CompleteValuedLattice L]

theorem step_le_of_dense {x y : LatticeFiltration L} {D : Set ℝ} (hD : Dense D) (h : ∀ a ∈ D, x.step a ≤ y.step a) (a : ℝ) :
    x.step a ≤ y.step a := by
  refine le_step_of_forall_lt y fun b hb => ?_
  obtain ⟨d, hd, hbLtD, hda⟩ := hD.exists_between hb
  exact (x.anti hda.le).trans ((h d hd).trans (y.anti hbLtD.le))

theorem exists_step_eq_top_of_finite_range {x : LatticeFiltration L} (hx : (range x.step).Finite) : ∃ a, x.step a = ⊤ := by
  obtain ⟨a, -, hmax⟩ := Set.Finite.exists_maximalFor' x.step univ (by rwa [image_univ]) univ_nonempty
  refine ⟨a, top_le_iff.1 ?_⟩
  rw [← x.top]
  refine iSup_le fun b => ?_
  rcases le_total a b with h | h
  · exact x.anti h
  · exact hmax (mem_univ b) (x.anti h)

def lastSupportingIndex (x : LatticeFiltration L) (S : L) : ℝ := sSup {b | S ≤ x.step b}

theorem isGreatest_lastSupportingIndex (x : LatticeFiltration L) {a : ℝ} (ha : x.step a ≠ ⊥) :
    IsGreatest {b | x.step a ≤ x.step b} (lastSupportingIndex x (x.step a)) := by
  have bdd : BddAbove {b | x.step a ≤ x.step b} := by
    by_contra h
    refine ha (le_bot_iff.1 ?_)
    rw [← x.bot]
    refine le_iInf fun b => ?_
    obtain ⟨c, hc, hbc⟩ := not_bddAbove_iff.1 h b
    exact le_trans hc (x.anti hbc.le)
  have lub := isLUB_csSup ⟨a, le_refl (x.step a)⟩ bdd
  refine ⟨le_step_of_forall_lt x fun b hb => ?_, lub.1⟩
  obtain ⟨c, hc, hbc⟩ := (lt_isLUB_iff lub).1 hb
  exact le_trans hc (x.anti hbc.le)

theorem exists_finite_supporting_levels {x : LatticeFiltration L} (hx : (range x.step).Finite) : ∃ B : Finset ℝ, (∃ b ∈ B, x.step b = ⊤) ∧
    ∀ a, x.step a ≠ ⊥ → ∃ b ∈ B, a ≤ b ∧ x.step a ≤ x.step b := by
  obtain ⟨a₀, h₀⟩ := exists_step_eq_top_of_finite_range hx
  refine ⟨insert a₀ (hx.toFinset.image (lastSupportingIndex x)), ⟨a₀, by simp, h₀⟩, fun a ha => ?_⟩
  have h := isGreatest_lastSupportingIndex x ha
  exact ⟨_, by simp, h.2 (le_refl (x.step a)), h.1⟩

theorem exists_finite_step_representation {x : LatticeFiltration L} (hx : (range x.step).Finite) : ∃ (n : ℕ) (β : Fin (n + 1) → ℝ),
    StrictMono β ∧ x.step (β 0) = ⊤ ∧ ∀ a, x.step a = ⨆ i, ⨆ _ : a ≤ β i, x.step (β i) := by
  obtain ⟨B, ⟨b₀, hb₀, top⟩, hB⟩ := exists_finite_supporting_levels hx
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (Finset.card_ne_zero.2 ⟨b₀, hb₀⟩)
  have hOrderEmbSurj {b : ℝ} (hb : b ∈ B) : ∃ i, B.orderEmbOfFin hn i = b := by
    rwa [← Finset.mem_coe, ← B.range_orderEmbOfFin hn] at hb
  refine ⟨n, B.orderEmbOfFin hn, (B.orderEmbOfFin hn).strictMono, ?_, fun a => ?_⟩
  · obtain ⟨i, rfl⟩ := hOrderEmbSurj hb₀
    exact top_le_iff.1 (top.ge.trans (x.anti ((B.orderEmbOfFin hn).monotone (Fin.zero_le i))))
  · refine le_antisymm ?_ (iSup₂_le fun i hi => x.anti hi)
    by_cases ha : x.step a = ⊥
    · exact ha.trans_le bot_le
    · obtain ⟨b, hb, hab, hle⟩ := hB a ha
      obtain ⟨i, rfl⟩ := hOrderEmbSurj hb
      exact le_iSup₂_of_le i hab hle

end LinearSystems.FiltrationCriteria
end

-- Project 11 · P.M59505
section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
namespace LinearSystems
universe u

namespace LatticeFiltration
variable {L : Type*} [CompleteValuedLattice L]

theorem valid_threshold (c : ℝ) : IsFiltration (L := L) fun a => if a ≤ c then ⊤ else ⊥ := FiltrationCriteria.valid_threshold c
def const (c : ℝ) : LatticeFiltration L := ofLaws (fun a => if a ≤ c then ⊤ else ⊥) (valid_threshold c)
theorem valid_indicator (S : L) : IsFiltration fun a : ℝ => if a ≤ 0 then ⊤ else if a ≤ 1 then S else ⊥ :=
  FiltrationCriteria.valid_indicator S
def indicatorFiltration (S : L) : LatticeFiltration L := ofLaws (fun a => if a ≤ 0 then ⊤ else if a ≤ 1 then S else ⊥) (valid_indicator S)
theorem valid_translate (x : LatticeFiltration L) (c : ℝ) : IsFiltration fun a => x.step (a - c) := FiltrationCriteria.valid_translate x c
def translate (x : LatticeFiltration L) (c : ℝ) : LatticeFiltration L := ofLaws (fun a => x.step (a - c)) (valid_translate x c)
theorem valid_scale (t : ℝ≥0) (x : LatticeFiltration L) :
    IsFiltration fun a => if t = 0 then (const 0 : LatticeFiltration L).step a else x.step (a / t) := by
  by_cases ht : t = 0
  · simpa only [ht, ite_true] using (const 0 : LatticeFiltration L).isFiltration_step
  · simpa only [ht, ite_false] using FiltrationCriteria.valid_dilate x (NNReal.coe_pos.2 (pos_iff_ne_zero.2 ht))
def scale (t : ℝ≥0) (x : LatticeFiltration L) : LatticeFiltration L :=
  ofLaws (fun a => if t = 0 then (const 0 : LatticeFiltration L).step a else x.step (a / t)) (valid_scale t x)
theorem valid_truncate (A : ℝ≥0) (x : LatticeFiltration L) :
    IsFiltration fun a => if a ≤ -A then ⊤ else if a ≤ A then x.step a else ⊥ := FiltrationCriteria.valid_truncate A x
def truncate (A : ℝ≥0) (x : LatticeFiltration L) : LatticeFiltration L :=
  ofLaws (fun a => if a ≤ -A then ⊤ else if a ≤ A then x.step a else ⊥) (valid_truncate A x)
theorem valid_discretize (δ θ : ℝ) (hδ : 0 < δ) (x : LatticeFiltration L) : IsFiltration fun a => x.step (θ + δ * ⌈(a - θ) / δ⌉) :=
  FiltrationCriteria.valid_discretize θ hδ x
def discretize (δ θ : ℝ) (hδ : 0 < δ) (x : LatticeFiltration L) : LatticeFiltration L :=
  ofLaws (fun a => x.step (θ + δ * ⌈(a - θ) / δ⌉)) (valid_discretize δ θ hδ x)
theorem valid_map {L' : Type*} [CompleteValuedLattice L'] (f : L →o L') (hVal : ∀ a, val (f a) = val a) (ht : f ⊤ = ⊤)
    (x : LatticeFiltration L) : IsFiltration fun a => f (x.step a) :=
  FiltrationCriteria.valid_map_bounded f.mono (C := 1) (fun a b _ => by rw [hVal, hVal, one_mul]) ht
    (CompleteValuedLattice.eq_bot_of_val_nonpos (by rw [hVal, CompleteValuedLattice.val_bot])) x
def mapPreserving {L' : Type*} [CompleteValuedLattice L'] (f : L →o L') (hVal : ∀ a, val (f a) = val a) (ht : f ⊤ = ⊤) (x : LatticeFiltration L) :
    LatticeFiltration L' := ofLaws (fun a => f (x.step a)) (valid_map f hVal ht x)
theorem valid_map_bounded {L' : Type*} [CompleteValuedLattice L'] (f : L →o L') (C : ℝ)
    (hVal : ∀ a b, b ≤ a → val (f a) - val (f b) ≤ C * (val a - val b)) (ht : f ⊤ = ⊤) (hb : f ⊥ = ⊥) (x : LatticeFiltration L) :
    IsFiltration fun a => f (x.step a) := FiltrationCriteria.valid_map_bounded f.mono hVal ht hb x
def mapBounded {L' : Type*} [CompleteValuedLattice L'] (f : L →o L') (C : ℝ)
    (hVal : ∀ a b, b ≤ a → val (f a) - val (f b) ≤ C * (val a - val b)) (ht : f ⊤ = ⊤) (hb : f ⊥ = ⊥) (x : LatticeFiltration L) :
    LatticeFiltration L' := ofLaws (fun a => f (x.step a)) (valid_map_bounded f C hVal ht hb x)
theorem valid_sum (x y : LatticeFiltration L) :
    IsFiltration fun c => ⨅ c' ∈ Set.Iio c, ⨆ a, x.step a ⊓ y.step (c' - a) := FiltrationCriteria.valid_sum x y
def sumFiltration (x y : LatticeFiltration L) : LatticeFiltration L := ofLaws (fun c => ⨅ c' ∈ Set.Iio c, ⨆ a, x.step a ⊓ y.step (c' - a)) (valid_sum x y)
structure MonotoneLinearGrowth (φ : ℝ → ℝ) : Prop where
  mono : Monotone φ
  linearGrowth : ∃ C, ∀ a, |φ a| ≤ C * (1 + |a|)
theorem valid_level_transform {φ : ℝ → ℝ} (h : MonotoneLinearGrowth φ) (x : LatticeFiltration L) : IsFiltration fun a => ⨆ b ∈ {b | a ≤ φ b}, x.step b :=
  h.linearGrowth.elim fun _ hC => FiltrationCriteria.valid_level_transform h.mono hC x
def comp (φ : ℝ → ℝ) (h : MonotoneLinearGrowth φ) (x : LatticeFiltration L) : LatticeFiltration L := ofLaws (fun a => ⨆ b ∈ {b | a ≤ φ b}, x.step b) (valid_level_transform h x)
theorem valid_finite_sup {ι : Type*} (s : Finset ι) (S : ι → L) (β : ι → ℝ) (h : ⨆ i ∈ s, S i = ⊤) :
    IsFiltration fun a => ⨆ i ∈ s, ⨆ _ : a ≤ β i, S i := FiltrationCriteria.valid_finite_sup s S β h
def finiteJoin {ι : Type*} (s : Finset ι) (S : ι → L) (β : ι → ℝ) (h : ⨆ i ∈ s, S i = ⊤) : LatticeFiltration L :=
  ofLaws (fun a => ⨆ i ∈ s, ⨆ _ : a ≤ β i, S i) (valid_finite_sup s S β h)
theorem valid_sup (x y : LatticeFiltration L) : IsFiltration fun a => x.step a ⊔ y.step a := FiltrationCriteria.valid_sup x y
theorem valid_inf (x y : LatticeFiltration L) : IsFiltration fun a => x.step a ⊓ y.step a := FiltrationCriteria.valid_inf x y
instance instLattice : Lattice (LatticeFiltration L) where
  le x y := ∀ a, x.step a ≤ y.step a
  le_refl _ _ := le_rfl
  le_trans _ _ _ h h' a := (h a).trans (h' a)
  le_antisymm _ _ h h' := LatticeFiltration.ext (funext fun a => (h a).antisymm (h' a))
  sup x y := ofLaws _ (valid_sup x y)
  inf x y := ofLaws _ (valid_inf x y)
  le_sup_left _ _ _ := le_sup_left
  le_sup_right _ _ _ := le_sup_right
  sup_le _ _ _ h h' a := sup_le (h a) (h' a)
  inf_le_left _ _ _ := inf_le_left
  inf_le_right _ _ _ := inf_le_right
  le_inf _ _ _ h h' a := le_inf (h a) (h' a)
def intervalProjection (b a : L) [h : Fact (b ≤ a)] : L →o Set.Icc b a where
  toFun S := ⟨S ⊓ a ⊔ b, le_sup_right, sup_le inf_le_right h.out⟩
  monotone' _ _ l := sup_le_sup_right (inf_le_inf_right a l) b
theorem interval_projection_val_sub_le (b a : L) [Fact (b ≤ a)] (S T : L) (h : T ≤ S) :
    val (intervalProjection b a S) - val (intervalProjection b a T) ≤ 1 * (val S - val T) := by
  have hDistance := (ValuedLattice.distance_sup_right (T ⊓ a) (S ⊓ a) b).trans (ValuedLattice.distance_inf_right T S a)
  rw [ValuedLattice.valDist_of_le h, ValuedLattice.valDist_of_le (sup_le_sup_right (inf_le_inf_right a h) b)] at hDistance
  change val (S ⊓ a ⊔ b) - val b - (val (T ⊓ a ⊔ b) - val b) ≤ _
  linarith
def restrictInterval (b a : L) [h : Fact (b ≤ a)] (x : LatticeFiltration L) : LatticeFiltration (Set.Icc b a) :=
  mapBounded (intervalProjection b a) 1 (interval_projection_val_sub_le b a)
    (Subtype.ext (show ⊤ ⊓ a ⊔ b = a by rw [top_inf_eq, sup_eq_left.2 h.out]))
    (Subtype.ext (show ⊥ ⊓ a ⊔ b = b by rw [bot_inf_eq, bot_sup_eq])) x

theorem step_const (c a : ℝ) : (const c : LatticeFiltration L).step a = if a ≤ c then ⊤ else ⊥ := rfl
theorem step_indicator (S : L) (a : ℝ) : (indicatorFiltration S).step a = if a ≤ 0 then ⊤ else if a ≤ 1 then S else ⊥ := rfl
@[simp] theorem step_translate (x : LatticeFiltration L) (c a : ℝ) : (x.translate c).step a = x.step (a - c) := rfl
theorem step_scale (t : ℝ≥0) (x : LatticeFiltration L) (a : ℝ) :
    (scale t x).step a = if t = 0 then (const 0 : LatticeFiltration L).step a else x.step (a / t) := rfl
theorem step_scale_of_ne_zero {t : ℝ≥0} (ht : t ≠ 0) (x : LatticeFiltration L) (a : ℝ) : (scale t x).step a = x.step (a / t) :=
  ite_eq_right ht
theorem step_truncate (A : ℝ≥0) (x : LatticeFiltration L) (a : ℝ) :
    (truncate A x).step a = if a ≤ -A then ⊤ else if a ≤ A then x.step a else ⊥ := rfl
@[simp] theorem step_discretize (δ θ : ℝ) (hδ : 0 < δ) (x : LatticeFiltration L) (a : ℝ) :
    (discretize δ θ hδ x).step a = x.step (θ + δ * ⌈(a - θ) / δ⌉) := rfl
@[simp] theorem step_map {L' : Type*} [CompleteValuedLattice L'] (f : L →o L') (hVal) (ht) (x : LatticeFiltration L) (a : ℝ) :
    (mapPreserving f hVal ht x).step a = f (x.step a) := rfl
theorem step_const_of_le {c a : ℝ} (h : a ≤ c) : (const c : LatticeFiltration L).step a = ⊤ := ite_eq_left h
theorem step_const_of_lt {c a : ℝ} (h : c < a) : (const c : LatticeFiltration L).step a = ⊥ := ite_eq_right h.not_ge
theorem step_indicator_of_nonpos (S : L) {a : ℝ} (h : a ≤ 0) : (indicatorFiltration S).step a = ⊤ := ite_eq_left h
theorem step_indicator_of_pos_le_one (S : L) {a : ℝ} (h₀ : 0 < a) (h₁ : a ≤ 1) : (indicatorFiltration S).step a = S := by
  rw [step_indicator, ite_eq_right h₀.not_ge, ite_eq_left h₁]
theorem step_indicator_of_one_lt (S : L) {a : ℝ} (h : 1 < a) : (indicatorFiltration S).step a = ⊥ := by
  rw [step_indicator, ite_eq_right (by linarith), ite_eq_right h.not_ge]
@[simp] theorem translate_zero (x : LatticeFiltration L) : x.translate 0 = x := by ext a; simp
theorem translate_translate (x : LatticeFiltration L) (c d : ℝ) : (x.translate c).translate d = x.translate (c + d) := by
  ext a; simp only [step_translate]; congr 1; ring
@[simp] theorem step_map_bounded {L' : Type*} [CompleteValuedLattice L'] (f : L →o L') (C hVal ht hb) (x : LatticeFiltration L) (a : ℝ) :
    (mapBounded f C hVal ht hb x).step a = f (x.step a) := rfl
theorem step_sum (x y : LatticeFiltration L) (c : ℝ) :
    (sumFiltration x y).step c = ⨅ c' ∈ Set.Iio c, ⨆ a, x.step a ⊓ y.step (c' - a) := rfl
theorem step_comp (φ : ℝ → ℝ) (h : MonotoneLinearGrowth φ) (x : LatticeFiltration L) (a : ℝ) :
    (comp φ h x).step a = ⨆ b ∈ {b | a ≤ φ b}, x.step b := rfl
theorem step_finite_sup {ι : Type*} (s : Finset ι) (S : ι → L) (β : ι → ℝ) (h) (a : ℝ) :
    (finiteJoin s S β h).step a = ⨆ i ∈ s, ⨆ _ : a ≤ β i, S i := rfl
@[simp] theorem step_sup (x y : LatticeFiltration L) (a : ℝ) : (x ⊔ y).step a = x.step a ⊔ y.step a := rfl
@[simp] theorem step_inf (x y : LatticeFiltration L) (a : ℝ) : (x ⊓ y).step a = x.step a ⊓ y.step a := rfl
theorem coe_step_restrict (b a : L) [Fact (b ≤ a)] (x : LatticeFiltration L) (c : ℝ) : ((restrictInterval b a x).step c).1 = x.step c ⊓ a ⊔ b := rfl
theorem ext_of_dense {x y : LatticeFiltration L} {D : Set ℝ} (hD : Dense D) (h : ∀ a ∈ D, x.step a = y.step a) : x = y :=
  LatticeFiltration.ext (funext fun a => le_antisymm (FiltrationCriteria.step_le_of_dense hD (fun b hb => (h b hb).le) a)
    (FiltrationCriteria.step_le_of_dense hD (fun b hb => (h b hb).ge) a))
theorem le_of_dense {x y : LatticeFiltration L} {D : Set ℝ} (hD : Dense D) (h : ∀ a ∈ D, x.step a ≤ y.step a) : x ≤ y :=
  FiltrationCriteria.step_le_of_dense hD h
theorem exists_finite_step_representation {x : LatticeFiltration L} (hx : (Set.range x.step).Finite) : ∃ (n : ℕ) (β : Fin (n + 1) → ℝ),
    StrictMono β ∧ x.step (β 0) = ⊤ ∧ ∀ a, x.step a = ⨆ i, ⨆ _ : a ≤ β i, x.step (β i) :=
  FiltrationCriteria.exists_finite_step_representation hx
section ValuePreserving
variable {L' : Type*} [CompleteValuedLattice L'] (f : L →o L') (hVal : ∀ a, val (f a) = val a) (ht : f ⊤ = ⊤)
include hVal in
theorem map_bot_of_val_eq : f ⊥ = ⊥ := CompleteValuedLattice.eq_bot_of_val_nonpos (by rw [hVal, CompleteValuedLattice.val_bot])
theorem map_const (c : ℝ) : mapPreserving f hVal ht (const c) = const c := by
  ext a; simp only [step_map, step_const, apply_ite f, ht, map_bot_of_val_eq f hVal]
theorem map_indicator (S : L) : mapPreserving f hVal ht (indicatorFiltration S) = indicatorFiltration (f S) := by
  ext a; simp only [step_map, step_indicator, apply_ite f, ht, map_bot_of_val_eq f hVal]
theorem map_scale (t : ℝ≥0) (x : LatticeFiltration L) : mapPreserving f hVal ht (scale t x) = scale t (mapPreserving f hVal ht x) := by
  ext a; simp only [step_map, step_scale, step_const, apply_ite f, ht, map_bot_of_val_eq f hVal]
theorem map_truncate (A : ℝ≥0) (x : LatticeFiltration L) : mapPreserving f hVal ht (truncate A x) = truncate A (mapPreserving f hVal ht x) := by
  ext a; simp only [step_map, step_truncate, apply_ite f, ht, map_bot_of_val_eq f hVal]
end ValuePreserving
end LatticeFiltration

end LinearSystems
end

end RationalAbcReading.LocalGeometry
