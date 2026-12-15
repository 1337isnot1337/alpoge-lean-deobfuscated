/- Reading edition
Defines meets of shifted chains, a distance potential and a stepwise join path, proving
continuity and squared distance identities that telescope toward a weighted convexity
bound in the limit.
-/

module

public import P.Auxiliary.C.ChainLatticeSupInfDistance
import P.Auxiliary.R.RealAnalysisForTelescopingBounds

@[expose] public section

open Filter Topology MeasureTheory Set
noncomputable section
namespace AuxiliaryTheory.EnvelopeBounds
open ImportedChain ShiftValuedLattice ValuedLattice
variable {L : Type*} [Lattice L] [ShiftValuedLattice L] (F G H : ImportedChain L)

def leadingCoefficientSpace (β γ : ℝ) : ImportedChain L := (F.shift β).inf2 (G.shift γ)
def term (τ s : ℝ) : ImportedChain L := leadingCoefficientSpace F G (τ * s) (-(1 - τ) * s)
def toBoundedStep (τ a δ : ℝ) : ℕ → ImportedChain L
  | 0 => term F G τ a
  | k + 1 => (toBoundedStep τ a δ k).sup2 (term F G τ (a + (k + 1) * δ))
def cut2 (s : ℝ) : ℝ := ((F.shift s).inf2 G).volume3
def distancePotential (τ s : ℝ) : ℝ :=
  dist H ((F.shift s).inf2 G) ^ 2 - 2 * (1 - τ) * (s * cut2 F G s - ∫ r in (0:ℝ)..s, cut2 F G r)

theorem pointwise_formula (β γ : ℝ) :
    (leadingCoefficientSpace F G β γ).pt = ShiftValuedLattice.shift β F.pt ⊓ ShiftValuedLattice.shift γ G.pt := rfl

theorem shifted_meet_eq_shift (β γ : ℝ) : leadingCoefficientSpace F G β γ = ((F.shift (β - γ)).inf2 G).shift γ := by
  ext1
  rw [pointwise_formula, shifted_point_eq, inf_pt, shifted_point_eq, OrderIso.map_inf, ← ShiftValuedLattice.shift_add, add_sub_cancel]

theorem dist_sq_shifted_meet (β γ : ℝ) : dist H (leadingCoefficientSpace F G β γ) ^ 2 = dist H ((F.shift (β - γ)).inf2 G) ^ 2 +
    2 * γ * (cut2 F G (β - γ) - H.volume3) + γ ^ 2 * rank L := by
  rw [shifted_meet_eq_shift, dist_comm, ImportedChain.dist_shift_sq, dist_comm]
  rfl

theorem dist_sq_term (τ s : ℝ) : dist H (term F G τ s) ^ 2 = dist H ((F.shift s).inf2 G) ^ 2 -
    2 * (1 - τ) * s * (cut2 F G s - H.volume3) + ((1 - τ) * s) ^ 2 * rank L := by
  rw [term, dist_sq_shifted_meet, show τ * s - -(1 - τ) * s = s by ring]
  ring

theorem signedStep_eq (s : ℝ) : cut2 F G s = G.volume3 - shiftOverlap G F s := by
  unfold cut2 ImportedChain.volume3 ImportedChain.shiftOverlap ValuedLattice.rel
  rw [inf_pt, shifted_point_eq, inf_comm]
  ring

theorem shift_neg_inf_eq_shift_swap (r : ℝ) : (F.shift (-r)).inf2 G = ((G.shift r).inf2 F).shift (-r) := by
  ext1
  simp only [inf_pt, shifted_point_eq, OrderIso.map_inf, ShiftValuedLattice.shift_neg_shift2, inf_comm]

theorem meet_volume_neg (r : ℝ) : cut2 F G (-r) = cut2 G F r - r * rank L := by
  unfold cut2
  rw [shift_neg_inf_eq_shift_swap, ImportedChain.volume_shift2]
  ring

theorem monotone_meet_volume : Monotone (cut2 F G) := fun _ _ h =>
  ValuedLattice.val_mono (inf_le_inf_right _ (ImportedChain.monotone_shift_pt F h))

theorem continuous_meet_volume : Continuous (cut2 F G) :=
  ImportedChain.continuous_volume.comp (ImportedChain.continuous_shift_inf F G)

private theorem continuous_dist_shift_inf : Continuous fun s => dist H ((F.shift s).inf2 G) :=
  continuous_const.dist (ImportedChain.continuous_shift_inf F G)

theorem continuous_distancePotential (τ : ℝ) : Continuous (distancePotential F G H τ) := by
  have := intervalIntegral.continuous_primitive
    ((continuous_meet_volume F G).intervalIntegrable (μ := volume)) 0
  have := continuous_dist_shift_inf F G H
  have := continuous_meet_volume F G
  unfold distancePotential
  fun_prop

theorem continuous_dist_sq_term (τ : ℝ) : Continuous fun s => dist H (term F G τ s) ^ 2 := by
  simp_rw [dist_sq_term]
  have := continuous_dist_shift_inf F G H
  have := continuous_meet_volume F G
  fun_prop

variable {τ : ℝ} (hτ : τ ∈ Icc (0:ℝ) 1)

theorem term_le_bounded_step (τ a δ : ℝ) {j k : ℕ} (h : j ≤ k) :
    (term F G τ (a + j * δ)).pt ≤ (toBoundedStep F G τ a δ k).pt := by
  induction k with
  | zero => simp [Nat.le_zero.mp h, toBoundedStep]
  | succ k ih =>
    rcases Nat.le_succ_iff.mp h with h | rfl
    · exact (ih h).trans le_sup_left
    · simp [toBoundedStep]

theorem to_bounded_step_le {τ a δ : ℝ} {k : ℕ} {x : L} (h : ∀ j ≤ k, (term F G τ (a + j * δ)).pt ≤ x) :
    (toBoundedStep F G τ a δ k).pt ≤ x := by
  induction k with
  | zero => simpa [toBoundedStep] using h 0 le_rfl
  | succ k ih =>
    exact sup_le (ih fun j hj => h j (hj.trans k.le_succ)) (by exact_mod_cast h (k + 1) le_rfl)

include hτ

theorem bounded_step_inf_next_term (a : ℝ) {δ : ℝ} (hδ : 0 ≤ δ) (k : ℕ) :
    (toBoundedStep F G τ a δ k).inf2 (term F G τ (a + (k + 1) * δ)) =
      leadingCoefficientSpace F G (τ * (a + k * δ)) (-(1 - τ) * (a + (k + 1) * δ)) := by
  have h0 := hτ.1
  have h1 : 0 ≤ 1 - τ := sub_nonneg.mpr hτ.2
  ext1
  refine le_antisymm (le_inf (inf_le_left.trans (to_bounded_step_le F G fun j hj =>
    inf_le_left.trans (ImportedChain.monotone_shift_pt F (by gcongr))))
      (inf_le_right.trans inf_le_right)) (le_inf ?_ ?_)
  · exact (inf_le_inf_left _ (ImportedChain.monotone_shift_pt G (by nlinarith [mul_nonneg h1 hδ]))).trans
      (term_le_bounded_step F G τ a δ le_rfl)
  · exact inf_le_inf_right _ (ImportedChain.monotone_shift_pt F (by nlinarith [mul_nonneg h0 hδ]))

theorem combined_span_mono (s : ℝ) {δ : ℝ} (hδ : 0 ≤ δ) : dist H (term F G τ s) ^ 2 -
    dist H (leadingCoefficientSpace F G (τ * (s - δ)) (-(1 - τ) * s)) ^ 2 ≤
      distancePotential F G H τ s - distancePotential F G H τ (s - τ * δ) := by
  have hss : s - τ * δ ≤ s := by nlinarith [mul_nonneg hτ.1 hδ]
  have hc := continuous_meet_volume F G
  have hint : (s - (s - τ * δ)) * cut2 F G (s - τ * δ) ≤
      (∫ r in (0:ℝ)..s, cut2 F G r) - ∫ r in (0:ℝ)..(s - τ * δ), cut2 F G r := by
    rw [intervalIntegral.integral_interval_sub_left (hc.intervalIntegrable _ _)
      (hc.intervalIntegrable _ _)]
    simpa using intervalIntegral.integral_mono_on (μ := volume)
      (f := fun _ => cut2 F G (s - τ * δ)) hss
      intervalIntegrable_const (hc.intervalIntegrable _ _) (fun r hr => monotone_meet_volume F G hr.1)
  rw [dist_sq_shifted_meet, show τ * (s - δ) - -(1 - τ) * s = s - τ * δ by ring, dist_sq_term]
  unfold distancePotential
  nlinarith [mul_le_mul_of_nonneg_left hint (sub_nonneg.mpr hτ.2)]

theorem dist_sq_bounded_step_le (a : ℝ) {δ : ℝ} (hδ : 0 ≤ δ) (k : ℕ) :
    dist H (toBoundedStep F G τ a δ k) ^ 2 ≤ dist H (term F G τ a) ^ 2 +
      ∑ j ∈ Finset.range k,
        (distancePotential F G H τ (a + (j + 1) * δ) - distancePotential F G H τ (a + (j + 1) * δ - τ * δ)) := by
  induction k with
  | zero => simp [toBoundedStep]
  | succ k ih =>
    have h := ImportedChain.dist_sq_sup_add_dist_sq_inf_le H (toBoundedStep F G τ a δ k) (term F G τ (a + (k + 1) * δ))
    have := combined_span_mono F G H hτ (a + (k + 1) * δ) hδ
    rw [bounded_step_inf_next_term F G hτ a hδ k] at h
    rw [show a + ((k:ℝ) + 1) * δ - δ = a + k * δ by ring] at this
    rw [Finset.sum_range_succ, toBoundedStep]
    linarith

theorem rel_term_le (s t : ℝ) : rel (term F G τ s).pt (term F G τ t).pt ≤ |s - t| * rank L := by
  simp only [term, pointwise_formula]
  refine (rel_inf_right_le2 _ _ _).trans ((add_le_add
    ((rel_mono_left inf_le_left _).trans (ImportedChain.rel_shift_le_abs_sub_mul_rank F _ _))
    ((rel_mono_left inf_le_right _).trans (ImportedChain.rel_shift_le_abs_sub_mul_rank G _ _))).trans ?_)
  rw [← mul_sub, ← mul_sub, abs_mul, abs_mul, abs_neg, abs_of_nonneg hτ.1,
    abs_of_nonneg (sub_nonneg.mpr hτ.2)]
  linarith

omit hτ

theorem endpoint_bound_eq_overlap_integrals (τ c : ℝ) :
    dist H (term F G τ (-c)) ^ 2 + τ * (distancePotential F G H τ c - distancePotential F G H τ (-c)) =
    (1 - τ) * dist H ((G.shift c).inf2 F) ^ 2 + τ * dist H ((F.shift c).inf2 G) ^ 2 -
      τ * (1 - τ) * (2 * (((∫ r in (0:ℝ)..c, shiftOverlap F G r) - c * shiftOverlap F G c) +
        ((∫ r in (0:ℝ)..c, shiftOverlap G F r) - c * shiftOverlap G F c))) := by
  have e : ∀ (X Y : ImportedChain L) r, shiftOverlap Y X r = Y.volume3 - cut2 X Y r := fun X Y r => by
    rw [signedStep_eq]; ring
  have hIntegralEqVolumeSub : ∀ X Y : ImportedChain L,
      ∫ r in (0:ℝ)..c, shiftOverlap Y X r = c * Y.volume3 - ∫ r in (0:ℝ)..c, cut2 X Y r := fun X Y => by
    simp_rw [e X Y]
    rw [intervalIntegral.integral_sub intervalIntegrable_const
      ((continuous_meet_volume X Y).intervalIntegrable _ _)]
    simp
  have hNegCutIntegralEq : ∫ r in (0:ℝ)..(-c), cut2 F G r =
      -(∫ r in (0:ℝ)..c, cut2 G F r) + rank L * c ^ 2 / 2 := by
    have h := intervalIntegral.integral_comp_neg (a := 0) (b := c) (fun r => cut2 F G r)
    simp only [meet_volume_neg, neg_zero] at h
    rw [intervalIntegral.integral_sub ((continuous_meet_volume G F).intervalIntegrable _ _)
      ((continuous_mul_const _).intervalIntegrable _ _),
      intervalIntegral.integral_mul_const, integral_id,
      intervalIntegral.integral_symm (0:ℝ) (-c)] at h
    linarith
  have hX : dist H ((F.shift (-c)).inf2 G) ^ 2 =
      dist H ((G.shift c).inf2 F) ^ 2 - 2 * c * (cut2 G F c - H.volume3) + c ^ 2 * rank L := by
    rw [shift_neg_inf_eq_shift_swap, dist_comm, ImportedChain.dist_shift_sq, dist_comm]
    unfold cut2
    ring
  unfold distancePotential
  rw [dist_sq_term, hX, meet_volume_neg, hNegCutIntegralEq, hIntegralEqVolumeSub F G, hIntegralEqVolumeSub G F, e G F c, e F G c]
  ring

theorem tendsto_bound (τ : ℝ) :
    Tendsto (fun c => dist H (term F G τ (-c)) ^ 2 + τ * (distancePotential F G H τ c - distancePotential F G H τ (-c)))
      atTop (𝓝 ((1 - τ) * dist H F ^ 2 + τ * dist H G ^ 2 - τ * (1 - τ) * dist F G ^ 2)) := by
  simp_rw [endpoint_bound_eq_overlap_integrals]
  have d (X Y : ImportedChain L) := ((tendsto_const_nhds (x := H)).dist (ImportedChain.tendsto_shift_inf_atTop X Y)).pow 2
  have i (X Y : ImportedChain L) := tendsto_integral_sub_mul (ImportedChain.shiftOverlap_antitone X Y)
    (ImportedChain.shiftOverlap_nonneg X Y) (ImportedChain.integrableOn_pair X Y)
  rw [ImportedChain.dist_sq_eq_integral_shiftOverlap F G, integral_add (ImportedChain.integrableOn_pair F G) (ImportedChain.integrableOn_pair G F)]
  exact ((tendsto_const_nhds.mul (d G F)).add (tendsto_const_nhds.mul (d F G))).sub
    (tendsto_const_nhds.mul (tendsto_const_nhds.mul ((i F G).add (i G F))))

end AuxiliaryTheory.EnvelopeBounds
