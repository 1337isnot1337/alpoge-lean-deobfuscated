/- Reading edition
Bounds dist^2 to finite joins of shifted meets via distancePotential for τ ∈ [0, 1]
and δ ≥ 0. Proves the endpoint limit (1-τ)d(H,F)^2 + τ d(H,G)^2 - τ(1-τ)d(F,G)^2.
-/

module

public import P.Auxiliary.C.ChainLatticeDistanceAndShiftLimits
import P.Auxiliary.I.IntegralTailsAndShiftedGridBounds

@[expose] public section

open Filter Topology MeasureTheory Set
noncomputable section
namespace AuxiliaryTheory.ShiftedMeetEnvelope
open IntegrableChain ShiftValuedLattice ValuedLattice
variable {L : Type*} [Lattice L] [ShiftValuedLattice L] (F G H : IntegrableChain L)

def shiftedMeet (β γ : ℝ) : IntegrableChain L := (F.shift β).inf2 (G.shift γ)
def term (τ s : ℝ) : IntegrableChain L := shiftedMeet F G (τ * s) (-(1 - τ) * s)
def partialJoin (τ a δ : ℝ) : ℕ → IntegrableChain L
  | 0 => term F G τ a
  | k + 1 => (partialJoin τ a δ k).sup2 (term F G τ (a + (k + 1) * δ))
def meetVolume (s : ℝ) : ℝ := ((F.shift s).inf2 G).pointValue
def distancePotential (τ s : ℝ) : ℝ :=
  dist H ((F.shift s).inf2 G) ^ 2 - 2 * (1 - τ) * (s * meetVolume F G s - ∫ r in (0:ℝ)..s, meetVolume F G r)

theorem shifted_meet_pt (β γ : ℝ) : (shiftedMeet F G β γ).pt = ShiftValuedLattice.shift β F.pt ⊓
    ShiftValuedLattice.shift γ G.pt := rfl

theorem shifted_meet_eq_shift (β γ : ℝ) : shiftedMeet F G β γ = ((F.shift (β - γ)).inf2 G).shift γ :=
  IntegrableChain.ext (by simp only [shifted_meet_pt, shift_pt, inf_pt, OrderIso.map_inf, ← shift_add, add_sub_cancel])

theorem dist_sq_shifted_meet (β γ : ℝ) : dist H (shiftedMeet F G β γ) ^ 2 = dist H ((F.shift (β - γ)).inf2 G) ^ 2 +
    2 * γ * (meetVolume F G (β - γ) - H.pointValue) + γ ^ 2 * rank L := by
  rw [shifted_meet_eq_shift, dist_comm, dist_shift_sq, dist_comm, meetVolume]

theorem dist_sq_term (τ s : ℝ) : dist H (term F G τ s) ^ 2 = dist H ((F.shift s).inf2 G) ^ 2 -
    2 * (1 - τ) * s * (meetVolume F G s - H.pointValue) + ((1 - τ) * s) ^ 2 * rank L := by
  rw [term, dist_sq_shifted_meet, show τ * s - -(1 - τ) * s = s by ring]; ring

theorem meet_volume_eq_sub_shiftOverlap (s : ℝ) : meetVolume F G s = G.pointValue - shiftExcess G F s := by
  simp only [meetVolume, pointValue, shiftExcess, rel, inf_pt, shift_pt, inf_comm G.pt, sub_sub_cancel]

theorem shift_neg_inf_eq_shift_swap (r : ℝ) : (F.shift (-r)).inf2 G = ((G.shift r).inf2 F).shift (-r) :=
  IntegrableChain.ext (by simp only [shift_pt, inf_pt, OrderIso.map_inf, shift_neg_shift2, inf_comm])

theorem meet_volume_neg (r : ℝ) : meetVolume F G (-r) = meetVolume G F r - r * rank L := by
  rw [meetVolume, shift_neg_inf_eq_shift_swap, volume_shift2, meetVolume]; ring

theorem monotone_meet_volume : Monotone (meetVolume F G) := fun _ _ h => val_mono (inf_le_inf_right _ (F.monotone_shift_pt h))

theorem continuous_meet_volume : Continuous (meetVolume F G) := continuous_volume.comp (continuous_shift_inf F G)

theorem continuous_distancePotential (τ : ℝ) : Continuous (distancePotential F G H τ) := by
  have h₁ := continuous_shift_inf F G
  have h₂ := continuous_meet_volume F G
  have h₃ : Continuous fun s => ∫ r in (0:ℝ)..s, meetVolume F G r :=
    continuous_iff_continuousAt.2 fun s => (h₂.integral_hasStrictDerivAt 0 s).hasDerivAt.continuousAt
  unfold distancePotential
  fun_prop

theorem continuous_dist_sq_term (τ : ℝ) : Continuous fun s => dist H (term F G τ s) ^ 2 := by
  have h₁ := continuous_shift_inf F G
  have h₂ := continuous_meet_volume F G
  simp only [dist_sq_term]
  fun_prop

variable {τ : ℝ} (hτ : τ ∈ Icc (0:ℝ) 1)

theorem term_le_partial_join (τ a δ : ℝ) {j k : ℕ} (h : j ≤ k) : (term F G τ (a + j * δ)).pt ≤ (partialJoin F G τ a δ k).pt := by
  induction k, h using Nat.le_induction with
  | base =>
    rcases j with _ | j
    · simp [partialJoin]
    · rw [Nat.cast_succ]; exact le_sup_right
  | succ k _ ih => exact ih.trans le_sup_left

theorem partial_join_le {τ a δ : ℝ} {k : ℕ} {x : L} (h : ∀ j ≤ k, (term F G τ (a + j * δ)).pt ≤ x) :
    (partialJoin F G τ a δ k).pt ≤ x := by
  induction k with
  | zero => simpa [partialJoin] using h 0 le_rfl
  | succ k ih => exact sup_le (ih fun j hj => h j (hj.trans k.le_succ)) (by simpa using h (k + 1) le_rfl)

include hτ

theorem partial_join_inf_next_term (a : ℝ) {δ : ℝ} (hδ : 0 ≤ δ) (k : ℕ) :
    (partialJoin F G τ a δ k).inf2 (term F G τ (a + (k + 1) * δ)) =
      shiftedMeet F G (τ * (a + k * δ)) (-(1 - τ) * (a + (k + 1) * δ)) := by
  have upper : (partialJoin F G τ a δ k).pt ≤ ShiftValuedLattice.shift (τ * (a + k * δ)) F.pt := partial_join_le F G fun j hj =>
    inf_le_left.trans (F.monotone_shift_pt (by have := hτ.1; gcongr))
  refine IntegrableChain.ext (le_antisymm (inf_le_inf upper inf_le_right)
    (le_inf (le_trans ?_ (term_le_partial_join F G τ a δ le_rfl)) ?_))
  · exact inf_le_inf_left _ (G.monotone_shift_pt (by nlinarith [mul_nonneg (sub_nonneg.2 hτ.2) hδ]))
  · exact inf_le_inf_right _ (F.monotone_shift_pt (by nlinarith [mul_nonneg hτ.1 hδ]))

theorem dist_sq_step_le_potential_sub (s : ℝ) {δ : ℝ} (hδ : 0 ≤ δ) : dist H (term F G τ s) ^ 2 -
    dist H (shiftedMeet F G (τ * (s - δ)) (-(1 - τ) * s)) ^ 2 ≤ distancePotential F G H τ s -
        distancePotential F G H τ (s - τ * δ) := by
  have t₀ : 0 ≤ τ * δ := mul_nonneg hτ.1 hδ
  have int := fun a b => (monotone_meet_volume F G).intervalIntegrable (μ := volume) (a := a) (b := b)
  have low : ∫ _ in (s - τ * δ)..s, meetVolume F G (s - τ * δ) ≤ ∫ r in (s - τ * δ)..s, meetVolume F G r :=
    intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const (int ..) fun r hr => monotone_meet_volume F G hr.1
  rw [intervalIntegral.integral_const, sub_sub_cancel, smul_eq_mul,
    ← intervalIntegral.integral_interval_sub_left (int 0 s) (int 0 _)] at low
  rw [dist_sq_term, dist_sq_shifted_meet, show τ * (s - δ) - -(1 - τ) * s = s - τ * δ by ring, distancePotential, distancePotential]
  nlinarith [mul_le_mul_of_nonneg_left low (sub_nonneg.2 hτ.2)]

theorem dist_sq_partial_join_le (a : ℝ) {δ : ℝ} (hδ : 0 ≤ δ) (k : ℕ) :
    dist H (partialJoin F G τ a δ k) ^ 2 ≤ dist H (term F G τ a) ^ 2 +
      ∑ j ∈ Finset.range k, (distancePotential F G H τ (a + (j + 1) * δ) - distancePotential F G H τ (a + (j + 1) * δ - τ * δ)) := by
  induction k with
  | zero => simp [partialJoin]
  | succ k ih =>
    have sub := dist_sq_sup_add_dist_sq_inf_le H (partialJoin F G τ a δ k) (term F G τ (a + (k + 1) * δ))
    have step := dist_sq_step_le_potential_sub F G H hτ (a + (k + 1) * δ) hδ
    rw [show a + (k + 1) * δ - δ = a + k * δ by ring] at step
    rw [partial_join_inf_next_term F G hτ a hδ] at sub
    rw [Finset.sum_range_succ, partialJoin]
    linarith

theorem rel_term_le (s t : ℝ) : rel (term F G τ s).pt (term F G τ t).pt ≤ |s - t| * rank L := by
  have h₁ := (rel_mono_left (inf_le_left : (term F G τ s).pt ≤ _) _).trans (rel_shift_le_abs_sub_mul_rank F (τ * s) (τ * t))
  have h₂ := (rel_mono_left (inf_le_right : (term F G τ s).pt ≤ _) _).trans
    (rel_shift_le_abs_sub_mul_rank G (-(1 - τ) * s) (-(1 - τ) * t))
  rw [← mul_sub, abs_mul, abs_of_nonneg hτ.1] at h₁
  rw [← mul_sub, abs_mul, abs_neg, abs_of_nonneg (sub_nonneg.2 hτ.2)] at h₂
  exact (rel_inf_right_le2 ..).trans ((add_le_add h₁ h₂).trans_eq (by ring))

omit hτ

theorem endpoint_bound_eq_overlap_integrals (τ c : ℝ) : dist H (term F G τ (-c)) ^ 2 + τ * (distancePotential F G H τ c -
    distancePotential F G H τ (-c)) =
    (1 - τ) * dist H ((G.shift c).inf2 F) ^ 2 + τ * dist H ((F.shift c).inf2 G) ^ 2 - τ * (1 - τ) *
      (2 * (((∫ r in (0:ℝ)..c, shiftExcess F G r) - c * shiftExcess F G c) + ((∫ r in (0:ℝ)..c,
          shiftExcess G F r) - c * shiftExcess G F c))) := by
  have right : ∀ F G : IntegrableChain L, ∫ r in (0:ℝ)..c, meetVolume F G r = c * G.pointValue - ∫ r in (0:ℝ)..c, shiftExcess G F r := fun F G => by
    simp only [meet_volume_eq_sub_shiftOverlap]
    rw [intervalIntegral.integral_sub intervalIntegrable_const (shiftExcess_antitone G F).intervalIntegrable]
    simp
  have left : ∫ r in (0:ℝ)..(-c), meetVolume F G r = c ^ 2 / 2 * rank L - ∫ r in (0:ℝ)..c, meetVolume G F r := by
    have flip := intervalIntegral.integral_comp_neg (a := 0) (b := c) (meetVolume F G)
    simp only [meet_volume_neg] at flip
    rw [intervalIntegral.integral_sub (monotone_meet_volume G F).intervalIntegrable
      ((continuous_mul_const (rank L)).intervalIntegrable ..), intervalIntegral.integral_mul_const,
      integral_id, neg_zero, intervalIntegral.integral_symm 0 (-c)] at flip
    linarith
  have hDistSqEq : dist H ((F.shift (-c)).inf2 G) ^ 2 =
      dist H ((G.shift c).inf2 F) ^ 2 - 2 * c * (meetVolume G F c - H.pointValue) + c ^ 2 * rank L := by
    rw [shift_neg_inf_eq_shift_swap, dist_comm, dist_shift_sq, dist_comm, meetVolume]; ring
  rw [dist_sq_term, distancePotential, distancePotential, hDistSqEq, left, right, right, meet_volume_neg, meet_volume_eq_sub_shiftOverlap, meet_volume_eq_sub_shiftOverlap]
  ring

theorem tendsto_bound (τ : ℝ) :
    Tendsto (fun c => dist H (term F G τ (-c)) ^ 2 + τ * (distancePotential F G H τ c - distancePotential F G H τ (-c))) atTop
      (𝓝 ((1 - τ) * dist H F ^ 2 + τ * dist H G ^ 2 - τ * (1 - τ) * dist F G ^ 2)) := by
  have tail := fun F G : IntegrableChain L => tendsto_integral_sub_mul (shiftExcess_antitone F G)
      (shiftExcess_nonneg F G) (integrableOn_pair F G)
  have hTendstoDistSq := fun F G : IntegrableChain L => (tendsto_const_nhds (x := H).dist (tendsto_shift_inf_atTop F G)).pow 2
  simp only [endpoint_bound_eq_overlap_integrals]
  rw [dist_sq_eq_integral_shiftExcess F G, integral_add (integrableOn_pair F G) (integrableOn_pair G F)]
  exact (((hTendstoDistSq G F).const_mul _).add ((hTendstoDistSq F G).const_mul _)).sub
    ((((tail F G).add (tail G F)).const_mul 2).const_mul _)

end AuxiliaryTheory.ShiftedMeetEnvelope
