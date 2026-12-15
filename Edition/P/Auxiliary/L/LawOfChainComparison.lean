/- Reading edition
Defines a law measure for two imported chains encoding rank mass, mean difference and
shifted overlaps, proves it exists, and derives chain distance identities, shift formulas
and bounds relating point distance to chain distance.
-/

module

public import P.Auxiliary.S.ShiftOverlapChainDistancePart2
import P.Auxiliary.C.ConvexPositivePartMomentRepresentation

@[expose] public section

open Filter Topology MeasureTheory Set
noncomputable section
namespace AuxiliaryTheory
namespace ImportedChain
open ValuedLattice ShiftValuedLattice
variable {L : Type*} [Lattice L] [ShiftValuedLattice L]

structure IsRelativeSpectralMeasure (F G : ImportedChain L) (μ : Measure ℝ) : Prop where
  mass : μ univ = ENNReal.ofReal (rank L)
  integrable : Integrable (fun a => a) μ
  mean : ∫ a, a ∂μ = F.volume3 - G.volume3
  pairing_eq_of_comparable : ∀ r, shiftOverlap F G r = ∫ a, max (a - r) 0 ∂μ

theorem exists_law (F G : ImportedChain L) : ∃ μ, IsRelativeSpectralMeasure F G μ := by
  obtain ⟨μ, hm, hi, he, hl⟩ := MeasureFacts.exists_measure_of_convex_asymptotics (convexOn_growth F G) (tendsto_shiftOverlap_atTop F G)
    (tendsto_shiftOverlap_atBot F G)
  exact ⟨μ, hm, hi, he, fun r => (hl r).symm⟩

namespace IsRelativeSpectralMeasure
variable {F G : ImportedChain L} {μ : Measure ℝ} (h : IsRelativeSpectralMeasure F G μ)
include h

theorem isFiniteMeasure2 : IsFiniteMeasure μ :=
  ⟨by rw [h.mass]; exact ENNReal.ofReal_lt_top⟩

theorem real_univ_eq_rank : μ.real univ = rank L := by
  rw [Measure.real, h.mass, ENNReal.toReal_ofReal ShiftValuedLattice.rank_nonneg2]

theorem reverse_overlap_eq_integral (r : ℝ) : shiftOverlap G F r = ∫ a, max (-a - r) 0 ∂μ := by
  have := h.isFiniteMeasure2
  have e : (fun a : ℝ => max (-a - r) 0) = fun a => max (a - -r) 0 - (a + r) := by
    funext a; rw [max_def, max_def]; split_ifs <;> linarith
  rw [e, integral_sub (g := fun a => a + r) (MeasureFacts.integrable_cutoff h.integrable (-r))
    (h.integrable.add (integrable_const r)), integral_add h.integrable (integrable_const r), h.mean,
    integral_const, smul_eq_mul, h.real_univ_eq_rank, ← h.pairing_eq_of_comparable, shiftOverlap_neg F G r]
  ring

theorem shift_sq_integrable_and_dist_eq (s : ℝ) :
    Integrable (fun a => (a + s) ^ 2) μ ∧ chainDist (F.shift s) G ^ 2 = ∫ a, (a + s) ^ 2 ∂μ := by
  have := h.isFiniteMeasure2
  have e (r : ℝ) : shiftOverlap (F.shift s) G r + shiftOverlap G (F.shift s) r =
      ∫ a, max ((a + s) - r) 0 ∂μ + ∫ a, max (-(a + s) - r) 0 ∂μ := by
    have e1 : shiftOverlap (F.shift s) G r = shiftOverlap F G (r - s) := by
      simp only [shiftOverlap, shifted_point_eq]
      rw [← ShiftValuedLattice.rel_shift_shift s F.pt, ← ShiftValuedLattice.shift_add, add_sub_cancel]
    have e2 : shiftOverlap G (F.shift s) r = shiftOverlap G F (r + s) := by
      simp only [shiftOverlap, shifted_point_eq, ← ShiftValuedLattice.shift_add]
    rw [e1, e2, h.pairing_eq_of_comparable, h.reverse_overlap_eq_integral]
    congr! 4 <;> ring
  obtain ⟨hi, hq⟩ := MeasureFacts.integral_sq_eq_twice_pos_parts (X := fun a => a + s) (by fun_prop)
    (h.integrable.add (integrable_const s)) (((integrableOn_shiftOverlap _ G).add
      (integrableOn_shiftOverlap G _)).congr_fun (fun r _ => e r) measurableSet_Ioi)
  exact ⟨hi, by rw [ImportedChain.chainDist_sq_eq_integral, hq]; simp only [e]⟩

theorem integrable_sq2 : Integrable (fun a => a ^ 2) μ := by
  simpa using (h.shift_sq_integrable_and_dist_eq 0).1

theorem chainDist_sq_eq_integral : chainDist F G ^ 2 = ∫ a, a ^ 2 ∂μ := by
  have e : F.shift 0 = F := ImportedChain.ext (by simp [ShiftValuedLattice.shift_zero2])
  simpa [e] using (h.shift_sq_integrable_and_dist_eq 0).2

end IsRelativeSpectralMeasure

theorem chainDist_shift_sq (s : ℝ) (F G : ImportedChain L) :
    chainDist (F.shift s) G ^ 2 = chainDist F G ^ 2 + 2 * s * (F.volume3 - G.volume3) + s ^ 2 * rank L := by
  obtain ⟨μ, h⟩ := exists_law F G
  have := h.isFiniteMeasure2
  have j : Integrable (fun a : ℝ => 2 * s * a) μ := h.integrable.const_mul (2 * s)
  have e (a : ℝ) : (a + s) ^ 2 = a ^ 2 + 2 * s * a + s ^ 2 := by ring
  simp_rw [(h.shift_sq_integrable_and_dist_eq s).2, h.chainDist_sq_eq_integral, e]
  rw [integral_add (f := fun a => a ^ 2 + 2 * s * a) (h.integrable_sq2.add j) (integrable_const _),
    integral_add h.integrable_sq2 j,
    integral_const_mul, h.mean, integral_const, smul_eq_mul, h.real_univ_eq_rank]
  ring

theorem dist_pt_le_sqrt_rank_mul_chainDist (F G : ImportedChain L) : dist2 F.pt G.pt ≤ √(rank L) * chainDist F G := by
  obtain ⟨μ, h⟩ := exists_law F G
  have := h.isFiniteMeasure2
  have hd : dist2 F.pt G.pt = shiftOverlap F G 0 + shiftOverlap G F 0 := by
    simp only [shiftOverlap, ShiftValuedLattice.shift_zero2, dist2, ValuedLattice.rel]
    rw [inf_comm G.pt]; linarith [ValuedLattice.val_sup_add_val_inf2 F.pt G.pt]
  rw [hd, h.pairing_eq_of_comparable, h.reverse_overlap_eq_integral, ← integral_add (MeasureFacts.integrable_cutoff h.integrable 0)
    (MeasureFacts.integrable_cutoff (X := fun a => -a) h.integrable.neg 0)]
  simp only [sub_zero, max_zero_add_max_neg_zero_eq_abs_self]
  refine (MeasureFacts.integral_abs_le_sqrt_mul_sqrt (X := fun a => a) h.integrable h.integrable_sq2).trans_eq ?_
  rw [h.real_univ_eq_rank, ← h.chainDist_sq_eq_integral, Real.sqrt_sq (chainDist_nonneg F G)]

theorem chainDist_le_of_overlaps_zero {F G : ImportedChain L} {δ : ℝ} (hδ : 0 ≤ δ) (h₁ : shiftOverlap F G δ = 0)
    (h₂ : shiftOverlap G F δ = 0) :
    chainDist F G ≤ δ * √(rank L) := by
  obtain ⟨μ, h⟩ := exists_law F G
  have := h.isFiniteMeasure2
  have hIntEqZeroIff2 := (integral_eq_zero_iff_of_nonneg (fun _ => le_max_right _ _)
    (MeasureFacts.integrable_cutoff h.integrable δ)).1 ((h.pairing_eq_of_comparable δ).symm.trans h₁)
  have hIntEqZeroIff := (integral_eq_zero_iff_of_nonneg (fun _ => le_max_right _ _)
    (MeasureFacts.integrable_cutoff (X := fun a => -a) h.integrable.neg δ)).1 ((h.reverse_overlap_eq_integral δ).symm.trans h₂)
  have hb : ∀ᵐ a ∂μ, a ^ 2 ≤ δ ^ 2 := by
    filter_upwards [hIntEqZeroIff2, hIntEqZeroIff] with a e1 e2
    simp only [Pi.zero_apply, max_eq_right_iff, sub_nonpos] at e1 e2
    nlinarith
  refine (pow_le_pow_iff_left₀ (chainDist_nonneg F G) (mul_nonneg hδ (Real.sqrt_nonneg _))
    two_ne_zero).1 ?_
  rw [h.chainDist_sq_eq_integral, mul_pow, Real.sq_sqrt ShiftValuedLattice.rank_nonneg2, ← h.real_univ_eq_rank]
  exact (integral_mono_ae h.integrable_sq2 (integrable_const _) hb).trans_eq (by simp [mul_comm])

end ImportedChain
end AuxiliaryTheory
