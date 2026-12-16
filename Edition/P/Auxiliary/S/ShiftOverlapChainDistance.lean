/- Reading edition
The relative excess after shifting is antitone, Lipschitz, convex and integrable
on the positive half-line. Rescaling yields a weighted bound on squared distance
and the triangle inequality when the distances are positive.
-/

module

public import P.Auxiliary.I.IntegrableLatticeChainDistance
import P.Auxiliary.A.AntitoneIntegrableTail
import P.Auxiliary.C.ContinuousMidpointConvexity

@[expose] public section

open Filter Topology MeasureTheory Set
noncomputable section
namespace AuxiliaryTheory
namespace IntegrableChain
open ValuedLattice ShiftValuedLattice
variable {L : Type*} [Lattice L] [ShiftValuedLattice L] (F G H : IntegrableChain L)

theorem shiftExcess_nonneg2 (r : ℝ) : 0 ≤ shiftExcess F G r := rel_nonneg _ _

theorem shiftExcess_antitone2 : Antitone (shiftExcess F G) := fun _ _ h => rel_anti_right _ (G.monotone_shift_pt h)

theorem shiftExcess_add_le (r r' : ℝ) : shiftExcess F H (r + r') ≤ shiftExcess F G r + shiftExcess G H r' := by
  have := rel_triangle F.pt (ShiftValuedLattice.shift r G.pt) (ShiftValuedLattice.shift (r + r') H.pt)
  rwa [shift_add, rel_shift_shift, ← shift_add] at this

theorem shiftExcess_neg (r : ℝ) : shiftExcess F G (-r) = shiftExcess G F r + (F.pointValue - G.pointValue) + r * rank L := by
  have h := val_sub_eq_rel_sub F.pt (ShiftValuedLattice.shift (-r) G.pt)
  have back : ShiftValuedLattice.shift r (ShiftValuedLattice.shift (-r) G.pt) = G.pt := by rw [shift_comm, shift_neg_shift2]
  rw [volumeShift, ← rel_shift_shift r (ShiftValuedLattice.shift (-r) G.pt), back] at h
  simp only [shiftExcess, pointValue]
  linarith

theorem shiftExcess_self {r : ℝ} (hr : 0 ≤ r) : shiftExcess F F r = 0 := rel_eq_zero_of_le (F.chain r hr)

theorem shiftExcess_sub_le {r r' : ℝ} (h : r ≤ r') : shiftExcess F G r - shiftExcess F G r' ≤ (r' - r) * rank L := by
  have h₁ := shiftExcess_add_le F G G r' (-(r' - r))
  rw [shiftExcess_neg, shiftExcess_self G (sub_nonneg.2 h), show r' + -(r' - r) = r by ring] at h₁
  linarith

theorem continuous_shiftExcess : Continuous (shiftExcess F G) := by
  refine (LipschitzWith.of_le_add_mul' (rank L) fun r r' => ?_).continuous
  have pos : 0 ≤ rank L * dist r r' := mul_nonneg rank_nonneg2 dist_nonneg
  rcases le_total r r' with h | h
  · rw [dist_comm, Real.dist_eq, abs_of_nonneg (sub_nonneg.2 h)]
    linarith [shiftExcess_sub_le F G h]
  · linarith [shiftExcess_antitone2 F G h]

theorem val_shift_inf_supermodular {β β' γ γ' : ℝ} (hβ : β ≤ β') (hγ : γ ≤ γ') :
    val (ShiftValuedLattice.shift β F.pt ⊓ ShiftValuedLattice.shift γ' G.pt) + val (ShiftValuedLattice.shift β' F.pt ⊓
        ShiftValuedLattice.shift γ G.pt) ≤
    val (ShiftValuedLattice.shift β' F.pt ⊓ ShiftValuedLattice.shift γ' G.pt) + val (ShiftValuedLattice.shift β F.pt ⊓
        ShiftValuedLattice.shift γ G.pt) := by
  have hF := F.monotone_shift_pt hβ
  have hG := G.monotone_shift_pt hγ
  rw [← val_sup_add_val_inf2, inf_inf_inf_comm, inf_eq_left.2 hF, inf_eq_right.2 hG]
  exact add_le_add_left (val_mono (sup_le (inf_le_inf_right _ hF) (inf_le_inf_left _ hG))) _

theorem val_shift_inf_eq (β γ : ℝ) : val (ShiftValuedLattice.shift β F.pt ⊓ ShiftValuedLattice.shift γ G.pt) =
    F.pointValue + β * rank L - shiftExcess F G (γ - β) := by
  rw [shiftExcess, ← rel_shift_shift β, ← shift_add, add_sub_cancel, rel, volumeShift, pointValue, sub_sub_cancel]

theorem convexOn_shiftOverlap : ConvexOn ℝ univ (shiftExcess F G) := by
  refine convexOn_univ_of_midpoint_convex (continuous_shiftExcess F G) fun r h pos => ?_
  have := val_shift_inf_supermodular F G pos (le_add_of_nonneg_right pos : r ≤ r + h)
  simp only [val_shift_inf_eq, sub_zero, add_sub_cancel_right] at this
  linarith

theorem integrableOn_comp_mul {φ : ℝ → ℝ} (h : IntegrableOn φ (Ioi 0)) {t : ℝ} (ht : 0 < t) :
    IntegrableOn (fun r => φ (t * r)) (Ioi 0) :=
  (integrableOn_Ioi_comp_mul_left_iff φ 0 ht).2 (by rwa [mul_zero])

theorem integrableOn_shiftExcess : IntegrableOn (shiftExcess F G) (Ioi 0) := by
  have hHalfPos : (0:ℝ) < 1 / 2 := one_half_pos
  refine ((integrableOn_comp_mul F.integrablePtToShiftBase hHalfPos).add (integrableOn_comp_mul G.integrableBaseToShiftPt hHalfPos)).mono_nonneg
    (continuous_shiftExcess F G).aestronglyMeasurable (.of_forall (shiftExcess_nonneg2 F G)) (.of_forall fun r => ?_)
  have := shiftExcess_add_le F o G (1 / 2 * r) (1 / 2 * r)
  rwa [← add_mul, add_halves, one_mul] at this

theorem tendsto_shiftExcess_atTop : Tendsto (shiftExcess F G) atTop (𝓝 0) :=
  tendsto_zero_of_antitone_integrableOn (shiftExcess_antitone2 F G) (shiftExcess_nonneg2 F G) (integrableOn_shiftExcess F G)

theorem tendsto_shiftExcess_atBot : Tendsto (fun r => shiftExcess F G r + r * rank L) atBot (𝓝 (F.pointValue - G.pointValue)) := by
  have := ((tendsto_shiftExcess_atTop G F).comp tendsto_neg_atBot_atTop).add_const (F.pointValue - G.pointValue)
  rw [zero_add] at this
  refine this.congr fun r => ?_
  have h := shiftExcess_neg F G (-r)
  rw [neg_neg] at h
  simp only [Function.comp, h]
  ring

theorem chainDist_nonneg : 0 ≤ chainDist F G := Real.sqrt_nonneg _

theorem chainDist_sq_eq_integral : chainDist F G ^ 2 = 2 * ∫ r in Ioi (0:ℝ), (shiftExcess F G r + shiftExcess G F r) :=
  Real.sq_sqrt (mul_nonneg zero_le_two (integral_nonneg fun r => add_nonneg (shiftExcess_nonneg2 F G r) (shiftExcess_nonneg2 G F r)))

theorem chainDist_sq_le_weighted {t t' : ℝ} (ht : 0 < t) (ht' : 0 < t') (sum : t + t' = 1) :
    chainDist F H ^ 2 ≤ chainDist F G ^ 2 / t + chainDist G H ^ 2 / t' := by
  have int : ∀ F G : IntegrableChain L, IntegrableOn (fun r => shiftExcess F G r + shiftExcess G F r) (Ioi 0) := fun F G =>
    (integrableOn_shiftExcess F G).add (integrableOn_shiftExcess G F)
  have scale : ∀ (F G : IntegrableChain L) {t : ℝ}, 0 < t →
      chainDist F G ^ 2 / t = 2 * ∫ r in Ioi 0, (shiftExcess F G (t * r) + shiftExcess G F (t * r)) := fun F G t ht => by
    rw [integral_comp_mul_left_Ioi (fun r => shiftExcess F G r + shiftExcess G F r) 0 ht, mul_zero,
        chainDist_sq_eq_integral, smul_eq_mul]
    ring
  have i₁ := integrableOn_comp_mul (int F G) ht
  have i₂ := integrableOn_comp_mul (int G H) ht'
  rw [scale F G ht, scale G H ht', chainDist_sq_eq_integral, ← mul_add, ← integral_add i₁ i₂]
  refine mul_le_mul_of_nonneg_left (integral_mono (int F H) (i₁.add i₂) fun r => ?_) zero_le_two
  have h₁ := shiftExcess_add_le F G H (t * r) (t' * r)
  have h₂ := shiftExcess_add_le H G F (t' * r) (t * r)
  rw [← add_mul, sum, one_mul] at h₁
  rw [← add_mul, add_comm t', sum, one_mul] at h₂
  dsimp only
  linarith

theorem chainDist_triangle_of_pos (h₁ : 0 < chainDist F G) (h₂ : 0 < chainDist G H) : chainDist F H ≤ chainDist F G + chainDist G H := by
  have pos := add_pos h₁ h₂
  have := chainDist_sq_le_weighted F G H (div_pos h₁ pos) (div_pos h₂ pos) (by rw [← add_div, div_self pos.ne'])
  refine le_of_sq_le_sq (this.trans_eq ?_) pos.le
  field_simp

end IntegrableChain
end AuxiliaryTheory
