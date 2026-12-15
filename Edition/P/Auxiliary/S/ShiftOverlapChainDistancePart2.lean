/- Reading edition
Develops shift overlap between imported chains, proving nonnegativity, monotonicity,
continuity, convexity, integrability and decay, then defines chain distance and derives a
weighted inequality and the triangle inequality.
-/

module

public import P.Auxiliary.I.ImportedChainsOverShiftValuedLattices
import P.Auxiliary.A.AntitoneIntegrableTailLemmas
import P.Auxiliary.M.MidpointConvexImpliesConvexReal

@[expose] public section

open Filter Topology MeasureTheory Set
noncomputable section
namespace AuxiliaryTheory
namespace ImportedChain
open ValuedLattice ShiftValuedLattice
variable {L : Type*} [Lattice L] [ShiftValuedLattice L] (F G H : ImportedChain L)

theorem shiftOverlap_nonneg2 (r : ℝ) : 0 ≤ shiftOverlap F G r := rel_nonneg _ _

theorem shiftOverlap_antitone2 : Antitone (shiftOverlap F G) := fun _ _ h => rel_anti_right _ (ImportedChain.monotone_shift_pt G h)

theorem shiftOverlap_add_le (r r' : ℝ) : shiftOverlap F H (r + r') ≤ shiftOverlap F G r + shiftOverlap G H r' := by
  have h := rel_triangle F.pt (ShiftValuedLattice.shift r G.pt) (ShiftValuedLattice.shift r (ShiftValuedLattice.shift r' H.pt))
  rw [rel_shift_shift] at h
  simpa only [shiftOverlap, ShiftValuedLattice.shift_add] using h

theorem shiftOverlap_neg (r : ℝ) : shiftOverlap F G (-r) = shiftOverlap G F r + (F.volume3 - G.volume3) + r * rank L := by
  have h := rel_shift_shift r F.pt (ShiftValuedLattice.shift (-r) G.pt)
  rw [ShiftValuedLattice.shift_comm, ShiftValuedLattice.shift_neg_shift2] at h
  unfold shiftOverlap volume3
  linarith [val_sub_eq_rel_sub (ShiftValuedLattice.shift r F.pt) G.pt, ShiftValuedLattice.volumeShift r F.pt]

theorem shiftOverlap_self {r : ℝ} (hr : 0 ≤ r) : shiftOverlap F F r = 0 := rel_eq_zero_of_le (F.chain r hr)

theorem shiftOverlap_sub_le {r r' : ℝ} (h : r ≤ r') : shiftOverlap F G r - shiftOverlap F G r' ≤ (r' - r) * rank L := by
  have h1 := rel_triangle F.pt (ShiftValuedLattice.shift r' G.pt) (ShiftValuedLattice.shift r G.pt)
  have h2 := val_sub_eq_rel_sub (ShiftValuedLattice.shift r' G.pt) (ShiftValuedLattice.shift r G.pt)
  rw [rel_eq_zero_of_le (ImportedChain.monotone_shift_pt G h), ShiftValuedLattice.volumeShift, ShiftValuedLattice.volumeShift] at h2
  unfold shiftOverlap
  linarith

theorem continuous_shiftOverlap : Continuous (shiftOverlap F G) := by
  refine (LipschitzWith.of_le_add_mul' (rank L) fun x y => ?_).continuous
  rcases le_total x y with hxy | hxy
  · rw [dist_comm, Real.dist_eq, abs_of_nonneg (sub_nonneg.2 hxy)]
    linarith [shiftOverlap_sub_le F G hxy]
  · nlinarith [shiftOverlap_antitone2 F G hxy, ShiftValuedLattice.rank_nonneg2 (L := L), dist_nonneg (x := x) (y := y)]

private theorem val_inf_supermodular {a a' b b' : L} (ha : a ≤ a') (hb : b ≤ b') :
    val (a ⊓ b') + val (a' ⊓ b) ≤ val (a' ⊓ b') + val (a ⊓ b) := by
  have := ValuedLattice.val_sup_add_val_inf2 (a ⊓ b') (a' ⊓ b)
  have := val_mono (sup_le (inf_le_inf_right b' ha) (inf_le_inf_left a' hb))
  have := val_mono (inf_le_inf (inf_le_left : a ⊓ b' ≤ a) (inf_le_right : a' ⊓ b ≤ b))
  linarith

theorem val_shift_inf_submodular {β β' γ γ' : ℝ} (hβ : β ≤ β') (hγ : γ ≤ γ') :
    val (ShiftValuedLattice.shift β F.pt ⊓ ShiftValuedLattice.shift γ' G.pt)
      + val (ShiftValuedLattice.shift β' F.pt ⊓ ShiftValuedLattice.shift γ G.pt) ≤
    val (ShiftValuedLattice.shift β' F.pt ⊓ ShiftValuedLattice.shift γ' G.pt)
      + val (ShiftValuedLattice.shift β F.pt ⊓ ShiftValuedLattice.shift γ G.pt) :=
  val_inf_supermodular (ImportedChain.monotone_shift_pt F hβ) (ImportedChain.monotone_shift_pt G hγ)

theorem val_shift_inf_eq (β γ : ℝ) : val (ShiftValuedLattice.shift β F.pt ⊓ ShiftValuedLattice.shift γ G.pt) =
    F.volume3 + β * rank L - shiftOverlap F G (γ - β) := by
  have e : ShiftValuedLattice.shift β F.pt ⊓ ShiftValuedLattice.shift γ G.pt =
      ShiftValuedLattice.shift β (F.pt ⊓ ShiftValuedLattice.shift (γ - β) G.pt) := by
    rw [OrderIso.map_inf, ← ShiftValuedLattice.shift_add, show β + (γ - β) = γ by ring]
  rw [e, ShiftValuedLattice.volumeShift]
  unfold shiftOverlap ValuedLattice.rel volume3
  ring

theorem convexOn_growth : ConvexOn ℝ univ (shiftOverlap F G) := by
  refine convexOn_univ_of_midpoint_convex (continuous_shiftOverlap F G) fun z h hh => ?_
  have e1 := val_shift_inf_eq F G 0 (z + h)
  have e2 := val_shift_inf_eq F G h z
  have hValShiftAdd := val_shift_inf_eq F G h (z + h)
  have hValShiftZero := val_shift_inf_eq F G 0 z
  have t := val_shift_inf_submodular F G hh (le_add_of_nonneg_right hh : z ≤ z + h)
  simp only [sub_zero, add_sub_cancel_right] at e1 hValShiftAdd hValShiftZero
  linarith

theorem integrableOn_comp_mul {φ : ℝ → ℝ} (h : IntegrableOn φ (Ioi 0)) {t : ℝ} (ht : 0 < t) :
    IntegrableOn (fun r => φ (t * r)) (Ioi 0) :=
  (integrableOn_Ioi_comp_mul_left_iff φ 0 ht).mpr (by rwa [mul_zero])

theorem integrableOn_shiftOverlap : IntegrableOn (shiftOverlap F G) (Ioi 0) := by
  refine ((integrableOn_comp_mul F.integrableShift one_half_pos).add
    (integrableOn_comp_mul G.integrablePt one_half_pos)).mono'
      (continuous_shiftOverlap F G).aestronglyMeasurable (ae_of_all _ fun r => ?_)
  rw [Real.norm_of_nonneg (shiftOverlap_nonneg2 F G r)]
  have h := shiftOverlap_add_le F o G (1 / 2 * r) (1 / 2 * r)
  rw [← add_mul, add_halves, one_mul] at h
  exact h

theorem tendsto_shiftOverlap_atTop : Tendsto (shiftOverlap F G) atTop (𝓝 0) :=
  tendsto_zero_of_antitone_integrableOn (shiftOverlap_antitone2 F G) (shiftOverlap_nonneg2 F G) (integrableOn_shiftOverlap F G)

theorem tendsto_shiftOverlap_atBot :
    Tendsto (fun r => shiftOverlap F G r + r * rank L) atBot (𝓝 (F.volume3 - G.volume3)) := by
  have h := ((tendsto_shiftOverlap_atTop G F).comp tendsto_neg_atBot_atTop).add_const (F.volume3 - G.volume3)
  rw [zero_add] at h
  refine h.congr fun r => ?_
  have := shiftOverlap_neg F G (-r)
  simp only [neg_neg, Function.comp_apply] at this ⊢
  linarith

theorem chainDist_nonneg : 0 ≤ chainDist F G := Real.sqrt_nonneg _

theorem chainDist_sq_eq_integral : chainDist F G ^ 2 = 2 * ∫ r in Ioi (0:ℝ), (shiftOverlap F G r + shiftOverlap G F r) :=
  Real.sq_sqrt (mul_nonneg two_pos.le (setIntegral_nonneg measurableSet_Ioi fun r _ =>
    add_nonneg (shiftOverlap_nonneg2 F G r) (shiftOverlap_nonneg2 G F r)))

theorem chainDist_sq_le_weighted {t t' : ℝ} (ht : 0 < t) (ht' : 0 < t') (sum : t + t' = 1) :
    chainDist F H ^ 2 ≤ chainDist F G ^ 2 / t + chainDist G H ^ 2 / t' := by
  have iA := integrableOn_comp_mul ((integrableOn_shiftOverlap F G).add (integrableOn_shiftOverlap G F)) ht
  have hShiftOverlapGH :=
    integrableOn_comp_mul ((integrableOn_shiftOverlap G H).add (integrableOn_shiftOverlap H G)) ht'
  have hIntScaleFG := integral_comp_mul_left_Ioi (fun r => shiftOverlap F G r + shiftOverlap G F r) 0 ht
  have hIntScaleGH := integral_comp_mul_left_Ioi (fun r => shiftOverlap G H r + shiftOverlap H G r) 0 ht'
  simp only [mul_zero, smul_eq_mul, Pi.add_apply] at hIntScaleFG hIntScaleGH iA hShiftOverlapGH
  have key : ∫ r in Ioi (0:ℝ), (shiftOverlap F H r + shiftOverlap H F r) ≤
      ∫ r in Ioi (0:ℝ), ((shiftOverlap F G (t * r) + shiftOverlap G F (t * r))
        + (shiftOverlap G H (t' * r) + shiftOverlap H G (t' * r))) := by
    refine setIntegral_mono ((integrableOn_shiftOverlap F H).add (integrableOn_shiftOverlap H F))
      (iA.add hShiftOverlapGH) fun r => ?_
    have h1 := shiftOverlap_add_le F G H (t * r) (t' * r)
    have h2 := shiftOverlap_add_le H G F (t' * r) (t * r)
    rw [← add_mul, sum, one_mul] at h1
    rw [← add_mul, add_comm t', sum, one_mul] at h2
    linarith
  rw [integral_add iA hShiftOverlapGH, hIntScaleFG, hIntScaleGH] at key
  simp only [chainDist_sq_eq_integral, div_eq_mul_inv]
  linarith

theorem chainDist_triangle (h₁ : 0 < chainDist F G) (h₂ : 0 < chainDist G H) :
    chainDist F H ≤ chainDist F G + chainDist G H := by
  have hab := add_pos h₁ h₂
  have h := chainDist_sq_le_weighted F G H (div_pos h₁ hab) (div_pos h₂ hab)
    (by rw [← add_div, div_self hab.ne'])
  field_simp at h
  nlinarith [chainDist_nonneg F H]

end ImportedChain
end AuxiliaryTheory
