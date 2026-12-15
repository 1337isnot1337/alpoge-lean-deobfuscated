import Integration.LocalEstimateInputs
import P.M21864
import RationalAbc.LocalEstimate.BoxGrowth
import P.M19940

/-!
# One scale for every cell grid

Enlarge a box of multi-indices by the displacement c · pʲ. Choose the
box so this increases its cardinality by at most a factor of 1 + η.
Its enlarged sides give a common bound before any space or cell grid
is chosen. Scaling by the reciprocal of the original cardinality turns
the two cardinality estimates into bounds for the length of each lift.

Reading edition of project 11, P.M75652.
-/

open scoped NNReal BigOperators
noncomputable section

namespace RationalAbcReading.Original

open w357961 w357961.w322504 w357961.v747052
open w357961 renaming w322504 → ValuedSpace
open w357961.w322504 renaming w553964 → lengthOf
open w357961.w560388.w779380 renaming w420888 → Grading, w720778 → WeightBox,
  w855205 → exists_coefficient_model
open w357961.w560388.w846893 renaming w731930 → multiWeight
-- UniformScaleInput is defined in LocalEstimateInputs (P.M57609, line 15).
open w357961.w560388.w779380.w420888 renaming w020777 → gridRange_mono, v897839 → Graded,
  v780494 → project
open w357961.v747052.Sub renaming w702029 → image_preimage, v945542 → imageOf,
  w588601 → image_add_le, w661116 → image_zero
open w357961.w560388.w779380.w921888 renaming w156643 → ScaledSubspace,
  w931817 → exists_scaledSubspace, w237794 → exists_liftedAction, w881665 → project_coefficient
open w357961.w560388.w779380.w921888.w156643 renaming v451103 → scaledLift_inf,
  v377980 → scaledLift_top, w442007 → length_lower_of_injection, w534050 → length_upper
open w357961.w560388.w779380.w921888.v814805 renaming w454723 → rep_project,
  w575121 → block_le_lift, w380272 → lift_le_range

-- Project 11 · P.M75652 · lines 12–20 · adapted
-- Count the box as a set to apply the growth estimate. It always
-- contains the zero multi-index, even if a side has length zero.
variable {B : Type} [Fintype B] [DecidableEq B] {p : ℕ} [Fact p.Prime]

private theorem card_weightBox (j s : B → ℕ) : Fintype.card (WeightBox p j s) =
    {I : WeightedCount.Support.WittMultiIndex (LocalEstimate.gridDepth j) |
      ∀ β, WeightedCount.Support.slotDegree p I β ≤ s β}.ncard :=
  Nat.card_eq_fintype_card.symm.trans (Nat.card_coe_set_eq _)

private theorem card_weightBox_pos (j s : B → ℕ) : 0 < Fintype.card (WeightBox p j s) :=
  Fintype.card_pos_iff.2 ⟨⟨0, fun β => by simp [multiWeight]⟩⟩

-- Project 11 · P.M75652 · lines 22–32
-- A graded subspace is stable under the sum of projections over
-- any set of labels, since only finitely many summands are nonzero.
private theorem image_project_le_of_graded {K : Type} [Field K] {M : ValuedSpace.{0} K} {ι : Type}
    (G : Grading M ι) {S : M.Sub Unit} (hS : Graded G S) (H : Set ι) : imageOf (project G H) S ≤ S := by
  classical
  unfold project Finsupp.sum
  refine Finset.sum_induction _ (fun f => imageOf f S ≤ S)
    (fun f g hf hg => (image_add_le f g S).trans (sup_le hf hg))
    ((image_zero S).trans_le bot_le) fun i _ => ?_
  dsimp only
  split_ifs
  · exact hS i
  · exact (image_zero S).trans_le bot_le

-- Project 11 · P.M75652 · lines 34–51 · adapted
-- Take the supremum of the enlarged sides before introducing M and w.
-- The scaled space represents vectors by their coefficient families.
theorem uniformLiftScale : UniformScaleInput := by
  intro p _ B _ _ j c η hη
  obtain ⟨s, growth⟩ := LocalEstimate.exists_box_with_small_growth p (Fact.out : p.Prime).pos j (fun β => c * p ^ j β) hη
  rw [← card_weightBox j s, ← card_weightBox j fun β => s β + c * p ^ j β] at growth
  refine ⟨Finset.univ.sup fun β => s β + c * p ^ j β, fun M w => ?_⟩
  have bound : ∀ β, s β + c * p ^ j β ≤ Finset.univ.sup fun β => s β + c * p ^ j β :=
    fun β => Finset.le_sup (f := fun β => s β + c * p ^ j β) (Finset.mem_univ β)
  have pos : (0 : ℝ) < Fintype.card (WeightBox p j s) := Nat.cast_pos.2 (card_weightBox_pos j s)
  obtain ⟨C⟩ := exists_coefficient_model w s
  obtain ⟨Z⟩ : Nonempty (ScaledSubspace C.𝕄 (Fintype.card (WeightBox p j s) : ℝ)⁻¹) :=
    exists_scaledSubspace C.𝕄 (Fintype.card (WeightBox p j s) : ℝ≥0)⁻¹
      (inv_ne_zero (Nat.cast_ne_zero.2 (card_weightBox_pos j s).ne'))
  obtain ⟨a, ha⟩ := exists_liftedAction C Z
  have mono : Monotone Z.lift := fun S S' h => by
    have meet := scaledLift_inf Z S S'
    rw [inf_eq_left.2 h] at meet
    rw [meet]
    exact inf_le_right

  -- Project 11 · P.M75652 · lines 52–61
  -- Assemble the lifted action and the map on subspaces.
  refine ⟨{ N := Z.N
            a := a
            lift := Z.lift
            lift_inf := scaledLift_inf Z
            lift_top := scaledLift_top Z
            length := fun S => ⟨?_, ?_⟩
            w582376 := fun S hS => ?_
            le_lift := fun d => ?_
            lift_le := fun H => ?_
            move := fun ε d => ?_ }⟩
  -- Project 11 · P.M75652 · lines 62–73
  -- Inclusion of the original box gives the lower bound. Counting all
  -- coordinates in the enlarged box gives the upper bound.
  · let incl : WeightBox p j s → WeightBox p j fun β => s β + c * p ^ j β :=
      fun I => ⟨I.1, fun β => (I.2 β).trans le_self_add⟩
    have inj : Function.Injective incl := fun _ _ e => Subtype.ext (Subtype.mk.inj e)
    have low := length_lower_of_injection Z (inv_pos.2 pos).le inj
      (fun x hx => C.base x fun I hI => hx I fun ⟨I', e⟩ => hI (e ▸ I'.2)) S
    rwa [inv_mul_cancel_left₀ pos.ne'] at low
  · have nonneg : 0 ≤ lengthOf S := ENNReal.toReal_nonneg
    refine (length_upper Z (inv_pos.2 pos).le S).trans ?_
    rw [← mul_assoc, inv_mul_eq_div]
    exact mul_le_mul_of_nonneg_right ((div_le_iff₀ pos).2 growth) nonneg
  -- Project 11 · P.M75652 · lines 74–90
  -- Check the grading coefficient by coefficient. The same bound on
  -- the enlarged sides controls both support inclusions and the move.
  · intro d
    rintro _ ⟨y, hy, rfl⟩
    refine (Z.mem_lift _ _).2 fun I => ?_
    have coeff := (Z.mem_lift S y).1 hy I
    change (fun _ : Unit => Z.rep ((a.G.π d).1 (y ())) I) ∈ S.1
    rw [rep_project ha, project_coefficient]
    exact image_project_le_of_graded w.G hS _ ⟨_, coeff, rfl⟩
  · exact (block_le_lift ha bound d).trans
      (mono (gridRange_mono w.G fun h hh _ β => ⟨(hh β).1.trans (Nat.le_add_right _ _), (hh β).2⟩))
  · exact (lift_le_range ha bound H).trans (gridRange_mono a.G fun d ⟨h, hH, hh⟩ _ =>
      ⟨h, hH, fun β => ⟨(hh β).1.trans (Nat.le_add_right _ _), (hh β).2⟩⟩)
  · refine (ha.move ε d).trans
      (mono ((image_preimage _).monotone_l (gridRange_mono w.G fun h hh _ β => ?_)))
    have := bound β
    have := hh β
    omega

end RationalAbcReading.Original
