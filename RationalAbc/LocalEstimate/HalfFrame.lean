import RationalAbc.LocalEstimate.AtomExtension
import RationalAbc.Lifts.OppositePoints

/-!
# A single symmetric perturbation

The field `line` gives a subspace of value one half for each direction.
The name recalls a point of the projective line acting on two copies of
the old space. The subspace need not be one-dimensional. Distinct
directions meet at bottom, with no direct-sum condition on the family.

The bisection rule `half` gives cancellation on the steps of every
old image. Together with mass one and pairwise disjointness this gives
orthogonality. The same rule factors the joint law of the old value
and the centred indicator of the new subspace, hence their sum has
convolution law. The map and subspaces are inputs here. Preservation
of three-node interpolation still needs a proof.

Reading edition of Alpöge–Anonymous–Claude, project 11.
-/

open MeasureTheory
open RationalAbcReading.Lifts RationalAbcReading.Lifts.MetricCone
open RationalAbcReading.LocalGeometry.LinearSystems
open ValuedSpace LatticeFiltration
open scoped NNReal Measure

noncomputable section
namespace RationalAbcReading.Preliminary.Exchange.ProjectiveInterpolation.AtomRemoval

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime]
  {M : ValuedSpace.{0} K}

-- Data used at P.M70192 · lines 17–48 for prime-field directions
structure HalfFrame (p : ℕ) [Fact p.Prime] (M : ValuedSpace.{0} K) where
  N : ValuedSpace.{0} K
  mass : N.totalValue = 1
  φ : M.toSubmoduleModel.Hom N.toSubmoduleModel
  length : ∀ A : M.Sub Unit, subspaceLength (M := N) (φ.app Unit A) = subspaceLength A
  line : OnePoint (ZMod p) → N.Sub Unit
  disjoint : ∀ s t, s ≠ t → line s ⊓ line t = ⊥
  half : ∀ (A : M.Sub Unit) s, val ((φ.app Unit A : N.Sub Unit) ⊓ line s) = val (φ.app Unit A : N.Sub Unit) / 2

namespace HalfFrame
variable (F : HalfFrame p M) (c : ℝ≥0) (D : OnePoint (ZMod p) → M.UnitFiltration)

theorem value (s : OnePoint (ZMod p)) : val (F.line s) = 1 / 2 := by
  have h := F.half ⊤ s
  rw [F.φ.app_top, top_inf_eq] at h
  exact h.trans (congrArg (fun r : ℝ => r / 2) F.mass)

def shift (s : OnePoint (ZMod p)) : F.N.UnitFiltration :=
  mapUnitFiltration F.φ F.length (D s) ⊞₂ c • halfIndicator (F.line s)

-- Project 11 · P.M70192 · lines 25–37
theorem orthogonal {s t : OnePoint (ZMod p)} (ne : s ≠ t) (x : M.UnitFiltration) :
    IsConeOrthogonal (c • halfIndicator (F.line s)) (c • halfIndicator (F.line t))
      (mapUnitFiltration F.φ F.length x) := by
  have opp := opposite_halfIndicator (L := F.N.Sub Unit) F.mass (F.value s) (F.value t) (F.disjoint s t ne)
  have cancel : CancelsOnSteps (halfIndicator (F.line s)) (halfIndicator (F.line t))
      (mapUnitFiltration F.φ F.length x) :=
    fun a => cancels_halfIndicator (F.half (x.step a) s) (F.half (x.step a) t)
  exact (opp.cancelsOnSteps_iff_orthogonal.1 cancel).smul_left c

theorem opposite {s t : OnePoint (ZMod p)} (ne : s ≠ t) (o : IsOpposite (D s) (D t)) :
    IsOpposite (F.shift c D s) (F.shift c D t) := by
  have pair := opposite_halfIndicator (L := F.N.Sub Unit) F.mass (F.value s) (F.value t) (F.disjoint s t ne)
  exact (opposite_sum (opposite_smul pair c) (opposite_mapUnitFiltration F.φ F.length o)
    (F.orthogonal c ne _) (F.orthogonal c ne _)).1

theorem cancel {s t : OnePoint (ZMod p)} (ne : s ≠ t) (o : IsOpposite (D s) (D t))
    {y : M.UnitFiltration} (h : CancelsOnSteps (D s) (D t) y) :
    CancelsOnSteps (F.shift c D s) (F.shift c D t) (mapUnitFiltration F.φ F.length y) := by
  have pair := opposite_halfIndicator (L := F.N.Sub Unit) F.mass (F.value s) (F.value t) (F.disjoint s t ne)
  refine ((F.opposite c D ne o).cancelsOnSteps_iff _).2
    ((opposite_sum (opposite_smul pair c) (opposite_mapUnitFiltration F.φ F.length o)
      (F.orthogonal c ne _) (F.orthogonal c ne _)).2 _ (F.orthogonal c ne y) ?_)
  unfold IsConeOrthogonal
  rw [coneInner_mapUnitFiltration, coneInner_mapUnitFiltration]
  exact (o.cancelsOnSteps_iff _).1 h

-- Project 11 · P.M48627 · lines 80–82 and P.M70192 · lines 38–43
theorem law (hc : c ≠ 0) (s : OnePoint (ZMod p)) :
    (F.shift c D s).distribution = (D s).distribution ∗ twoPoint (c * (1 / 2)) := by
  let x := mapUnitFiltration F.φ F.length (D s)
  let y := c • halfIndicator (F.line s)
  have joint : jointMeasure x y = x.distribution.prod y.distribution := by
    refine jointMeasure_unique x y fun a b => ?_
    rw [measureReal_prod_prod, distribution_Ici, distribution_Ici]
    unfold y
    rw [step_smul_of_ne_zero hc, step_halfIndicator]
    split_ifs
    · rw [inf_top_eq, show val (⊤ : F.N.Sub Unit) = 1 from F.mass, mul_one]
    · rw [F.value s, mul_one_div]
      exact (F.half ((D s).step a) s).symm
    · rw [inf_bot_eq, CompleteValuedLattice.val_bot, mul_zero]
  change (x ⊞₂ y).distribution = _
  rw [distribution_box, joint]
  unfold x y
  rw [distribution_mapUnitFiltration,
    distribution_smul_twoPoint (distribution_halfIndicator (L := F.N.Sub Unit) F.mass (F.value s)) hc]
  rfl

-- Project 11 · P.M70192 · lines 45–46
theorem displacement (s : OnePoint (ZMod p)) :
    dist (mapUnitFiltration F.φ F.length (D s)) (F.shift c D s) = c * (1 / 2) := by
  rw [shift, dist_self_box, coneNorm_smul, norm_halfIndicator (L := F.N.Sub Unit) F.mass (F.value s)]

end HalfFrame
end RationalAbcReading.Preliminary.Exchange.ProjectiveInterpolation.AtomRemoval
