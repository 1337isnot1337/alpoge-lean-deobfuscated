import RationalAbc.LocalEstimate.BoundedShears
import RationalAbc.LocalEstimate.ShearExtension
import RationalAbc.LocalEstimate.JetEvaluation

/-!
# The projected transfer from a bounded weight action

The finite bound supplies the polynomial formulas for both shears
and the support of the torus action. The rational extension acts on
the sections computing the jet. Thus the local transfer no longer
takes a rational representation or a section comparison as inputs.

Reading edition of Alpöge–Anonymous–Claude, project 11.
-/

open RationalAbcReading.Lifts RationalAbcReading.Lifts.MetricCone
open RationalAbcReading.LocalGeometry.LinearSystems
open LatticeFiltration SubmoduleModel Coordinates.GaussianGrid ValuedSpace Matrix
noncomputable section

namespace RationalAbcReading.Preliminary.Exchange.ProjectiveInterpolation.WeightAction

open GapFrame
variable {K : Type} [Field K] {M : ValuedSpace.{0} K}
  {P : IntegerResolution M}
  {ρ : SpecialLinearGroup (Fin 2) K →* M.toSubmoduleModel.endomorphismAlgebraˣ}
  (A : WeightAction P ρ) {m : ℕ}

-- Project 11 · P.M83111 · lines 118–122
def rationalAction [Infinite K] (bound : ∀ i : ℤ, i < -m ∨ m ≤ i → P.π i = 0) :
    RationalAction K M.W m :=
  (A.shearAction bound).extendAction
    (fun i => congrArg Subtype.val (P.idem i))
    (fun i j h => congrArg Subtype.val (P.orthogonal i j h))
    (fun i h => congrArg Subtype.val (bound i (by rw [Finset.mem_Ico] at h; omega)))
    (fun i l => congrArg Subtype.val (A.up_shift i l))

variable [IsAlgClosed K]

-- Project 11 · P.M96181 · lines 26–37
theorem bounded_transfer (L : OnePoint K → LatticeFiltration (M.Sub Unit))
    (bound : ∀ i : ℤ, i < -m ∨ m ≤ i → P.π i = 0)
    (direction : ∀ v a, (L v).step a = (P.atLeast ⌈a - 1 / 2⌉).mapEnd (ρ (targetFrame v)).1) :
    ProjectedTransfer P ρ L A.Admissible :=
  A.projected_transfer L direction (jet_section_formula M) (A.rationalAction bound)
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)

-- Project 11 · P.M96181 · lines 39–71
theorem bounded_affine_gap {Y : Type} [MetricSpace Y] [MetricCone Y]
    {J : ProjectiveInterpolation K (LatticeFiltration (M.Sub Unit)) Y}
    {p : ℕ} [Fact p.Prime]
    (L : OnePoint K → LatticeFiltration (M.Sub Unit))
    (integral : J.IntegralJetSteps) (center : ∀ v, (L v).firstMoment = 0)
    (bound : ∀ i : ℤ, i < -m ∨ m ≤ i → P.π i = 0)
    (direction : ∀ v a, (L v).step a = (P.atLeast ⌈a - 1 / 2⌉).mapEnd (ρ (targetFrame v)).1) :
    AffineGapLaw p L A.Admissible :=
  A.affine_gap L integral center bound direction (A.bounded_transfer L bound direction)

end RationalAbcReading.Preliminary.Exchange.ProjectiveInterpolation.WeightAction
