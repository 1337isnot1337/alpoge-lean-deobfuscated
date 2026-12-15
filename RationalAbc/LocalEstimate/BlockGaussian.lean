import RationalAbc.LocalEstimate.SignedCellSums
import RationalAbc.LocalEstimate.BlockModel

/-!
# Assembling the Gaussian model on signed cells

At twist z = 0, `SignedCells.zero_eq_cell` identifies nonnegative
weighted sums. For s ≤ t, replacing e₀ by e₀ + w e₁ preserves the
filtration. Testing both rays of each sum gives splitting at the
shifted step for events measurable in the pair sums. See archive
P.M73559:260–315 and P.M16955:21–27,98–103.
We assume the joint Gaussian law, length-preserving transport and
a tail estimate (P.M16955:93, P.M73559:317–324, P.M16955:188–214).
On F with X ≥ a and prediction X + (jX + Y)/(j + 1) ≤ a + a′ − s,
the intersection with the shifted step at a′ has length at most
exp(−s²/(4κ)) times the mass of F, for s ≥ 0.
-/

noncomputable section
open Filter MeasureTheory RationalAbcReading.Lifts
open MetricCone
open scoped NNReal
namespace RationalAbcReading.LocalGeometry.LinearSystems.Coordinates.GaussianGrid.BlockImages
open Sampling BlockSubmodule SlotTransport ValuedSpace

theorem respectsCells_of_all_cancel {X L : Type} [MeasurableSpace X] [CompleteValuedLattice L]
    (C : MeasureLattice X L) {x y : LatticeFiltration L} (o : LatticeFiltration.IsOpposite x y)
    (h : ∀ F, MeasurableSet F → LatticeFiltration.CancelsOnIndicator x y (C.cell F)) (a : ℝ) :
    C.RespectsCells (x.step a) := by
  have all (g : Lp ℝ 2 C.ν) : LatticeFiltration.CancelsOnSteps x y (C.levelFiltration g) :=
    fun _ => h _ ((Lp.aestronglyMeasurable g).measurable_mk measurableSet_Ici)
  exact (C.respectsCells_iff_cancels _).2 fun f =>
    ((C.opposite_levelFiltration f).reverse_cancellation o (all f) (all (-f))).1 a

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : PrimeModel p} {n : ℕ}
  {ζ : ResidueGeometry.ResidueFamily W n} {κ : ℝ}
  {σ : Type} [Fintype σ] [DecidableEq σ] {j : σ → ℕ}
  {E : σ × Bool → Sample → ZMod (p ^ n)} {b : BlockImages ζ κ j E}
  {C : MeasureLattice (PairSample σ) (W.M.Sub Unit)}

namespace PairingLaws
variable (h : b.PairingLaws) (cells : b.SignedCells C)
include h cells

theorem sum_event (β : σ) (w : ZMod (p ^ (j β + 1))) {F : Set (σ → ℝ)} (hF : MeasurableSet F) :
    cancelsAt (b.first β w) (C.cell (pairSum ⁻¹' F)) := by
  have o := (b.first β w).opposite
  refine o.closedStepFamily_cancelling.cell_preimage_mem_of_rays C measurable_pairSum
    (fun γ a => ?_) (fun γ a => ?_) hF
  · rw [(cells.sum_rays γ a).1]
    rcases eq_or_ne β γ with rfl | ne
    · rw [h.sum_of_lines, ← h.sum_of_lines β w]
      exact o.cancels_box o.cancels_left (h.second_up β w β) a
    · have up : (b.first γ 0).up = b.ambient γ (twistedLine 0) := b.first_span γ 0
      rw [up]
      exact o.cancels_box (h.other ne w (.inl (Submodule.fg_span_singleton _))) (h.second_up β w γ) a
  · rw [(cells.sum_rays γ a).2, h.down_sum]
    have tail : ContainsTail (hyperplane p (j γ) 0 ⊓ hyperplane p (j γ) 1) :=
      (eventually_gt_atTop (1 : ℕ)).mono fun i hi => ⟨basis_mem (by omega), basis_mem hi.ne'⟩
    rcases eq_or_ne β γ with rfl | ne
    · exact h.same w (.inr tail) inf_le_left a
    · exact h.other ne w (.inr tail) a

theorem shifted_split (β : σ) (c : ℝ) (F : Set (σ → ℝ)) (hF : MeasurableSet F) :
    (twistedFiltration ζ j E (Pi.single β (p ^ j β)) (Pi.single β 1) 0).step c =
      (twistedFiltration ζ j E (Pi.single β (p ^ j β)) (Pi.single β 1) 0).step c ⊓ C.cell (pairSum ⁻¹' F) ⊔
      (twistedFiltration ζ j E (Pi.single β (p ^ j β)) (Pi.single β 1) 0).step c ⊓ C.cell (pairSum ⁻¹' F)ᶜ := by
  rw [b.twist_first, Pi.single_eq_same, Int.cast_pow, Int.cast_natCast]
  exact respectsCells_of_all_cancel (C.pushforward pairSum measurable_pairSum)
    (b.first β (p ^ j β)).opposite (fun _ => h.sum_event cells β _) c F hF

end PairingLaws

structure DistributionInputs (b : BlockImages ζ κ j E) (C : MeasureLattice (PairSample σ) (W.M.Sub Unit)) : Prop where
  law : C.ν = gaussianPairs j κ
  move : ∀ z, ∃ g : W.M.Sub Unit ≃o W.M.Sub Unit, (∀ S, subspaceLength (g S) = subspaceLength S) ∧
    ∀ s t c, g ((twistedFiltration ζ j E 0 s t).step c) = (twistedFiltration ζ j E z s t).step c
  meet : ∀ β (F : Set (PairSample σ)) (a a' s : ℝ), MeasurableSet F → 0 ≤ s →
    (∀ ω ∈ F, a ≤ (ω β).1 ∧ (ω β).1 + (j β * (ω β).1 + (ω β).2) / (j β + 1) + s ≤ a + a') →
    subspaceLength (C.cell F ⊓ (twistedFiltration ζ j E (Pi.single β (p ^ j β)) (Pi.single β 1) 0).step a') ≤
      Real.exp (-s ^ 2 / (4 * κ)) * C.ν.real F

def PairingLaws.gaussianModel (h : b.PairingLaws) (cells : b.SignedCells C)
    (inputs : b.DistributionInputs C) : GaussianModel p W.M j κ where
  C := C
  law := inputs.law
  Y z s t := (twistedFiltration ζ j E z s t).step
  zero_eq_cell := cells.zero_eq_cell
  fix z _ _ c le := congrArg (fun x : W.M.UnitFiltration => x.step c) (h.twist_fixed z le)
  move := inputs.move
  shifted_step_split_sum_cell := h.shifted_split cells
  meet := inputs.meet

def PairingLaws.gridFromDistribution (h : b.PairingLaws) (positive : 0 < κ)
    (normal : ∀ f, CenteredGaussian (ζ E f)) (cells : b.SignedCells C) (inputs : b.DistributionInputs C)
    (motions : ∀ β, ∃ T : BlockMotion (spectralCharacters (b.Ω β)) (j β),
      (fun z => pair (b.length β) (T.line z)) = b.first β) : GridInputs ζ κ j E :=
  h.gridInputsOfSignedCells positive normal (h.gaussianModel cells inputs) cells (fun _ _ _ _ => rfl) motions

end RationalAbcReading.LocalGeometry.LinearSystems.Coordinates.GaussianGrid.BlockImages
