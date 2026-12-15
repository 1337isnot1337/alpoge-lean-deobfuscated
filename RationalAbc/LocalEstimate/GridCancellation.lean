import RationalAbc.LocalEstimate.SpectralGrid
import RationalAbc.LocalEstimate.CellCancellation

/-!
# From coordinate cancellations to grid inputs

Archive P.M73559 uses block geometry to obtain the basic cancellations.
Here we keep just those needed in the ambient space. For a twist whose
first weight at β vanishes, induction reduces the calculation to the
other first coordinates and all the second coordinates.

For a sum of paired coordinates, add the two real L² representatives.
The levels of the sum and its negative give both closed rays of the
sum coordinate. CellCancellation extends the result to an arbitrary
measurable event involving all the sums.

The input still includes the two negative-coordinate identities,
cancellation at distinct slots, cancellation against the second
coordinate and both sums within one slot. These are the places
where the archive uses the geometry of the original block.
-/

noncomputable section
open MeasureTheory RationalAbcReading.Lifts
open scoped NNReal RationalAbcReading.Lifts.MetricCone
namespace RationalAbcReading.LocalGeometry.LinearSystems.Coordinates.GaussianGrid.BlockImages
open Sampling SlotTransport

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : PrimeModel p} {n : ℕ}
    {ζ : ResidueGeometry.ResidueFamily W n} {κ : ℝ}
    {σ : Type} [Fintype σ] [DecidableEq σ] {j : σ → ℕ}
    {E : σ × Bool → Sample → ZMod (p ^ n)}
    (b : BlockImages ζ κ j E)

-- Archive P.M73559:178–185
include b in
theorem twist_smul (z : σ → ℤ) (c : ℝ≥0) (s t : σ → ℝ≥0) :
    twistedFiltration ζ j E z (c • s) (c • t) = c • twistedFiltration ζ j E z s t := by
  unfold twistedFiltration
  rw [← b.linear.smul _ _ _ (b.uniform_twist z)]
  refine congrArg _ (funext fun q => ?_)
  simp only [pairedWeights, Pi.smul_apply]
  split_ifs <;> simp

namespace ModelInputs
variable {b}
variable (d : b.ModelInputs)

-- Archive P.M73559:187–209
include d in
theorem twist_induction (z : σ → ℤ)
    {P : (σ → ℝ≥0) → (σ → ℝ≥0) → W.M.UnitFiltration → Prop} (zero : P 0 0 0)
    (add : ∀ s t y s' t' y', P s t y → P s' t' y' → P (s + s') (t + t') (y ⊞₂ y'))
    (left : ∀ β c, P (Pi.single β c) 0 (c • (b.first β (z β)).up))
    (right : ∀ β c, P 0 (Pi.single β c) (c • (b.second β).up))
    (s t : σ → ℝ≥0) : P s t (twistedFiltration ζ j E z s t) := by
  have origin : twistedFiltration ζ j E z 0 0 = 0 := by
    simpa [MetricCone.zero_smul'] using b.twist_smul z 0 0 0
  have sum : ∀ s t s' t', P s t (twistedFiltration ζ j E z s t) → P s' t' (twistedFiltration ζ j E z s' t') →
      P (s + s') (t + t') (twistedFiltration ζ j E z (s + s') (t + t')) := fun s t s' t' h h' =>
    b.twist_add z s t s' t' ▸ add _ _ _ _ _ _ h h'
  have left' : P s 0 (twistedFiltration ζ j E z s 0) := by
    induction s using Pi.single_induction with
    | zero => rwa [origin]
    | add s s' h h' => simpa only [add_zero] using sum _ _ _ _ h h'
    | single β c =>
      have := left β c
      rwa [← d.single_twist z β, ← b.twist_smul, _root_.smul_zero, ← Pi.single_smul, smul_eq_mul, mul_one] at this
  have right' : P 0 t (twistedFiltration ζ j E z 0 t) := by
    induction t using Pi.single_induction with
    | zero => rwa [origin]
    | add t t' h h' => simpa only [add_zero] using sum _ _ _ _ h h'
    | single β c =>
      have := right β c
      rwa [← d.second_twist z β, ← b.twist_smul, _root_.smul_zero, ← Pi.single_smul, smul_eq_mul, mul_one] at this
  simpa only [add_zero, zero_add] using sum _ _ _ _ left' right'

/-- The two negative-ray laws are archive P.M73559:59,61.
The cancellations use the two block cases of lines 211–230 and
260–273. The same-slot assumption is stated on the two box sums,
before converting them to lattice spans and intersections. -/
structure CoordinateCancellation (d : b.ModelInputs) : Prop where
  first_down : ∀ β r, d.model.C.cell {ω | r ≤ -(ω β).1} = (b.first β 0).down.step r
  second_down : ∀ β r, d.model.C.cell {ω | r ≤ -(ω β).2} = (b.second β).down.step r
  distinct : ∀ {β γ : σ}, β ≠ γ → ∀ w v,
    cancelsAlong (b.first β w) (b.first γ v).up ∧ cancelsAlong (b.first β w) (b.first γ v).down
  second : ∀ β w γ, cancelsAlong (b.first β w) (b.second γ).up
  second_other_down : ∀ {β γ : σ}, β ≠ γ → ∀ w, cancelsAlong (b.first β w) (b.second γ).down
  same_sum : ∀ β w,
    cancelsAlong (b.first β w) ((b.first β 0).up ⊞₂ (b.second β).up) ∧
    cancelsAlong (b.first β w) ((b.first β 0).down ⊞₂ (b.second β).down)

namespace CoordinateCancellation
variable {d}
variable (h : CoordinateCancellation d)
include h

-- Archive P.M73559:211–227
theorem cancels_off (β : σ) (w : ZMod (p ^ (j β + 1))) (z : σ → ℤ)
    {s t : σ → ℝ≥0} (hs : s β = 0) : cancelsAlong (b.first β w) (twistedFiltration ζ j E z s t) := by
  have o := (b.first β w).opposite
  refine d.twist_induction z (P := fun s _ y => s β = 0 → cancelsAlong (b.first β w) y)
    (fun _ => o.cancels_const 0) (fun s _ _ s' _ _ u v e => ?_) (fun γ c e => ?_)
    (fun γ c _ => o.cancels_smul (h.second β w γ) c) s t hs
  · obtain ⟨e₁, e₂⟩ := add_eq_zero.1 e
    exact o.cancels_box (u e₁) (v e₂)
  · rcases eq_or_ne β γ with rfl | ne
    · obtain rfl : c = 0 := by simpa using e
      rw [MetricCone.zero_smul']
      exact o.cancels_const 0
    · exact o.cancels_smul (h.distinct ne w _).1 c

-- Archive P.M73559:232–258, stopping before the conversion to spans.
theorem pairSum_cells (γ : σ) (r : ℝ) :
    d.model.C.cell {ω | r ≤ pairSum ω γ} = ((b.first γ 0).up ⊞₂ (b.second γ).up).step r ∧
    d.model.C.cell {ω | r ≤ -pairSum ω γ} = ((b.first γ 0).down ⊞₂ (b.second γ).down).step r := by
  obtain ⟨f, ef, fu, fd⟩ := CellConstruction.exists_Lp_of_cell_eq_steps d.model.C
    (g := fun ω => (ω γ).1) (by fun_prop) (x := (b.first γ 0).up) (x' := (b.first γ 0).down)
    fun a => ⟨d.first_cell γ a, h.first_down γ a⟩
  obtain ⟨g, eg, gu, gd⟩ := CellConstruction.exists_Lp_of_cell_eq_steps d.model.C
    (g := fun ω => (ω γ).2) (by fun_prop) (x := (b.second γ).up) (x' := (b.second γ).down)
    fun a => ⟨d.second_cell γ a, h.second_down γ a⟩
  have meas : Measurable fun ω : PairSample σ => pairSum ω γ := (measurable_pi_apply γ).comp measurable_pairSum
  have e : ⇑(f + g) =ᵐ[d.model.C.ν] fun ω => pairSum ω γ := (Lp.coeFn_add _ _).trans (ef.add eg)
  constructor
  · rw [← d.model.C.step_levelFiltration _ meas e, d.model.C.levelFiltration_add, fu, gu]
  · rw [← d.model.C.step_levelFiltration _ meas.fun_neg ((Lp.coeFn_neg _).trans e.neg),
      neg_add, d.model.C.levelFiltration_add, fd, gd]

-- Archive P.M73559:260–273
theorem cancels_sum (β : σ) (w : ZMod (p ^ (j β + 1))) {F : Set (σ → ℝ)} (hF : MeasurableSet F) :
    cancelsAt (b.first β w) (d.model.C.cell (pairSum ⁻¹' F)) := by
  have o := (b.first β w).opposite
  refine o.closedStepFamily_cancelling.cell_preimage_mem_of_rays d.model.C measurable_pairSum
    (fun γ a => ?_) (fun γ a => ?_) hF
  · rw [(h.pairSum_cells γ a).1]
    rcases eq_or_ne β γ with rfl | ne
    · exact (h.same_sum β w).1 a
    · exact o.cancels_box (h.distinct ne w 0).1 (h.second β w γ) a
  · rw [(h.pairSum_cells γ a).2]
    rcases eq_or_ne β γ with rfl | ne
    · exact (h.same_sum β w).2 a
    · exact o.cancels_box (h.distinct ne w 0).2 (h.second_other_down ne w) a

def gridInputs (motions : ∀ β, ∃ X : BlockMotion (spectralCharacters (b.Ω β)) (j β),
    (fun z => pair (b.length β) (X.line z)) = b.first β) : GridInputs ζ κ j E :=
  d.toGridInputs h.first_down h.cancels_off h.distinct h.cancels_sum motions

end CoordinateCancellation
end ModelInputs
end RationalAbcReading.LocalGeometry.LinearSystems.Coordinates.GaussianGrid.BlockImages
