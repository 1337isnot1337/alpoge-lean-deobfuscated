import RationalAbc.LocalEstimate.GridInputs

/-!
# Reading one twisted coordinate from its block

Archive P.M73559:149–169. If only one pair component has nonzero
weight, restriction to the corresponding singleton identifies the
filtration. For the first component, the integer twist is cast to
residues modulo p^n. Reducing it again modulo p^(j β + 1) gives
the same result as the direct cast because j β < n.

This supplies the single_twist field from the block images. The
Gaussian model, agreement with the filtration family, and the
sum and splitting laws remain explicit inputs.
-/

noncomputable section
open scoped NNReal RationalAbcReading.Lifts.MetricCone
namespace RationalAbcReading.LocalGeometry.LinearSystems.Coordinates.GaussianGrid.BlockImages
open Sampling

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : PrimeModel p} {n : ℕ}
    {ζ : ResidueGeometry.ResidueFamily W n} {κ : ℝ}
    {σ : Type} [Fintype σ] [DecidableEq σ] {j : σ → ℕ}
    {E : σ × Bool → Sample → ZMod (p ^ n)}
    (b : BlockImages ζ κ j E)

private theorem twist_single (z : σ → ℤ) (β : σ) (side : Bool) {s t : σ → ℝ≥0}
    (e : ∀ α : σ × Bool, (if α.2 then t α.1 else s α.1) = if α = (β, side) then 1 else 0) :
    twistedFiltration ζ j E z s t = ζ (fun _ : Unit => twistResidues z E (β, side))
      (Pi.single ((), ⟨j β, b.lt β⟩) 1) := by
  let i : Unit ↪ σ × Bool := ⟨fun _ => (β, side), fun _ _ _ => rfl⟩
  refine (b.linear.sub _ i (pairedWeights n j s t) (b.uniform_twist z) ?_).trans (congrArg _ (funext fun q => ?_))
  · intro q hq
    have ne : q.1 ≠ (β, side) := fun h => hq ⟨(), h.symm⟩
    simp only [pairedWeights, e, ite_eq_right ne, ite_self]
  · change pairedWeights n j s t ((β, side), q.2) = _
    rw [pairedWeights, e, ite_eq_left rfl]
    simp [Pi.single_apply, Prod.ext_iff, Fin.ext_iff]

theorem twist_first (z : σ → ℤ) (β : σ) :
    twistedFiltration ζ j E z (Pi.single β 1) 0 = (b.first β (z β)).up := by
  have line := b.first_image β (z β) ⟨j β, b.lt β⟩ le_rfl
  have dvd : p ^ (j β + 1) ∣ p ^ n := pow_dvd_pow p (b.lt β)
  rw [residueAt, ← ZMod.cast_eq_val, ZMod.cast_intCast dvd] at line
  rw [b.twist_single z β false fun ⟨γ, side⟩ => by cases side <;> simp [Pi.single_apply],
    b.translated_first]
  exact line.symm

theorem twist_second (z : σ → ℤ) (β : σ) :
    twistedFiltration ζ j E z 0 (Pi.single β 1) = (b.second β).up := by
  rw [b.twist_single z β true fun ⟨γ, side⟩ => by cases side <;> simp [Pi.single_apply], b.second_span]
  exact (b.second_image β ⟨j β, b.lt β⟩ le_rfl).symm

def modelInputsOfImages (pos : 0 < κ) (normal : ∀ a, CenteredGaussian (ζ E a))
    (model : GaussianModel p W.M j κ)
    (Y_eq : ∀ z s t c, model.Y z s t c = (twistedFiltration ζ j E z s t).step c)
    (sum : ∀ β, (b.first β 0).up ⊞₂ (b.first β (p ^ j β)).up = b.blockShift β ⊞₂ (b.first β 0).up)
    (split : ∀ β a, model.C.RespectsCells ((b.blockShift β).step a)) : b.ModelInputs :=
  ⟨pos, normal, model, Y_eq, b.twist_first, sum, split⟩

end RationalAbcReading.LocalGeometry.LinearSystems.Coordinates.GaussianGrid.BlockImages
