import Mathlib.RingTheory.WittVector.Complete
import RationalAbc.LocalEstimate.SlotExpansion

/-!
# Uniform integer motion via a finite residue calculation

In archive P.M90351:168–175, the integer argument in the target
line and in the slot action only matters modulo p^(m+1). For the
slot action this follows from the first m+1 Witt coefficients.
Take one tolerance for the finitely many residue representatives
and intersect the corresponding eventual sets.

We retain the additive defect bound (archive P.M90351:146–148).
The point estimate at each representative is a separate input
from P.M90351:160–166. Neither estimate is proved here.
-/

noncomputable section
open Filter
namespace RationalAbcReading.LocalGeometry.LinearSystems.Coordinates.GaussianGrid.SlotTransport
variable {p m : ℕ} [Fact p.Prime] {Ω : ValuedSpace.{0} (PrimeFieldClosure p)}
  {C : SlotCalculus Ω} (T : CharacterLaws C)

-- Archive P.M90351:30–36
theorem intCast_coeff_eq_of_residue_eq {n : ℕ} {z r : ℤ}
    (h : (z : ZMod (p ^ n)) = (r : ZMod (p ^ n))) :
    ∀ j < n, (z : WittVector p (PrimeFieldClosure p)).coeff j =
      (r : WittVector p (PrimeFieldClosure p)).coeff j := by
  obtain ⟨k, hk⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 h.symm
  have e : (z : WittVector p (PrimeFieldClosure p)) - r =
      (k : WittVector p (PrimeFieldClosure p)) * (p : WittVector p (PrimeFieldClosure p)) ^ n := by
    rw [← Int.cast_sub, hk]
    push_cast
    ring
  rw [WittVector.le_coeff_eq_iff_le_sub_coeff_eq_zero, e]
  exact fun j hj => WittVector.mul_pow_charP_coeff_zero _ hj

theorem uniform_integer_motion (L : ZMod (p ^ (m + 1)) → OppositePair Ω)
    (point : ∀ j : ZMod (p ^ (m + 1)), ∃ c : ℝ, ∀ᶠ D in atTop,
      MovesSteps (T.slotAction L D (j.val : ℤ)) (L 0).up (L j).up (c / (p : ℝ) ^ D)) :
    ∃ c : ℝ, ∀ᶠ D in atTop, ∀ z : ℤ,
      MovesSteps (T.slotAction L D z) (L 0).up (L z).up (c / (p : ℝ) ^ D) := by
  have : NeZero (p ^ (m + 1)) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  choose c hc using point
  obtain ⟨bound, hbound⟩ := (Set.finite_range c).bddAbove
  refine ⟨bound, (eventually_all.2 hc).mono fun D hD z => ?_⟩
  let j : ZMod (p ^ (m + 1)) := z
  have e : (z : ZMod (p ^ (m + 1))) = ((j.val : ℤ) : ZMod (p ^ (m + 1))) := by
    rw [Int.cast_natCast, ZMod.natCast_zmod_val]
  rw [slotAction_eq_of_coeff T L D (intCast_coeff_eq_of_residue_eq e)]
  exact (hD j).mono (div_le_div_of_nonneg_right (hbound ⟨j, rfl⟩) (by positivity))

def BlockMotion.ofResidues (L : ZMod (p ^ (m + 1)) → OppositePair Ω)
    (same : ∀ z, (L z).down = (L 0).down)
    (defect : p ≠ 2 → ∃ c : ℝ, ∀ᶠ D in atTop,
      ∀ q : WittVector p (PrimeFieldClosure p) × WittVector p (PrimeFieldClosure p),
        MovesSteps ((T.slotAction L D q.2)⁻¹ * (T.slotAction L D q.1)⁻¹ *
          T.slotAction L D (q.1 + q.2)) (L 0).up (L 0).up (c / (p : ℝ) ^ D))
    (point : p ≠ 2 → ∀ j : ZMod (p ^ (m + 1)), ∃ c : ℝ, ∀ᶠ D in atTop,
      MovesSteps (T.slotAction L D (j.val : ℤ)) (L 0).up (L j).up (c / (p : ℝ) ^ D)) :
    BlockMotion T m where
  line := L
  same_down := same
  defect := defect
  point hp := uniform_integer_motion T L (point hp)

end RationalAbcReading.LocalGeometry.LinearSystems.Coordinates.GaussianGrid.SlotTransport
