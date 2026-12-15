import RationalAbc.LocalEstimate.SectionTransfer

/-!
# Finite shear polynomials from weight blocks

Suppose the only nonzero weight projections have indices −m ≤ i < m.
A shear component connecting two blocks then has displacement at most
2m. Comparing one block at a time leaves a single term in the shear
polynomial. Taking parameter one first recovers the shift identities
from the given block formulas.

Reading edition of Alpöge–Anonymous–Claude, project 11.
-/

open RationalAbcReading.LocalGeometry.LinearSystems
open SubmoduleModel Coordinates.GaussianGrid ValuedSpace Matrix
noncomputable section

namespace RationalAbcReading.Preliminary.Exchange.ProjectiveInterpolation.WeightAction

open GapFrame
variable {K : Type} [Field K] {M : ValuedSpace.{0} K}
  {P : IntegerResolution M}
  {ρ : SpecialLinearGroup (Fin 2) K →* M.toSubmoduleModel.endomorphismAlgebraˣ}
  (A : WeightAction P ρ) {m : ℕ}
  (bound : ∀ i : ℤ, i < -m ∨ m ≤ i → P.π i = 0)

-- The shift laws used at P.M83111 lines 79 and 94.
theorem down_shift (i : ℤ) (l : ℕ) : P.π i * A.down l = A.down l * P.π (i + l) := by
  apply P.ext_columns
  intro j
  have col : A.down l * P.π j = P.π (j - l) * (ρ (lower 1)).1 * P.π j := by
    simpa only [sub_add_cancel, one_pow, one_smul] using (A.lowerBlock 1 (j - l) l).symm
  rw [mul_assoc, col, ← mul_assoc, ← mul_assoc, mul_assoc (A.down l)]
  by_cases h : i + l = j
  · subst j
    rw [add_sub_cancel_right, P.idem, P.idem]
    simpa only [add_sub_cancel_right] using col.symm
  rw [P.orthogonal i _ (by omega), P.orthogonal _ _ h, zero_mul, zero_mul, mul_zero]

theorem up_shift (i : ℤ) (l : ℕ) : P.π (i + l) * A.up l = A.up l * P.π i := by
  apply P.ext_columns
  intro j
  have col : A.up l * P.π j = P.π (j + l) * (ρ (upper 1)).1 * P.π j := by
    simpa only [one_pow, one_smul] using (A.upperBlock 1 j l).symm
  rw [mul_assoc, col, ← mul_assoc, ← mul_assoc, mul_assoc (A.up l)]
  by_cases h : i = j
  · subst j
    rw [P.idem, P.idem]
    exact col.symm
  rw [P.orthogonal _ _ (by omega), P.orthogonal _ _ h, zero_mul, zero_mul, mul_zero]

include bound

-- Project 11 · P.M83111 · lines 26–33
theorem diagonal_sum (f : ℤ → K) : P.diagonal f = ∑ i ∈ Finset.Ico (-(m : ℤ)) m, f i • P.π i := by
  refine P.ext_columns fun j => ?_
  rw [P.diagonal_mul, Finset.sum_mul, Finset.sum_eq_single j]
  · rw [smul_mul_assoc, P.idem]
  · intro i _ h
    rw [smul_mul_assoc, P.orthogonal _ _ h, _root_.smul_zero]
  · intro h
    rw [Finset.mem_Ico] at h
    rw [bound j (by omega), mul_zero]

-- Project 11 · P.M83111 · lines 76–90
theorem lower_sum (α : K) :
    (ρ (lower α)).1 = ∑ l ∈ Finset.range (2 * m + 1), α ^ l • A.down l := by
  refine P.ext_columns fun j => P.ext_rows fun i => ?_
  have off (l : ℕ) (h : i + l ≠ j) : P.π i * (α ^ l • A.down l * P.π j) = 0 := by
    rw [smul_mul_assoc, mul_smul_comm, ← mul_assoc, A.down_shift, mul_assoc,
      P.orthogonal _ _ h, mul_zero, _root_.smul_zero]
  rw [Finset.sum_mul, Finset.mul_sum, ← mul_assoc]
  rcases lt_or_ge j i with h | h
  · rw [A.lowerZero α i j h, Finset.sum_eq_zero fun l _ => off l (by omega)]
  obtain ⟨l, rfl⟩ := Int.le.dest h
  rw [A.lowerBlock, Finset.sum_eq_single l (fun l' _ hl => off l' (by omega)),
    smul_mul_assoc, mul_smul_comm, ← mul_assoc, A.down_shift, mul_assoc, P.idem]
  intro hl
  rw [Finset.mem_range] at hl
  rcases lt_or_ge i (-m) with hi | hi
  · rw [bound i (.inl hi), zero_mul]
  rw [bound (i + l) (.inr (by omega)), mul_zero, mul_zero]

-- Project 11 · P.M83111 · lines 91–105
theorem upper_sum (β : K) :
    (ρ (upper β)).1 = ∑ l ∈ Finset.range (2 * m + 1), β ^ l • A.up l := by
  refine P.ext_columns fun j => P.ext_rows fun i => ?_
  have off (l : ℕ) (h : i ≠ j + l) : P.π i * (β ^ l • A.up l * P.π j) = 0 := by
    rw [smul_mul_assoc, mul_smul_comm, ← A.up_shift, ← mul_assoc,
      P.orthogonal _ _ h, zero_mul, _root_.smul_zero]
  rw [Finset.sum_mul, Finset.mul_sum, ← mul_assoc]
  rcases lt_or_ge i j with h | h
  · rw [A.upperZero β i j h, Finset.sum_eq_zero fun l _ => off l (by omega)]
  obtain ⟨l, rfl⟩ := Int.le.dest h
  rw [A.upperBlock, Finset.sum_eq_single l (fun l' _ hl => off l' (by omega)),
    smul_mul_assoc, mul_smul_comm, ← A.up_shift, ← mul_assoc, P.idem]
  intro hl
  rw [Finset.mem_range] at hl
  rcases lt_or_ge j (-m) with hj | hj
  · rw [bound j (.inl hj), mul_zero, mul_zero]
  rw [bound (j + l) (.inr (by omega)), zero_mul]

-- Project 11 · P.M83111 · lines 109–116
def shearAction (support : ∀ i : ℤ, i < -m ∨ m ≤ i → P.π i = 0) : ShearAction K M.W m where
  π i := (P.π i).1
  U l := (A.down l).1
  V l := (A.up l).1
  ρ := (Units.map M.toSubmoduleModel.endomorphismAlgebra.val.toRingHom.toMonoidHom).comp ρ
  lower_sum α := (congrArg Subtype.val (A.lower_sum support α)).trans (by simp)
  upper_sum β := (congrArg Subtype.val (A.upper_sum support β)).trans (by simp)
  torus_sum t := (congrArg Subtype.val ((A.scale t).trans (diagonal_sum support _))).trans (by simp)

end RationalAbcReading.Preliminary.Exchange.ProjectiveInterpolation.WeightAction
