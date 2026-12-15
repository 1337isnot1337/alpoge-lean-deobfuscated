/- Reading edition
Computes ZMod values as integer floor remainders and explicit torsion shifts, then
reindexes a sum over multiples of a p-torsion direction shifted by a half period for
lattice-periodic functions.
-/

module
public import P.Consequences.I.IsogenyEstimateStatements

@[expose] public section

namespace ArithmeticResults.EllipticTorsionTheory.IsogenyEstimate

open StatementData

namespace HalfTorsionSumReindex

theorem zmod_val_cast_eq_sub_floor (q : ℕ) [NeZero q] (x : ℤ) :
    (((x : ZMod q).val : ℕ) : ℂ) = x - q * ((x / q : ℤ) : ℂ) := by
  have h1 : (((x : ZMod q).val : ℕ) : ℂ) = ((((x : ZMod q).val : ℕ) : ℤ) : ℂ) := by norm_cast
  rw [h1, ZMod.val_intCast, Int.emod_def]
  push_cast
  ring

theorem torsion_shift_explicit (Λ : PeriodPair) (p : ℕ) [NeZero p] (originData ν₁ α β : ℤ) (k : ℕ) :
    halfPeriodAddTorsionLift Λ ![(α : ZMod 2), β] ((-(k : ZMod p)) • ![(originData : ZMod p), ν₁]) =
      (α * Λ.ω₁ + β * Λ.ω₂) / 2 - k * ((originData * Λ.ω₁ + ν₁ * Λ.ω₂) / p) +
        (((-(α / 2) - (-(k * originData)) / p : ℤ) : ℂ) * Λ.ω₁ +
          ((-(β / 2) - (-(k * ν₁)) / p : ℤ) : ℂ) * Λ.ω₂) := by
  have e0 : -(k : ZMod p) * (originData : ZMod p) = ((-(k * originData) : ℤ) : ZMod p) := by push_cast; ring
  have e1 : -(k : ZMod p) * (ν₁ : ZMod p) = ((-(k * ν₁) : ℤ) : ZMod p) := by push_cast; ring
  have hp : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne p)
  simp only [halfPeriodAddTorsionLift, torsionLift, Pi.smul_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    smul_eq_mul]
  rw [e0, e1, zmod_val_cast_eq_sub_floor p, zmod_val_cast_eq_sub_floor p, zmod_val_cast_eq_sub_floor 2, zmod_val_cast_eq_sub_floor 2]
  push_cast
  field_simp
  ring

end HalfTorsionSumReindex

theorem half_torsion_sum_reindex_holds : HalfTorsionSumReindex := by
  intro Λ p _ originData ν₁ α β f hf
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  refine Finset.sum_nbij' (fun k => -(k : ZMod p)) (fun t => (-t).val) ?_ ?_ ?_ ?_ ?_
  · intro k _
    exact Finset.mem_univ _
  · intro t _
    exact Finset.mem_range.2 (ZMod.val_lt _)
  · intro k hk
    simp [ZMod.val_natCast_of_lt (Finset.mem_range.1 hk)]
  · intro t _
    simp
  · intro k _
    rw [HalfTorsionSumReindex.torsion_shift_explicit, hf _ _ (PeriodPair.mem_lattice.2 ⟨_, _, rfl⟩)]

end ArithmeticResults.EllipticTorsionTheory.IsogenyEstimate
