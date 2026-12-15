/- Reading edition
Constructs expansion data from integral shear matrices and finite graded elements,
bounding entry houses by the sum of absolute shear coefficients plus the number of
matrices.
-/

module
public import P.ZeroEstimates.P.ProfileTransferCostAndHypotheses
public import P.ZeroEstimates.E.ExpansionFiberNormComparison

@[expose] public section

noncomputable section
open scoped NNReal NumberField
namespace ZeroEstimates.Field.Quantitative2.HouseBounds3
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone LocalModels ZeroEstimates.Field ZeroEstimates.Field.Quantitative2

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace ExtendedData

theorem exists_int_entry_nat_abs_le (c : ℤ) (i l : Fin 2) :
    ∃ x : ℤ, upperShear2 ((c : ℤ) : 𝓞 L) i l = (x : 𝓞 L) ∧ x.natAbs ≤ c.natAbs + 1 := by
  fin_cases i <;> fin_cases l
  · exact ⟨1, by simp [upperShear2], by omega⟩
  · exact ⟨-c, by simp [upperShear2], by simp⟩
  · exact ⟨0, by simp [upperShear2], by omega⟩
  · exact ⟨1, by simp [upperShear2], by omega⟩

theorem house_intCast_eq_natAbs3 (x : ℤ) : NumberField.house (((x : 𝓞 L) : L)) = ((x.natAbs : ℕ) : ℝ) := by
  rw [Nat.cast_natAbs, ← NumberField.house_intCast (K := L) x]
  congr 1

def liftDataOfIntRows (w : Setup2 L) {k : ℕ} (cN : Fin k → ℤ) (D : LocalModels.Data2 w.W.M k)
    (hg : ∀ v, D.g v = toF (upperShear2 ((cN v : ℤ) : 𝓞 L))) (hfin : ∀ v, w.isFiniteBasic (D.z v)) (hk : 1 ≤ k) :
    w.ExpansionData k where
  toData2 := D
  mappedLift v := upperShear2 ((cN v : ℤ) : 𝓞 L)
  cast := hg
  one v := by simp [upperShear2, Matrix.det_fin_two]
  fin := hfin
  H := ∑ v, ((cN v).natAbs + 1)
  one_le := le_trans (by omega) (Finset.single_le_sum (f := fun v => (cN v).natAbs + 1)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ (⟨0, by omega⟩ : Fin k)))
  bound v i l := by
    obtain ⟨x, hx, hxc⟩ := exists_int_entry_nat_abs_le (L := L) (cN v) i l
    rw [hx, house_intCast_eq_natAbs3]
    have h1 : x.natAbs ≤ ∑ v, ((cN v).natAbs + 1) := hxc.trans
      (Finset.single_le_sum (f := fun v => (cN v).natAbs + 1) (fun _ _ => Nat.zero_le _) (Finset.mem_univ v))
    exact_mod_cast h1

end ExtendedData

end ZeroEstimates.Field.Quantitative2.HouseBounds3
