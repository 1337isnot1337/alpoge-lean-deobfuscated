/- Reading edition
Represents the matrix at infinity using a truncated integer matrix and splits sums over
selected projective points into infinity and finite residue contributions.
-/

module

public import P.AuxiliaryBounds.J.JetDefectsUnderChartMatrices
public import P.PrimeCoordinates.C.ChartSupportFrobeniusData
public import P.Auxiliary.S.SymmetricPowerMatricesAndFrobeniusShifts
public import P.Auxiliary.G.GeneratedSubobjectsAndReduction

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open scoped NNReal
namespace ZeroEstimates
open AuxiliaryTheory MetricCone LocalModels

def quarterTurnMatrix : Matrix (Fin 2) (Fin 2) ℤ := !![0, -1; 1, 0]

def truncatedInfinityMatrix (q e : ℕ) : Matrix (Fin q) (Fin e) ℤ := trunc ℤ q e * symPowMatrix quarterTurnMatrix e

theorem infty_matrix_eq_integer_cast (K : Type) [Field K] (q e : ℕ) :
    truncInvSymPow (chartMatrix (OnePoint.infty : OnePoint K)) q e = intMatrixCast K (truncatedInfinityMatrix q e) := by
  have hmul : chartMatrix (OnePoint.infty : OnePoint K) * quarterTurnMatrix.map (Int.castRingHom K) = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [chartMatrix, quarterTurnMatrix, Matrix.mul_apply, Fin.sum_univ_two]
  have hinv : (symPowMatrix (chartMatrix (OnePoint.infty : OnePoint K)) e)⁻¹ =
      symPowMatrix (quarterTurnMatrix.map (Int.castRingHom K)) e := by
    apply Matrix.inv_eq_left_inv
    rw [← symPowMatrix_mul, hmul, symPowMatrix_one]
  have hMapTrunc : (trunc ℤ q e).map (Int.castRingHom K) = trunc K q e := by
    ext i j
    simp [trunc]
  unfold truncInvSymPow truncatedInfinityMatrix
  rw [hinv]
  show _ = (trunc ℤ q e * symPowMatrix quarterTurnMatrix e).map (Int.castRingHom K)
  rw [Matrix.map_mul, hMapTrunc, map_symPowMatrix]

variable (P : Nat.Primes)

theorem selected_residue_injective : Function.Injective (zmodToAlgClosure P) := by
  intro v w hvw
  have h := (CharP.natCast_eq_natCast (algClosureZMod P) (P : ℕ)).1 hvw
  exact ZMod.val_injective _ (Nat.ModEq.eq_of_lt_of_lt h (ZMod.val_lt v) (ZMod.val_lt w))

theorem selected_one_point_injective : Function.Injective (selectedOnePoint P) := fun _ _ h => selected_residue_injective P (OnePoint.coe_injective h)

theorem selected_one_point_ne_infty (v : ZMod P) : selectedOnePoint P v ≠ OnePoint.infty := OnePoint.coe_ne_infty _

open Classical in
def selectedProjectivePoints : Finset (OnePoint (algClosureZMod P)) := insert OnePoint.infty (Finset.univ.image (selectedOnePoint P))

theorem sum_selected_projective_points {β : Type} [AddCommMonoid β] (f : OnePoint (algClosureZMod P) → β) :
    ∑ s ∈ selectedProjectivePoints P, f s = f OnePoint.infty + ∑ v : ZMod P, f (selectedOnePoint P v) := by
  classical
  unfold selectedProjectivePoints
  rw [Finset.sum_insert, Finset.sum_image (fun a _ b _ h => selected_one_point_injective P h)]
  simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
  exact fun v => selected_one_point_ne_infty P v

theorem sum_equiv_fin_symm_eq_sum {α β : Type} [AddCommMonoid β] (N : Finset α) (f : α → β) :
    ∑ i : Fin N.card, f (N.equivFin.symm i).1 = ∑ s ∈ N, f s := by
  rw [← Finset.sum_coe_sort N f]
  exact Equiv.sum_comp N.equivFin.symm (fun x => f x.1)

end ZeroEstimates
