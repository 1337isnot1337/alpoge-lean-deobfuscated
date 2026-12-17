/- Reading edition
For a field K with AdmissibleAbsValues K, proves that logHeight y is at most the sum of
logHeight₁ (y i) over the coordinates of y. The proof writes each coordinate using the pair ![y
a, 1] and applies the imported composition and product formulas for logHeight. The final theorem
supplies this bound as a proof of the imported NormalizedPointStatement; that statement is not
defined in this file. Warning: affine_height_subadditive states NormalizedPointStatement. No
affine height occurs in this file.
-/

module
public import P.Vojta.H.HeightInequalityStatements

@[expose] public section

namespace ArithmeticCore.V.Bounded2

open Height

variable {K : Type*} [Field K]

theorem prod_selected_pair_eq_coord {n : ℕ} (y : Fin n → K) (i : Fin n) :
    ∏ a, (![y a, 1] : Fin 2 → K) (if a = i then 0 else 1) = y i := by
  rw [Finset.prod_eq_single i (fun a _ ha => by simp [ha]) (by simp)]
  simp

theorem log_height_le_sum_log_height_single [AdmissibleAbsValues K] {n : ℕ} (y : Fin n → K) :
    logHeight y ≤ ∑ i, logHeight₁ (y i) := by
  have hx : ∀ a : Fin n, (![y a, 1] : Fin 2 → K) ≠ 0 := fun a h => by
    simpa using congrFun h 1
  have hy : y = (fun I : Fin n → Fin 2 => ∏ a, (![y a, 1] : Fin 2 → K) (I a)) ∘
      fun i a => if a = i then 0 else 1 := by
    funext i
    exact (prod_selected_pair_eq_coord y i).symm
  calc logHeight y
      = logHeight ((fun I : Fin n → Fin 2 => ∏ a, (![y a, 1] : Fin 2 → K) (I a)) ∘
          fun i a => if a = i then 0 else 1) := by rw [← hy]
    _ ≤ logHeight (fun I : Fin n → Fin 2 => ∏ a, (![y a, 1] : Fin 2 → K) (I a)) :=
        logHeight_comp_le _ _
    _ = ∑ a, logHeight (![y a, 1] : Fin 2 → K) := logHeight_fun_prod_eq hx
    _ = ∑ i, logHeight₁ (y i) := by simp [logHeight₁_eq_logHeight]

theorem affine_height_subadditive : NormalizedPointStatement := fun _ _ _ _ y _ => log_height_le_sum_log_height_single y

end ArithmeticCore.V.Bounded2
