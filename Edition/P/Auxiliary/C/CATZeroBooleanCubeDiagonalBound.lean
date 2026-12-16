/- Reading edition
In a complete CAT(0) space, splits Boolean cubes into opposite faces, applies
quadrilateral_inequality, and inducts to prove cubeDiagonalSum x ≤ cubeEdgeSum x.
-/

module

public import P.Auxiliary.G.GeodesicConvexityAndRigidity

@[expose] public section

noncomputable section
namespace AuxiliaryTheory
namespace CompleteCATZeroSpace
variable {X : Type*} [MetricSpace X]

def cubeDiagonalSum {q : ℕ} (x : (Fin q → Bool) → X) : ℝ := ∑ s, dist (x s) (x fun i => !s i) ^ 2

def cubeEdgeSum {q : ℕ} (x : (Fin q → Bool) → X) : ℝ :=
  ∑ s, ∑ i, dist (x s) (x (Function.update s i (!s i))) ^ 2

def cubeFace {q : ℕ} (x : (Fin (q + 1) → Bool) → X) (b : Bool) (s : Fin q → Bool) : X := x (Fin.cons b s)

variable {q : ℕ}

theorem sum_bool_cube_succ (f : (Fin (q + 1) → Bool) → ℝ) :
    ∑ s, f s = ∑ s : Fin q → Bool, (f (Fin.cons true s) + f (Fin.cons false s)) := by
  rw [← (Fin.consEquiv fun _ => Bool).sum_comp, Fintype.sum_prod_type, Fintype.sum_bool, Finset.sum_add_distrib]
  rfl

theorem sum_bool_cube_complement (f : (Fin q → Bool) → ℝ) : ∑ s : Fin q → Bool, f (fun i => !s i) = ∑ s, f s :=
  (Equiv.piCongrRight fun _ : Fin q => Equiv.boolNot).sum_comp f

theorem complement_fin_cons (b : Bool) (s : Fin q → Bool) :
    (fun i => !(Fin.cons b s : Fin (q + 1) → Bool) i) = Fin.cons (!b) fun i => !s i := by
  funext i
  refine Fin.cases rfl (fun _ => rfl) i

theorem cubeDiagonalSum_succ (x : (Fin (q + 1) → Bool) → X) : cubeDiagonalSum x = ∑ s : Fin q → Bool,
    (dist (cubeFace x true s) (cubeFace x false fun i => !s i) ^ 2 +
      dist (cubeFace x false s) (cubeFace x true fun i => !s i) ^ 2) := by
  simp only [cubeDiagonalSum, sum_bool_cube_succ, complement_fin_cons, cubeFace, Bool.not_true, Bool.not_false]

theorem cubeEdgeSum_succ (x : (Fin (q + 1) → Bool) → X) : cubeEdgeSum x = cubeEdgeSum (cubeFace x true) +
    cubeEdgeSum (cubeFace x false) + 2 * ∑ s, dist (cubeFace x true s) (cubeFace x false s) ^ 2 := by
  simp only [cubeEdgeSum, sum_bool_cube_succ, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, Fin.update_cons_zero,
    ← Fin.cons_update, cubeFace, Bool.not_true, Bool.not_false, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [dist_comm (x (Fin.cons false s)) (x (Fin.cons true s)), Finset.sum_add_distrib]
  ring

variable [CompleteCATZeroSpace X]

theorem cubeDiagonalSum_succ_le (x : (Fin (q + 1) → Bool) → X) : cubeDiagonalSum x ≤ cubeDiagonalSum (cubeFace x true) +
    cubeDiagonalSum (cubeFace x false) + 2 * ∑ s, dist (cubeFace x true s) (cubeFace x false s) ^ 2 := by
  have flip := sum_bool_cube_complement fun s => dist (cubeFace x true s) (cubeFace x false s) ^ 2
  rw [cubeDiagonalSum_succ, two_mul]
  nth_rewrite 1 [← flip]
  simp only [cubeDiagonalSum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun s _ => ?_
  have four := quadrilateral_inequality (cubeFace x true s) (cubeFace x false s) (cubeFace x false fun i => !s i)
    (cubeFace x true fun i => !s i)
  rw [dist_comm (cubeFace x false fun i => !s i), dist_comm (cubeFace x true fun i => !s i) (cubeFace x true s)]
    at four
  linarith

theorem cubeDiagonalSum_le_cubeEdgeSum (x : (Fin q → Bool) → X) : cubeDiagonalSum x ≤ cubeEdgeSum x := by
  induction q with
  | zero =>
    have hBoolComplEq (s : Fin 0 → Bool) : (fun i => !s i) = s := Subsingleton.elim _ _
    simp [cubeDiagonalSum, cubeEdgeSum, hBoolComplEq]
  | succ q ih =>
    have step := cubeDiagonalSum_succ_le x
    rw [cubeEdgeSum_succ]
    linarith [ih (cubeFace x true), ih (cubeFace x false)]

end CompleteCATZeroSpace
end AuxiliaryTheory
