/- Reading edition
Decomposes Boolean cubes into opposite faces and proves by induction that the sum of
squared diagonal distances is bounded by the corresponding edge sum.
-/

module

public import P.Auxiliary.C.CATZeroGeodesicInterpolationPart2

@[expose] public section

noncomputable section
namespace AuxiliaryTheory
namespace CompleteCATZeroSpace
variable {X : Type*} [MetricSpace X]

def cubeDiagonalSum {q : ℕ} (x : (Fin q → Bool) → X) : ℝ := ∑ s, dist (x s) (x fun i => !s i) ^ 2

def cubeEdgeSum {q : ℕ} (x : (Fin q → Bool) → X) : ℝ :=
  ∑ s, ∑ i, dist (x s) (x (Function.update s i (!s i))) ^ 2

def cubeFace {q : ℕ} (x : (Fin (q + 1) → Bool) → X) (b : Bool) (s : Fin q → Bool) : X :=
  x (Fin.cons b s)

variable {q : ℕ}

theorem sum_bool_cube_succ (f : (Fin (q + 1) → Bool) → ℝ) :
    ∑ s, f s = ∑ s : Fin q → Bool, (f (Fin.cons true s) + f (Fin.cons false s)) := by
  rw [← (Fin.consEquiv fun _ => Bool).sum_comp, Fintype.sum_prod_type, Fintype.sum_bool,
    ← Finset.sum_add_distrib]
  rfl

theorem sum_bool_cube_complement (f : (Fin q → Bool) → ℝ) : ∑ s : Fin q → Bool, f (fun i => !s i) = ∑ s, f s :=
  Fintype.sum_equiv ⟨fun s i => !s i, fun s i => !s i, fun s => by simp, fun s => by simp⟩
    _ _ fun _ => rfl

theorem complement_fin_cons (b : Bool) (s : Fin q → Bool) :
    (fun i => !(Fin.cons b s : Fin (q + 1) → Bool) i) = Fin.cons (!b) fun i => !s i := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i <;> simp

theorem cubeDiagonalSum_succ (x : (Fin (q + 1) → Bool) → X) : cubeDiagonalSum x = ∑ s : Fin q → Bool,
    (dist (cubeFace x true s) (cubeFace x false fun i => !s i) ^ 2 +
      dist (cubeFace x false s) (cubeFace x true fun i => !s i) ^ 2) := by
  rw [cubeDiagonalSum, sum_bool_cube_succ]
  simp only [complement_fin_cons, Bool.not_true, Bool.not_false, cubeFace]

theorem cubeEdgeSum_succ (x : (Fin (q + 1) → Bool) → X) : cubeEdgeSum x = cubeEdgeSum (cubeFace x true) +
    cubeEdgeSum (cubeFace x false) + 2 * ∑ s, dist (cubeFace x true s) (cubeFace x false s) ^ 2 := by
  simp only [cubeEdgeSum, sum_bool_cube_succ, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ,
    Fin.update_cons_zero, ← Fin.cons_update, cubeFace, Bool.not_true, Bool.not_false]
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [dist_comm (x (Fin.cons false s))]
  ring

variable [CompleteCATZeroSpace X]

theorem cubeDiagonalSum_succ_le (x : (Fin (q + 1) → Bool) → X) : cubeDiagonalSum x ≤ cubeDiagonalSum (cubeFace x true) +
    cubeDiagonalSum (cubeFace x false) + 2 * ∑ s, dist (cubeFace x true s) (cubeFace x false s) ^ 2 := by
  rw [cubeDiagonalSum_succ]
  have key := Finset.sum_le_sum fun s (_ : s ∈ Finset.univ) =>
    quadrilateral_inequality (cubeFace x true s) (cubeFace x false s) (cubeFace x false fun i => !s i)
      (cubeFace x true fun i => !s i)
  simp only [Finset.sum_add_distrib] at key
  have h1 := sum_bool_cube_complement fun s => dist (cubeFace x true s) (cubeFace x false s) ^ 2
  have h2 : ∑ s, dist (cubeFace x true fun i => !s i) (cubeFace x true s) ^ 2 =
      cubeDiagonalSum (cubeFace x true) := Finset.sum_congr rfl fun _ _ => by rw [dist_comm]
  have h3 : ∑ s : Fin q → Bool,
      dist (cubeFace x false fun i => !s i) (cubeFace x true fun i => !s i) ^ 2 =
      ∑ s, dist (cubeFace x true s) (cubeFace x false s) ^ 2 := by
    rw [← h1]; exact Finset.sum_congr rfl fun _ _ => by rw [dist_comm]
  have h4 : ∑ s : Fin q → Bool, dist (cubeFace x false s) (cubeFace x false fun i => !s i) ^ 2 =
      cubeDiagonalSum (cubeFace x false) := rfl
  rw [Finset.sum_add_distrib]
  linarith

theorem cubeDiagonalSum_le_cubeEdgeSum (x : (Fin q → Bool) → X) : cubeDiagonalSum x ≤ cubeEdgeSum x := by
  induction q with
  | zero =>
    have h : ∀ s : Fin 0 → Bool, (fun i => !s i) = s := fun s => funext fun i => i.elim0
    simp [cubeDiagonalSum, cubeEdgeSum, h]
  | succ q ih =>
    have := cubeDiagonalSum_succ_le x
    have := ih (cubeFace x true)
    have := ih (cubeFace x false)
    rw [cubeEdgeSum_succ]
    linarith

end CompleteCATZeroSpace
end AuxiliaryTheory
