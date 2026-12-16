/- Reading edition
Transfer approximate shift invariance from a polar equivariant family to an equivariant
one using two triangular shifts of an independent pair. The errors sum to 2a + 2b.
-/

import P.Arithmetic.P.PreliminaryComparisonPrinciples
import P.PrimeCoordinates.I.IndependenceAndGridBoundaryShifts

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.E.PreliminaryApproximation
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.PrimeCoordinates.EquivariantPartitions AuxiliaryTheory.PrimeCoordinates.EquivariantIndependence MetricCone

private theorem add_reassoc_of_grid_boundary {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResidueClosureModel p} [W.IsDense] {Γ Δ : Type} [Fintype Γ]
    {x y : (SampleDomain → Γ) → W.M.F} (hx : Eqv x) (hy : EquivariantPolarFamily y) {A D : SampleDomain → Γ} {Z : SampleDomain → Δ}
    {z : W.M.F} (hz : Invariant2 Z z) (t : IndependentPairWithAuxiliary A D Z) :
    y D ⊞₂ (x A ⊞₂ z) = (x A ⊞₂ y D) ⊞₂ z ∧ y D ⊞₂ (x A ⊞₂ z) = (y D ⊞₂ z) ⊞₂ x A := by
  have fx := (hx.invariant_of_uniform t.nondegA).mono (fst_factors_through_pair A Z)
  have hFixedPair := hz.mono (snd_factors_through_pair A Z)
  have n := hy.inFixedPolar D t.nondegD
  have hPermEq := hy.eqv.invariant_of_uniform t.nondegD
  exact ⟨by rw [(dist_box_and_assoc_of_indep t.indep_right_pair n hPermEq fx hFixedPair).2, box_comm (y D)],
    by rw [box_comm (x A), (dist_box_and_assoc_of_indep t.indep_right_pair n hPermEq hFixedPair fx).2]⟩

private theorem grid_shift_first_dist_le {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResidueClosureModel p} [W.IsDense] {Γ Δ : Type} [Fintype Γ]
    [AddCommGroup Γ] {x y : (SampleDomain → Γ) → W.M.F} (hx : Eqv x) (hy : EquivariantPolarFamily y) {A D : SampleDomain → Γ} {Z : SampleDomain → Δ}
    {z : W.M.F} {a : ℝ} (hz : Invariant2 Z z) (h : ApproxLe a x y) (t : IndependentPairWithAuxiliary A D Z) :
    dist (y D ⊞₂ (x (fun ω => A ω + D ω) ⊞₂ z)) (y D ⊞₂ (x A ⊞₂ z)) ≤ a := by
  rw [(add_reassoc_of_grid_boundary hx hy hz (t.left Prod.fst)).1, (add_reassoc_of_grid_boundary hx hy hz t).1]
  exact (dist_box_le_left _ _ _).trans (h _ _ t.uniform_pair)

private theorem grid_shift_second_dist_le {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResidueClosureModel p} [W.IsDense] {Γ Δ : Type} [Fintype Γ]
    [AddCommGroup Γ] {x y : (SampleDomain → Γ) → W.M.F} (hx : Eqv x) (hy : EquivariantPolarFamily y) {A D : SampleDomain → Γ} {Z : SampleDomain → Δ}
    {f : Δ → Γ} {z : W.M.F} {b : ℝ} (hz : Invariant2 Z z) (h : ApproxShiftInvariant b y Z f z) (t : IndependentPairWithAuxiliary A D Z) :
    dist (y (fun ω => D ω + f (Z ω)) ⊞₂ (x A ⊞₂ z)) (y D ⊞₂ (x A ⊞₂ z)) ≤ b := by
  rw [(add_reassoc_of_grid_boundary hx hy hz (t.right f)).2, (add_reassoc_of_grid_boundary hx hy hz t).2]
  exact (dist_box_le_left _ _ _).trans (h _ t.nondegD t.indepDZ)

theorem transfer_approx_shift_invariance : ApproxShiftTransfer := by
  intro p _ _ W _ Γ Δ _ _ x y Z f z a b hx hy hz h h' E hE hi
  obtain ⟨D, t⟩ := exists_independentPairWithAuxiliary hE hi
  have hFunSwap : (fun ω => E ω + f (Z ω) + D ω) = fun ω => E ω + (D ω + f (Z ω)) := funext fun _ => by abel
  have f₁ : Invariant2 (pair2 E Z) (x fun ω => E ω + f (Z ω)) :=
    (hx.invariant_of_uniform (shift hE hi f).1).mono (determined_comp (fun q : Γ × Δ => q.1 + f q.2) (pair2 E Z))
  have hFixedPair := hz.mono (snd_factors_through_pair E Z)
  rw [← (dist_box_and_assoc_of_indep t.indep_right_pair (hy.inFixedPolar D t.nondegD) (hy.eqv.invariant_of_uniform t.nondegD) ((stabilizer_fixed_closed_subcone _).1.box _ f₁ _ hFixedPair)
    ((stabilizer_fixed_closed_subcone _).1.box _ ((hx.invariant_of_uniform hE).mono (fst_factors_through_pair E Z)) _ hFixedPair)).1]
  have s₁ : dist (y D ⊞₂ (x (fun ω => E ω + f (Z ω) + D ω) ⊞₂ z)) (y D ⊞₂ (x (fun ω => E ω + f (Z ω)) ⊞₂ z)) ≤ a :=
    grid_shift_first_dist_le hx hy hz h (t.left fun q => f q.2)
  have s₂ : dist (y (fun ω => D ω + f (Z ω)) ⊞₂ (x (fun ω => E ω + f (Z ω) + D ω) ⊞₂ z))
      (y D ⊞₂ (x (fun ω => E ω + f (Z ω) + D ω) ⊞₂ z)) ≤ b :=
    grid_shift_second_dist_le hx hy hz h' ((t.left fun q => f q.2).left Prod.fst)
  have s₃ : dist (y (fun ω => D ω + f (Z ω)) ⊞₂ (x (fun ω => E ω + (D ω + f (Z ω))) ⊞₂ z))
      (y (fun ω => D ω + f (Z ω)) ⊞₂ (x E ⊞₂ z)) ≤ a :=
    grid_shift_first_dist_le hx hy hz h (t.right f)
  have s₄ := grid_shift_second_dist_le hx hy hz h' t (x := x) (A := E)
  rw [hFunSwap] at s₁ s₂
  rw [dist_comm] at s₁ s₂
  linarith [dist_triangle4 (y D ⊞₂ (x (fun ω => E ω + f (Z ω)) ⊞₂ z))
    (y D ⊞₂ (x (fun ω => E ω + (D ω + f (Z ω))) ⊞₂ z))
    (y (fun ω => D ω + f (Z ω)) ⊞₂ (x (fun ω => E ω + (D ω + f (Z ω))) ⊞₂ z))
    (y (fun ω => D ω + f (Z ω)) ⊞₂ (x E ⊞₂ z)),
    dist_triangle (y D ⊞₂ (x (fun ω => E ω + f (Z ω)) ⊞₂ z)) (y (fun ω => D ω + f (Z ω)) ⊞₂ (x E ⊞₂ z))
      (y D ⊞₂ (x E ⊞₂ z))]

end ArithmeticCore.E.PreliminaryApproximation
