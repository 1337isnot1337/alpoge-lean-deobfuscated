/- Reading edition
Bounds errors in approximating coordinate filtrations and their triple combination, then
combines reduction and perturbation estimates to control the resulting primewise distance.
-/

module

public import P.Auxiliary.T.TripleFiltrationDegreeAndReduction

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace AuxiliaryTheory.GrowthScaleModels
open MetricCone

variable {A : ArithmeticModel} {q l₁ l₂ ρ : ℕ} {l : ℝ≥0}
variable (A) in
abbrev scaledCoordinateSumTriple (l : ℝ≥0) (q l₁ l₂ ρ : ℕ) (v : Fin 3) : A.M.F := adjustFiltration ρ (tripleFiltration A.toEquivariantModel l q l₁ l₂ v)

theorem coordinate_approx_dist_le (hq : 2 ≤ q) (h : l₁ ≠ l₂) (hρ : 0 < ρ) (v : Fin 3) :
    dist (scaledCoordinateSumTriple A l q l₁ l₂ ρ v) (tripleFiltration A.toEquivariantModel l q l₁ l₂ v) ≤ 2 + 2 * (l ^ 2 * Real.log q) / ρ :=
  dist_approx_triple_le _ hq h hρ v

theorem triple_pair_dist_sq_le {d : DegreeTheory A} {C : ℝ} (hA : d.DegreeEstimates C) (hq : 3 ≤ q) (ho : Odd q) (h : l₁ ≠ l₂)
    (hρ : 0 < ρ) {δ : ℝ} (hδ : 2 + 2 * (l ^ 2 * Real.log q) / ρ ≤ δ) :
    dist (rationalTripleFiltration A (scaledCoordinateSumTriple A l q l₁ l₂ ρ)) (scaledPairFiltration A.toEquivariantModel l q l₁ l₂) ^ 2 ≤
      12 * δ * √(9 / 2 * (l ^ 2 * Real.log q)) + 9 * δ ^ 2 := by
  obtain ⟨hs, hTow⟩ := triple_pair_norms_and_gram A.toEquivariantModel l (by omega : 2 ≤ q) h
  set u := scaledPairFiltration A.toEquivariantModel l q l₁ l₂
  have up : MetricCone.norm2 (rationalTripleFiltration A (scaledCoordinateSumTriple A l q l₁ l₂ ρ)) ≤ MetricCone.norm2 u + 3 * δ := by
    have := approx_triple_norm_le_of_odd hA l hq ho h hρ
    rw [← hs, Real.sqrt_sq (normOf_nonneg u)] at this
    exact this.trans (by linarith)
  have one : ∀ v, 3 / 2 * (l ^ 2 * Real.log q) - MetricCone.norm2 u * δ ≤ MetricCone.pairing2 (scaledCoordinateSumTriple A l q l₁ l₂ ρ v) u := fun v => by
    have h₁ := inner_sub_le_norm_mul_dist u (tripleFiltration A.toEquivariantModel l q l₁ l₂ v) (scaledCoordinateSumTriple A l q l₁ l₂ ρ v)
    have h₂ := mul_le_mul_of_nonneg_left ((coordinate_approx_dist_le (A := A) (l := l) (by omega : 2 ≤ q) h hρ v).trans hδ) (normOf_nonneg u)
    rw [MetricCone.inner_comm u, MetricCone.inner_comm u, (hTow v).2, dist_comm] at h₁
    linarith
  have low := sum_gram_le_triple_gram (f := scaledCoordinateSumTriple A l q l₁ l₂ ρ) (fun v => isIntegerStep_discretize ρ _) u
  rw [Fin.sum_univ_three] at low
  rw [← hs, Real.sqrt_sq (normOf_nonneg u), dist_sq_eq_norm_sq_sub_inner]
  have := pow_le_pow_left₀ (normOf_nonneg _) up 2
  nlinarith [one 0, one 1, one 2]

theorem reduced_triple_box_dist_le (P : Nat.Primes) {y f f' : Fin 3 → A.M.F} {u : A.M.F} {w : Fin 3 → (A.res P).M.F} {δ : ℝ}
    (add : rationalTripleFiltration A (fun v => y v ⊞₂ f v) = rationalTripleFiltration A y ⊞₂ rationalTripleFiltration A f) (hδ : ∀ v, dist (f v) (f' v) ≤ δ)
    (h₁ : ∀ v, dist (A.reduceFiltration P (y v ⊞₂ f v)) (A.reduceFiltration P (y v) ⊞₂ A.reduceFiltration P (f v)) ≤ 1)
    (h₂ : dist (A.reduceFiltration P (rationalTripleFiltration A fun v => y v ⊞₂ f v)) (residueTripleFiltration A P fun v => A.reduceFiltration P (y v ⊞₂ f v)) ≤ 1)
    (h₃ : dist (A.reduceFiltration P (rationalTripleFiltration A y ⊞₂ rationalTripleFiltration A f)) (A.reduceFiltration P (rationalTripleFiltration A y) ⊞₂ A.reduceFiltration P (rationalTripleFiltration A f)) ≤ 1)
    (h₄ : dist (A.reduceFiltration P (rationalTripleFiltration A y)) (residueTripleFiltration A P fun v => A.reduceFiltration P (y v)) ≤ 1) :
    dist (residueTripleFiltration A P fun v => w v ⊞₂ A.reduceFiltration P (f' v)) (residueTripleFiltration A P w ⊞₂ A.reduceFiltration P u) ≤
      2 * ∑ v, dist (A.reduceFiltration P (y v)) (w v) + (6 + 3 * δ + dist (rationalTripleFiltration A f) u) := by
  have red : ∀ x x', dist (A.reduceFiltration P x) (A.reduceFiltration P x') ≤ dist x x' := fun x x' => by
    simpa using (ArithmeticModel.lipschitz_reduce P).dist_le_mul x x'
  have hDist : ∀ z z', dist (residueTripleFiltration A P z) (residueTripleFiltration A P z') ≤ ∑ v, dist (z v) (z' v) := fun z z' =>
    (dist_and_norm_charPGlued_le (A.res P).mass P standardThreePoints_injective z z' _).1
  have hDistLe : ∀ v, dist (A.reduceFiltration P (y v ⊞₂ f v)) (w v ⊞₂ A.reduceFiltration P (f' v)) ≤
      dist (A.reduceFiltration P (y v)) (w v) + (1 + δ) := fun v => by
    have := dist_triangle (A.reduceFiltration P (y v ⊞₂ f v)) (A.reduceFiltration P (y v) ⊞₂ A.reduceFiltration P (f v)) (w v ⊞₂ A.reduceFiltration P (f' v))
    linarith [dist_box_le_add_dist (A.reduceFiltration P (y v)) (A.reduceFiltration P (f v)) (w v) (A.reduceFiltration P (f' v)), red (f v) (f' v), hδ v, h₁ v]
  have s₁ := hDist (fun v => A.reduceFiltration P (y v ⊞₂ f v)) fun v => w v ⊞₂ A.reduceFiltration P (f' v)
  have s₂ := hDist (fun v => A.reduceFiltration P (y v)) w
  have s₃ := dist_box_le_add_dist (A.reduceFiltration P (rationalTripleFiltration A y)) (A.reduceFiltration P (rationalTripleFiltration A f)) (residueTripleFiltration A P w) (A.reduceFiltration P u)
  have s₄ := dist_triangle (A.reduceFiltration P (rationalTripleFiltration A y)) (residueTripleFiltration A P fun v => A.reduceFiltration P (y v)) (residueTripleFiltration A P w)
  have s₅ := dist_triangle4 (residueTripleFiltration A P fun v => w v ⊞₂ A.reduceFiltration P (f' v)) (A.reduceFiltration P (rationalTripleFiltration A y ⊞₂ rationalTripleFiltration A f))
    (A.reduceFiltration P (rationalTripleFiltration A y) ⊞₂ A.reduceFiltration P (rationalTripleFiltration A f)) (residueTripleFiltration A P w ⊞₂ A.reduceFiltration P u)
  have s₆ := dist_triangle_left (residueTripleFiltration A P fun v => w v ⊞₂ A.reduceFiltration P (f' v)) (A.reduceFiltration P (rationalTripleFiltration A y ⊞₂ rationalTripleFiltration A f))
    (residueTripleFiltration A P fun v => A.reduceFiltration P (y v ⊞₂ f v))
  rw [add, dist_comm] at h₂
  rw [Fin.sum_univ_three] at s₁ s₂ ⊢
  linarith [hDistLe 0, hDistLe 1, hDistLe 2, red (rationalTripleFiltration A f) u]

end AuxiliaryTheory.GrowthScaleModels
