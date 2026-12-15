/- Reading edition
Bounds the distance between rounded coordinate-pair triples and their unrounded versions.
It then controls the triple combination near the pair point and the error of reducing
modulo a prime.
-/

module
public import P.Auxiliary.R.RationalTripleFiltrationEstimates

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace AuxiliaryTheory.EffectiveMixedShimuraModelForm
open MetricCone

variable {A : ArithmeticModel} {q l₁ l₂ ρ : ℕ} {l : ℝ≥0}
variable (A) in
abbrev scaledCoordinateSumTriple (l : ℝ≥0) (q l₁ l₂ ρ : ℕ) (v : Fin 3) : A.M.F := adjustFiltration ρ (coordinateSumTriple A.toEquivariantModel l q l₁ l₂ v)

theorem coordinate_approx_dist_le (hq : 2 ≤ q) (h : l₁ ≠ l₂) (hρ : 0 < ρ) (v : Fin 3) :
    dist (scaledCoordinateSumTriple A l q l₁ l₂ ρ v) (coordinateSumTriple A.toEquivariantModel l q l₁ l₂ v) ≤ 2 + 2 * (l ^ 2 * Real.log q) / ρ :=
  dist_approx_triple_le A.toEquivariantModel hq h hρ v

theorem triple_pair_dist_sq_le {d : DegreeTheory A} {C : ℝ} (hA : d.DegreeEstimates C) (hq : 3 ≤ q) (ho : Odd q) (h : l₁ ≠ l₂)
    (hρ : 0 < ρ) {δ : ℝ} (hδ : 2 + 2 * (l ^ 2 * Real.log q) / ρ ≤ δ) :
    dist (rationalTripleFiltration A (scaledCoordinateSumTriple A l q l₁ l₂ ρ)) (scaledPairFiltration A.toEquivariantModel l q l₁ l₂) ^ 2 ≤
      12 * δ * √(9 / 2 * (l ^ 2 * Real.log q)) + 9 * δ ^ 2 := by
  obtain ⟨hFirstEstimate, hSecondEstimate⟩ := triple_pair_norms_and_gram A.toEquivariantModel l (q := q) (by omega) h
  obtain ⟨S, hS⟩ : ∃ S, 9 / 2 * (l ^ 2 * Real.log q : ℝ) = S := ⟨_, rfl⟩
  rw [hS] at hFirstEstimate ⊢
  have S0 : 0 ≤ S := hFirstEstimate ▸ sq_nonneg _
  have hF : AuxiliaryTheory.MetricCone.norm2 (scaledPairFiltration A.toEquivariantModel l q l₁ l₂) = √S := by
    rw [← hFirstEstimate, Real.sqrt_sq (AuxiliaryTheory.MetricCone.normOf_nonneg _)]
  have δ0 : 0 ≤ δ := le_trans (by positivity) hδ
  have hx := (approx_triple_norm_le_of_odd hA l hq ho h hρ).trans (show _ ≤ √S + 3 * δ by rw [hS]; linarith)
  have hx2 := pow_le_pow_left₀ (AuxiliaryTheory.MetricCone.normOf_nonneg _) hx 2
  have hUniformLowerBound : ∀ v, S / 3 - √S * δ ≤ AuxiliaryTheory.MetricCone.pairing2 (scaledCoordinateSumTriple A l q l₁ l₂ ρ v) (scaledPairFiltration A.toEquivariantModel l q l₁ l₂) :=
      fun v => by
    have e := AuxiliaryTheory.MetricCone.abs_inner_sub_le_norm_mul_dist (scaledPairFiltration A.toEquivariantModel l q l₁ l₂) (coordinateSumTriple A.toEquivariantModel l q l₁ l₂ v)
      (scaledCoordinateSumTriple A l q l₁ l₂ ρ v)
    rw [dist_comm, hF, AuxiliaryTheory.MetricCone.inner_comm (scaledPairFiltration _ _ _ _ _), AuxiliaryTheory.MetricCone.inner_comm (scaledPairFiltration _ _ _ _ _), (hSecondEstimate v).2] at e
    have d := mul_le_mul_of_nonneg_left ((coordinate_approx_dist_le (A := A) (by omega) h hρ v).trans hδ) (Real.sqrt_nonneg S)
    have := (abs_le.1 e).2
    linarith
  have sum := (Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) => hUniformLowerBound v).trans
    (sum_gram_le_triple_gram (fun v => isIntegerStep_discretize ρ _) (scaledPairFiltration A.toEquivariantModel l q l₁ l₂))
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at sum
  rw [AuxiliaryTheory.MetricCone.pairing2, hFirstEstimate] at sum
  have sq := Real.sq_sqrt S0
  nlinarith

theorem reduced_triple_box_dist_le (P : Nat.Primes) {y f f' : Fin 3 → A.M.F} {u : A.M.F} {w : Fin 3 → (A.res P).M.F} {δ : ℝ}
    (add : rationalTripleFiltration A (fun v => y v ⊞₂ f v) = rationalTripleFiltration A y ⊞₂ rationalTripleFiltration A f) (hδ : ∀ v, dist (f v) (f' v) ≤ δ)
    (h₁ : ∀ v, dist (A.restrictValue P (y v ⊞₂ f v)) (A.restrictValue P (y v) ⊞₂ A.restrictValue P (f v)) ≤ 1)
    (h₂ : dist (A.restrictValue P (rationalTripleFiltration A fun v => y v ⊞₂ f v)) (residueTripleFiltration A P fun v => A.restrictValue P (y v ⊞₂ f v)) ≤ 1)
    (h₃ : dist (A.restrictValue P (rationalTripleFiltration A y ⊞₂ rationalTripleFiltration A f)) (A.restrictValue P (rationalTripleFiltration A y) ⊞₂ A.restrictValue P (rationalTripleFiltration A f)) ≤ 1)
    (h₄ : dist (A.restrictValue P (rationalTripleFiltration A y)) (residueTripleFiltration A P fun v => A.restrictValue P (y v)) ≤ 1) :
    dist (residueTripleFiltration A P fun v => w v ⊞₂ A.restrictValue P (f' v)) (residueTripleFiltration A P w ⊞₂ A.restrictValue P u) ≤
      2 * ∑ v, dist (A.restrictValue P (y v)) (w v) + (6 + 3 * δ + dist (rationalTripleFiltration A f) u) := by
  have red : ∀ a b, dist (A.restrictValue P a) (A.restrictValue P b) ≤ dist a b := fun a b => by
    simpa using (A.lipschitz_reduce P).dist_le_mul a b
  have hMassAtZero := fun z z' => (dist_and_norm_charPGlued_le (A.res P).mass P standardThreePoints_injective z z' (0 : AlgebraicClosure (ZMod P))).1
  have hDistAddLe : ∀ v, dist (w v ⊞₂ A.restrictValue P (f' v)) (A.restrictValue P (y v ⊞₂ f v)) ≤
      dist (A.restrictValue P (y v)) (w v) + δ + 1 := fun v => by
    have b := AuxiliaryTheory.MetricCone.dist_box_eq_of_compatible (w v) (A.restrictValue P (f' v)) (A.restrictValue P (y v)) (A.restrictValue P (f v))
    have := (red (f' v) (f v)).trans (dist_comm (f' v) (f v) ▸ hδ v)
    have := dist_triangle (w v ⊞₂ A.restrictValue P (f' v)) (A.restrictValue P (y v) ⊞₂ A.restrictValue P (f v)) (A.restrictValue P (y v ⊞₂ f v))
    rw [dist_comm (w v)] at b
    linarith [h₁ v, dist_comm (A.restrictValue P (y v ⊞₂ f v)) (A.restrictValue P (y v) ⊞₂ A.restrictValue P (f v))]
  have s₁ : dist (residueTripleFiltration A P fun v => w v ⊞₂ A.restrictValue P (f' v)) (residueTripleFiltration A P fun v => A.restrictValue P (y v ⊞₂ f v)) ≤
      ∑ v, dist (w v ⊞₂ A.restrictValue P (f' v)) (A.restrictValue P (y v ⊞₂ f v)) := hMassAtZero _ _
  have s₂ : dist (residueTripleFiltration A P fun v => A.restrictValue P (y v)) (residueTripleFiltration A P w) ≤ ∑ v, dist (A.restrictValue P (y v)) (w v) := hMassAtZero _ _
  have b₂ := AuxiliaryTheory.MetricCone.dist_box_eq_of_compatible (A.restrictValue P (rationalTripleFiltration A y)) (A.restrictValue P (rationalTripleFiltration A f)) (residueTripleFiltration A P w) (A.restrictValue P u)
  have t₁ := dist_triangle (A.restrictValue P (rationalTripleFiltration A y)) (residueTripleFiltration A P fun v => A.restrictValue P (y v)) (residueTripleFiltration A P w)
  have t₂ := dist_triangle (A.restrictValue P (rationalTripleFiltration A y ⊞₂ rationalTripleFiltration A f)) (A.restrictValue P (rationalTripleFiltration A y) ⊞₂ A.restrictValue P (rationalTripleFiltration A f))
    (residueTripleFiltration A P w ⊞₂ A.restrictValue P u)
  have t₃ := dist_triangle (residueTripleFiltration A P fun v => A.restrictValue P (y v ⊞₂ f v)) (A.restrictValue P (rationalTripleFiltration A fun v => y v ⊞₂ f v))
    (residueTripleFiltration A P w ⊞₂ A.restrictValue P u)
  have t₄ := dist_triangle (residueTripleFiltration A P fun v => w v ⊞₂ A.restrictValue P (f' v)) (residueTripleFiltration A P fun v => A.restrictValue P (y v ⊞₂ f v))
    (residueTripleFiltration A P w ⊞₂ A.restrictValue P u)
  rw [add] at t₃ h₂
  rw [dist_comm] at h₂
  simp only [Fin.sum_univ_three] at s₁ s₂ ⊢
  linarith [hDistAddLe 0, hDistAddLe 1, hDistAddLe 2, red (rationalTripleFiltration A f) u]

end AuxiliaryTheory.EffectiveMixedShimuraModelForm
