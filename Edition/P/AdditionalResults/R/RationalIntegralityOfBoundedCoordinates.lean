/- Reading edition
Uses algebraicity of sums of roots of unity to derive a monic rational polynomial relation
for a coordinate bounded by adapted generators.
-/

import P.AdditionalResults.D.DominatedCoordinateHeightComparison
import P.Periods.I.IntegralityOverCoordinateFunctions

namespace HeightConstants

open PeriodLatticeRealization

private theorem IsSumOfRootsOfUnity.is_algebraic {n : ℕ} {z : ℂ} (h : IsSumOfRootsOfUnity n z) : IsAlgebraic ℚ z := by
  obtain ⟨l, -, hl, rfl⟩ := h
  refine (IsIntegral.multiset_sum fun ζ hζ => ?_).isAlgebraic
  obtain ⟨k, hk, e⟩ := isOfFinOrder_iff_pow_eq_one.1 (hl ζ hζ)
  exact IsIntegral.of_pow hk (e ▸ isIntegral_one)

theorem System.scaled_form_is_integral {σ ι S κ : Type} [Fintype σ] [Fintype ι] [Fintype S] [Fintype κ] {B : ℕ}
    (X : System σ ι S B) {y : κ → ι} {f : ι} {l : κ} (hκ : Fintype.card κ ≤ B) (hy : X.IsProjectiveImmersion y)
    (hl : X.HasCompactRatioSuperlevels y (y l)) (hNonzero : ∃ p ∈ X.cone2, p (y l) ≠ 0) {C : ℝ}
    (bound : ∀ s, ∀ ξ ∈ X.reduced, ‖X.value s ξ f‖ ≤ C * ‖X.value s ξ ∘ y‖) :
    IsIntegralOverCoordinates X.cone2 (fun p => p ∘ y) fun p => p f := by
  obtain ⟨p₀, hp₀, h₀⟩ := hNonzero
  obtain ⟨G, h₁, h₂, h₃⟩ := cone_relation_of_closed_on_coord (τ := Option σ) (E := ℂ × (σ → ℂ))
    (T := X.projectedCone y f) (by simp [add_comm]) (r := algebraic_dependence_degree B) (C := C) (by
      rintro _ ⟨_, ⟨s, ξ, hξ, c, hc, rfl⟩, rfl⟩ d hd
      exact ⟨_, ⟨s, ξ, hξ, d * c, mul_ne_zero hd hc, rfl⟩, by funext o; simp [mul_assoc]⟩)
    (System.exists_immersive_chart_of_dominates X.analytic_on_nhd hy hl) (o := some l) ⟨_, ⟨p₀, hp₀, rfl⟩, h₀⟩
    (System.mem_of_closure_of_coord_ne_zero X.analytic_on_nhd (some l) hl) (by
      rintro _ ⟨_, ⟨s, ξ, hξ, c, -, rfl⟩, rfl⟩
      obtain ⟨s', hSProp, hXi, d, -, e⟩ := X.reduce s ξ hξ
      rw [e, smul_smul]
      change ‖(c * d) • X.value s' hSProp f‖ ≤ C * ‖(c * d) • (X.value s' hSProp ∘ y)‖
      rw [norm_smul, norm_smul, mul_left_comm]
      exact mul_le_mul_of_nonneg_left (bound s' hSProp hXi) (norm_nonneg _))
    (System.vanishes_on_cone_of_eventually X.analytic_on_nhd) fun L => by
      obtain ⟨P, h₁, h₂, h₃⟩ := homogeneous_linear_image_relation σ ι S B X (L ∘ₗ LinearMap.funLeft ℂ ℂ fun o : Option κ => o.elim f y)
      exact ⟨P, h₁, h₂, by rintro _ ⟨p, hp, rfl⟩; exact h₃ p hp⟩
  obtain ⟨Q, k₁, k₂, k₃, k₄⟩ := X.exists_bounded_homogeneous_relation ⟨p₀, hp₀⟩ (fun o : Option κ => o.elim f y)
    (by simpa using hκ) (P := G) h₁ (fun p hp => h₃ _ ⟨p, hp, rfl⟩) (e := Finsupp.single none (algebraic_dependence_degree B)) h₂
  refine IsIntegralOverCoordinates.of_homogeneous_vanishing k₁ k₂ (fun d => (k₃ d).is_algebraic) fun p hp => ?_
  refine Eq.trans (congrArg (fun x => MvPolynomial.eval x Q) (funext fun o => ?_)) (k₄ p hp)
  cases o <;> rfl

end HeightConstants
