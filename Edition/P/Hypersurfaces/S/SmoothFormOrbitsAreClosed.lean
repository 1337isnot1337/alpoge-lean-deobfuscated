/- Reading edition
Uses derivative lower bounds and coefficient convergence to bound substitution matrices,
proving that when smooth forms of degree at least three are limits along one orbit, they
are linearly equivalent.
-/

import P.Hypersurfaces.H.HypersurfaceMetricProofFramework

set_option autoImplicit false
noncomputable section

open MvPolynomial Filter Topology Matrix

namespace SmoothHypersurfaces2.OperatorModel
namespace OrbitClosedness
variable {n d : ℕ} {Φ : ℕ → ComplexPolynomial n} {F : ComplexPolynomial n}

theorem tendsto_linear_functional (h0 : FoundationalBounds) (h : FormTendsto d atTop Φ F) (ℓ : ComplexPolynomial n →ₗ[ℂ] ℂ) :
    Tendsto (fun k => ℓ (Φ k)) atTop (𝓝 (ℓ F)) := by
  obtain ⟨s, -, hs⟩ := (h0 n d).2.1
  have e : ∀ P : ComplexPolynomial n, P.IsHomogeneous d → ∑ α ∈ s, P.coeff α * ℓ (monomial α 1) = ℓ P := fun P hP => by
    rw [congrArg ℓ (hs P hP).1]
    simp only [map_sum, map_smul, smul_eq_mul]
  rw [← e F h.1]
  exact (tendsto_finsetSum s fun α _ => (h.2.2 α).mul_const _).congr' (h.2.1.mono fun k hk => e _ hk)

theorem eventually_bounded_pderiv_eval_single (h0 : FoundationalBounds) (h : FormTendsto d atTop Φ F) : ∃ B : ℝ, 0 ≤ B ∧
    ∀ᶠ k in atTop, ∀ i j, ‖eval (Pi.single j 1 : Fin n → ℂ) (pderiv i (Φ k))‖ ≤ B := by
  have t : Tendsto (fun k (q : Fin n × Fin n) => eval (Pi.single q.2 1 : Fin n → ℂ) (pderiv q.1 (Φ k))) atTop
      (𝓝 fun q => eval (Pi.single q.2 1 : Fin n → ℂ) (pderiv q.1 F)) :=
    tendsto_pi_nhds.2 fun q => tendsto_linear_functional h0 h
      ((aeval (Pi.single q.2 1 : Fin n → ℂ) : ComplexPolynomial n →ₐ[ℂ] ℂ).toLinearMap ∘ₗ (pderiv q.1 : Derivation ℂ (ComplexPolynomial n) (ComplexPolynomial n)).toLinearMap)
  exact ⟨_, (norm_nonneg _).trans (lt_add_one _).le, (t.norm.eventually (eventually_le_nhds (lt_add_one _))).mono
    fun k hk i j => (norm_le_pi_norm
      (fun q : Fin n × Fin n => eval (Pi.single q.2 1 : Fin n → ℂ) (pderiv q.1 (Φ k))) (i, j)).trans hk⟩

theorem low (h0 : FoundationalBounds) (h3 : SmoothFormPerturbationBound) (d1 : 1 ≤ d) (hF : IsSmoothForm2 F) (h : FormTendsto d atTop Φ F) :
    ∃ ε > (0 : ℝ), ∀ᶠ k in atTop, ∀ x : Fin n → ℂ,
      ε * ‖x‖ ^ (d - 1) * ‖x‖ ≤ ‖fun i => eval x (pderiv i (Φ k))‖ * ‖x‖ := by
  obtain ⟨δ, δ0, ε, ε0, hh⟩ := h3 n d F d1 ⟨h.1, hF⟩
  refine ⟨ε, ε0, ?_⟩
  filter_upwards [h.2.1, (((h0 n d).2.2.1 ℕ atTop Φ F h.1 h.2.1).1 h).eventually (eventually_lt_nhds δ0)] with k h1 h2
  have h4 := (hh (Φ k - F) (h1.sub h.1) h2).2
  rwa [add_sub_cancel] at h4

theorem inverse_entry_pow_le_of_gradient_bound (h5 : SubstAlgebraLaws) (d2 : 2 ≤ d) {g h : Matrix (Fin n) (Fin n) ℂ} (hg : h * g = 1) {Q : ComplexPolynomial n} {ε B b : ℝ}
    (ε0 : 0 < ε) (hBNonneg16 : 0 ≤ B) (hPos59 : 0 ≤ b)
    (lo : ∀ x : Fin n → ℂ, ε * ‖x‖ ^ (d - 1) * ‖x‖ ≤ ‖fun i => eval x (pderiv i (subst h Q))‖ * ‖x‖)
    (up : ∀ i j, ‖eval (Pi.single j 1 : Fin n → ℂ) (pderiv i Q)‖ ≤ B) (hb : ∀ i j, ‖h i j‖ ≤ b) (i j : Fin n) :
    ε * ‖g i j‖ ^ (d - 1) ≤ n * B * b := by
  obtain ⟨y, hy, e⟩ : ∃ y : Fin n → ℂ, h *ᵥ y = Pi.single j 1 ∧ y i = g i j :=
    ⟨g *ᵥ Pi.single j 1, by rw [Matrix.mulVec_mulVec, hg, Matrix.one_mulVec],
      by simp [Matrix.mulVec, dotProduct, Pi.single_apply]⟩
  have p0 : 0 ≤ (n : ℝ) * B * b := by positivity
  have h1 : ‖fun l => eval y (pderiv l (subst h Q))‖ ≤ n * B * b := (pi_norm_le_iff_of_nonneg p0).2 fun l => by
    rw [(h5 ℂ n d h h Q).2.2.2.2.1 l, map_sum]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ (B * b) fun m _ => ?_).trans_eq ?_)
    · rw [smul_eval, (h5 ℂ n d h h (pderiv m Q)).2.2.2.2.2.1 y, hy, norm_mul, mul_comm]
      exact mul_le_mul (up m j) (hb m l) (norm_nonneg _) hBNonneg16
    · rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]
  have h2 : ‖g i j‖ ≤ ‖y‖ := by
    rw [← e]
    exact norm_le_pi_norm y i
  have h3 : ε * ‖y‖ ^ (d - 1) ≤ n * B * b := by
    by_cases hNormZero3 : ‖y‖ = 0
    · rw [hNormZero3, zero_pow (by omega), mul_zero]
      exact p0
    · exact (le_of_mul_le_mul_right (lo y) (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hNormZero3))).trans h1
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) h2 _) ε0.le).trans h3

theorem lt_of_scaled_pow_le {ε C b z : ℝ} (ε0 : 0 < ε) (d3 : 3 ≤ d) (hOneLtB : 1 < b) (hb : C / ε < b) (h : ε * z ^ (d - 1) ≤ C * b) : z < b := by
  by_contra hz
  have hPos59 : 0 < b := by linarith
  have h1 : b ^ 2 ≤ z ^ (d - 1) :=
    (pow_le_pow_right₀ hOneLtB.le (by omega)).trans (pow_le_pow_left₀ hPos59.le (not_lt.1 hz) _)
  rw [div_lt_iff₀ ε0] at hb
  have h2 := mul_le_mul_of_nonneg_left h1 ε0.le
  have h3 := mul_lt_mul_of_pos_right hb hPos59
  generalize z ^ (d - 1) = w at h h2
  linarith

theorem sub2 {φ : ℕ → ℕ} (hφ : StrictMono φ) (h : FormTendsto d atTop Φ F) : FormTendsto d atTop (fun k => Φ (φ k)) F :=
  ⟨h.1, hφ.tendsto_atTop.eventually h.2.1, fun α => (h.2.2 α).comp hφ.tendsto_atTop⟩

theorem smooth_orbit_relation_closed (h0 : FoundationalBounds) (h3 : SmoothFormPerturbationBound) (h5 : SubstAlgebraLaws) (hSubstAnalytic : SubstAnalyticLaws) : SmoothOrbitRelationClosed := by
  intro n d Φ g F G d3 hF hG hTendstoF hTendstoG
  obtain ⟨B, hBNonneg16, hBF⟩ := eventually_bounded_pderiv_eval_single h0 hTendstoF
  obtain ⟨B', hBPrimeZero, bG⟩ := eventually_bounded_pderiv_eval_single h0 hTendstoG
  obtain ⟨ε, ε0, lF⟩ := low h0 h3 (by omega) hF hTendstoF
  obtain ⟨ε', hEpsPos, hLowG⟩ := low h0 h3 (by omega) hG hTendstoG
  obtain ⟨x, hx⟩ : ∃ x : ℕ → (Fin n → Fin n → ℂ) × (Fin n → Fin n → ℂ),
      x = fun k => (fun i j => (g k).val i j, fun i j => (g k).inv i j) := ⟨_, rfl⟩
  have ev : ∀ᶠ k in atTop, x k ∈ Metric.closedBall 0 (max 1 (max (n * B' / ε) (n * B / ε'))) := by
    filter_upwards [hBF, bG, lF, hLowG] with k a1 a2 a3 hMulLeftLe
    rw [mem_closedBall_zero_iff]
    by_contra c
    obtain ⟨c1, c2⟩ := max_lt_iff.1 (not_le.1 c)
    obtain ⟨c2, hc3⟩ := max_lt_iff.1 c2
    have hPos59 : 0 < ‖x k‖ := zero_lt_one.trans c1
    have x1 : ∀ i j, (x k).1 i j = (g k).val i j := fun i j => by rw [hx]
    have hxInv : ∀ i j, (x k).2 i j = (g k).inv i j := fun i j => by rw [hx]
    have u1 : ∀ i j, ‖(g k).val i j‖ ≤ ‖x k‖ := fun i j => by
      rw [← x1]
      exact ((norm_le_pi_norm ((x k).1 i) j).trans (norm_le_pi_norm (x k).1 i)).trans (norm_fst_le (x k))
    have hInvLe : ∀ i j, ‖(g k).inv i j‖ ≤ ‖x k‖ := fun i j => by
      rw [← hxInv]
      exact ((norm_le_pi_norm ((x k).2 i) j).trans (norm_le_pi_norm (x k).2 i)).trans (norm_snd_le (x k))
    have e : subst (g k).inv (subst (g k).val (Φ k)) = Φ k := by
      rw [(h5 ℂ n d (g k).inv (g k).val (Φ k)).2.1, (g k).val_inv, (h5 ℂ n d 1 1 (Φ k)).1]
    have v1 : ‖(x k).1‖ < ‖x k‖ := (pi_norm_lt_iff hPos59).2 fun i => (pi_norm_lt_iff hPos59).2 fun j => by
      rw [x1]
      exact lt_of_scaled_pow_le ε0 d3 c1 c2 (inverse_entry_pow_le_of_gradient_bound h5 (by omega) (g k).inv_val ε0 hBPrimeZero hPos59.le (by rw [e]; exact a3) a2 hInvLe i j)
    have v2 : ‖(x k).2‖ < ‖x k‖ := (pi_norm_lt_iff hPos59).2 fun i => (pi_norm_lt_iff hPos59).2 fun j => by
      rw [hxInv]
      exact lt_of_scaled_pow_le hEpsPos d3 c1 hc3 (inverse_entry_pow_le_of_gradient_bound h5 (by omega) (g k).val_inv hEpsPos hBNonneg16 hPos59.le hMulLeftLe a1 u1 i j)
    exact (max_lt v1 v2).ne (Prod.norm_def (x k)).symm
  obtain ⟨a, -, φ, hφ, ht⟩ := tendsto_subseq_of_frequently_bounded Metric.isBounded_closedBall ev.frequently
  subst hx
  have t1 : Tendsto (fun k => (g (φ k)).val) atTop (𝓝 (Matrix.of a.1)) := (continuous_fst.tendsto a).comp ht
  have t2 : Tendsto (fun k => (g (φ k)).inv) atTop (𝓝 (Matrix.of a.2)) := (continuous_snd.tendsto a).comp ht
  have m1 : Matrix.of a.1 * Matrix.of a.2 = 1 :=
    tendsto_nhds_unique (t1.mul t2) (tendsto_const_nhds.congr fun k => (g (φ k)).val_inv.symm)
  have hMulOne : Matrix.of a.2 * Matrix.of a.1 = 1 :=
    tendsto_nhds_unique (t2.mul t1) (tendsto_const_nhds.congr fun k => (g (φ k)).inv_val.symm)
  have hLimit := (hSubstAnalytic n d).2.1 ℕ atTop _ _ _ F t1 (sub2 hφ hTendstoF)
  exact ⟨⟨Matrix.of a.1, Matrix.of a.2, m1, hMulOne⟩, MvPolynomial.ext _ _ fun α =>
    tendsto_nhds_unique ((sub2 hφ hTendstoG).2.2 α) (hLimit.2.2 α)⟩
end OrbitClosedness

theorem smooth_limits_are_equivalent : FoundationalBounds → SmoothFormPerturbationBound → SubstAlgebraLaws → SubstAnalyticLaws → SmoothOrbitRelationClosed :=
  fun orbitData2 hOrbit3 hOptimal4 hDim6 => OrbitClosedness.smooth_orbit_relation_closed orbitData2 hOrbit3 hOptimal4 hDim6

end SmoothHypersurfaces2.OperatorModel
